import BlockFlow.Word.Exit.Passes
import BlockFlow.Word.Eval
import Engine.FlagRetryAdapter.Wire
import MachineKit.VerifiedCountdown
import MachineKit.VerifiedRegionWork

/-! # Composing the exit region around the evaluator

Every stage routes the arrays a pass needs to the front, runs the pass beside
the retained rest and collects the result. The evaluator store is only moved. -/

namespace BlockFlow.Word.Exit.Region
open Engine Engine.Library Engine.FixedGrid Engine.Coordinates MachineKit.Control
open Formalgo Formalgo.Lib.IR Engine.FlagRetry.Glue
open BlockFlow.Impl.Finite.Outer BlockFlow.Impl.Fair
open BlockFlow.Applications.Circuit.Precision.FloatWords
open BlockFlow.Word.Eval BlockFlow.Word.Exit.Pass

set_option synthInstance.maxSize 16384
set_option maxRecDepth 8192

/-! ## Routing -/

/-- A routing step over abstract layouts. -/
noncomputable def wired {A B : Type} [MachineKit.Control.Layout A] [MachineKit.Control.Layout B]
    [Formalgo.Code A ℕ] {g : A → B} (w : Wire g) (h : w.order.Nodup) : VerifiedRegion g :=
  VerifiedRegion.action g (w.region h).code

/-- The source function of a region, kept as one term in compositions. -/
def fn {A B : Type} [MachineKit.Control.Layout A] [MachineKit.Control.Layout B]
    [Formalgo.Code A ℕ] {f : A → B} (_ : VerifiedRegion f) : A → B := f

/-- The same region, indexed by its opaque source function. -/
def opq {A B : Type} [MachineKit.Control.Layout A]
    [MachineKit.Control.Layout B] [Formalgo.Code A ℕ] {f : A → B} (r : VerifiedRegion f) :
    VerifiedRegion (fn r) := r

/-- The identity routing on the result of a region. -/
def out {A B : Type} [MachineKit.Control.Layout A] [MachineKit.Control.Layout B]
    [Formalgo.Code A ℕ] {f : A → B} (_ : VerifiedRegion f) : Wire (fun y : B => y) := Wire.id B

theorem count_rows {A B : Type} [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] :
    MachineKit.Control.Layout.count (A := List (A × B)) = 1 := rfl

theorem take_left_range (s a b : ℕ) : (List.range' s (a + b)).take a = List.range' s a := by
  rw [← List.range'_append_1]
  exact List.take_left' (by simp)

theorem drop_left_range (s a b : ℕ) : (List.range' s (a + b)).drop a = List.range' (s + a) b := by
  rw [← List.range'_append_1]
  exact List.drop_left' (by simp)

theorem nodup_range1 (s n : ℕ) : (List.range' s n).Nodup := List.nodup_range'

/-- Distinct projections select disjoint block ranges. Projections are split
exactly before any layout count is evaluated. -/
local macro "wires" : tactic => `(tactic|
  (try simp (config := {zetaDelta := true}) only [out, Wire.pair, Wire.fst, Wire.snd, Wire.id,
      Wire.zero, count_pair, List.range_eq_range', take_left_range, drop_left_range]
   try simp only [count_nat, count_list, count_rows, Nat.add_zero, Nat.zero_add, List.append_nil,
      List.nil_append]
   try simp only [List.nodup_append, nodup_range1, List.mem_append, List.mem_range'_1,
      List.nodup_nil, true_and, and_true]
   repeat' (first | exact nodup_range1 _ _ | apply And.intro | intro _)
   all_goals omega))

/-! ## The call -/

abbrev Static := ArcRowsWords.Input × List ℕ × List ℕ × List ℕ × List Parts × List Parts ×
  List (ℕ × ℕ) × List ℕ × List ℕ × List Parts
abbrev Params := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Stage := ℕ × ℕ × ℕ × ℕ
abbrev Point := List ℕ × List ℕ × List Parts
abbrev Call := Static × Params × Stage × Point
abbrev Reply := ℕ × List Parts × List Parts × ℕ

/-! ## One block -/

/-- Directory, members, loads, power table, `b`, `S`, `W`, `α μ` and `μ`. -/
abbrev Env := List (ℕ × ℕ) × List ℕ × List Parts × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

section Env
variable (e : Env)
def Env.dir := e.1
def Env.members := e.2.1
def Env.load := e.2.2.1
def Env.table := e.2.2.2.1
def Env.bits := e.2.2.2.2.1
def Env.S := e.2.2.2.2.2.1
def Env.W := e.2.2.2.2.2.2.1
def Env.αμ := e.2.2.2.2.2.2.2.1
def Env.μ := e.2.2.2.2.2.2.2.2
end Env

def pointIn (e : Env) (i : ℕ) : PointIn :=
  ((read e.dir i).1, (read e.dir i).2, e.members, e.load, e.αμ)

def request (e : Env) (i : ℕ) : Eval.Request :=
  (i, e.bits, e.S, e.W, (List.range (read e.dir i).2).map (pointEntry (pointIn e i)))

variable {Store : Type} [MachineKit.Control.Layout Store] [Formalgo.Code Store ℕ]

def answer (E : Evaluator Store) (s : Store) (e : Env) (i : ℕ) : Eval.Answer :=
  (E.run (s, request e i)).2

def scatterIn (e : Env) (i : ℕ) (a : Eval.Answer) : ScatterIn :=
  ((read e.dir i).1, (read e.dir i).2, e.members, a.2, e.table, e.S, e.μ)

def nextBank (e : Env) (i : ℕ) (a : Eval.Answer) (bank : List Parts) : List Parts :=
  (List.range (read e.dir i).2).foldl (scatterStep (scatterIn e i a)) bank

/-- Remaining blocks, block index, cost, gradient bank, environment, store. -/
abbrev Loop (Store : Type) := ℕ × ℕ × ℕ × List Parts × Env × Store

def step (E : Evaluator Store) (y : Loop Store) : Loop Store :=
  let e := y.2.2.2.2.1
  let i := y.2.1
  let a := answer E y.2.2.2.2.2 e i
  (y.1 - 1, i + 1, y.2.2.1 + fixW e.S e.μ e.table a.1, nextBank e i a y.2.2.2.1, e,
    (E.run (y.2.2.2.2.2, request e i)).1)

/-- The work of one block beside its evaluator call. -/
def stepWork (E : Evaluator Store) (y : Loop Store) : ℕ :=
  7 * (read y.2.2.2.2.1.dir y.2.1).2 + 24 +
    E.region.plan.cost (y.2.2.2.2.2, request y.2.2.2.2.1 y.2.1)

variable [Loader Store] [MachineKit.Control.Layout.MetricBound Store]

/-! ## The stages of one block

Each stage is one definition: route the arrays its pass needs to the front, run
the pass beside the rest, and keep the stage's function as one term. The routing
only names projections; its correctness is checked by `Sem.lean`. -/

noncomputable def s1 (E : Evaluator Store) :=
  let w := Wire.id (Loop Store)
  (wired
    (Wire.pair (Wire.pair w.snd.fst w.snd.snd.snd.snd.fst.fst) (Wire.pair w.fst (Wire.pair
      w.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair w.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.fst.snd.fst (Wire.pair w.snd.snd.snd.snd.fst.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.fst.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.fst.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.fst.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.fst.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.fst.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.fst.snd.snd.snd.snd.snd.snd.snd.snd w.snd.snd.snd.snd.snd))))))))))))) (by
      wires)).thenDo ((headRegion).first _)

noncomputable def s2 (E : Evaluator Store) :=
  let w := out (s1 E)
  (wired
    (Wire.pair (Wire.pair w.fst.snd.fst (Wire.pair w.fst.snd.snd (Wire.pair
      w.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst)))) (Wire.pair w.snd.fst (Wire.pair
      w.snd.snd.fst (Wire.pair w.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair
      w.fst.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd))))))))))) (by wires)).thenDo
      ((pointRegion).first _)

noncomputable def s3 (E : Evaluator Store) :=
  let w := out (s2 E)
  (wired
    (Wire.pair (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd (Wire.pair w.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.fst.snd))))) (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair w.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst w.fst.fst))))))))))) (by
      wires)).thenDo ((E.region).first _)

noncomputable def s4 (E : Evaluator Store) :=
  let w := out (s3 E)
  (wired
    (Wire.pair (Wire.pair w.snd.snd.snd.fst (Wire.pair w.fst.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst w.snd.snd.snd.snd.snd.snd.fst)))) (Wire.pair
      w.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd (Wire.pair w.fst.snd.snd w.fst.fst)))))))))))
      (by wires)).thenDo ((costRegion).first _)

noncomputable def s5 (E : Evaluator Store) :=
  let w := out (s4 E)
  (wired
    (Wire.pair (Wire.pair (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.fst.snd (Wire.pair
      w.snd.snd.snd.snd.snd.snd.fst w.snd.snd.snd.snd.snd.snd.snd.snd.fst)))))) w.snd.snd.snd.fst)
      (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair w.fst.fst (Wire.pair
      w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst.snd.snd.snd.snd
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd))))))))) (by wires)).thenDo
      ((scatterRegion).first _)

noncomputable def s6 (E : Evaluator Store) :=
  let w := out (s5 E)
  (wired
    (Wire.pair (Wire.pair w.snd.fst w.snd.snd.fst) (Wire.pair w.snd.snd.snd.fst (Wire.pair
      w.fst.snd (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair w.fst.fst.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.fst.fst.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.fst (Wire.pair w.fst.fst.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.fst.fst.snd.snd.snd.snd.snd.snd w.snd.snd.snd.snd.snd.snd.snd.snd.snd)))))))))))) (by
      wires)).thenDo ((tickRegion).first _)

noncomputable def s7 (E : Evaluator Store) :=
  let w := out (s6 E)
  wired
    (Wire.pair w.fst.fst (Wire.pair w.fst.snd (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst
      (Wire.pair (Wire.pair w.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst))))))))
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd))))) (by wires)

set_option maxHeartbeats 4000000 in
-- Composing the stages of one pipeline.
noncomputable def stepRegion (E : Evaluator Store) : VerifiedRegion (step E) := by
  let c1 := (opq (s1 E))
  let c2 := c1.thenDo (opq (s2 E))
  let c3 := c2.thenDo (opq (s3 E))
  let c4 := c3.thenDo (opq (s4 E))
  let c5 := c4.thenDo (opq (s5 E))
  let c6 := c5.thenDo (opq (s6 E))
  let c7 := c6.thenDo (opq (s7 E))
  exact c7.congr (fun _ => rfl)

/-! ## The block loop -/

def loopF (E : Evaluator Store) (y : Loop Store) : Loop Store := (step E)^[y.1] y

noncomputable def natProbe (R : Type) [MachineKit.Control.Layout R] :
    CheckedProbe (fun x : ℕ × R => 0 < x.1) :=
  compile_checked_probe(fun x : ℕ × R => 0 < x.1)

noncomputable def flagProbe (R : Type) [MachineKit.Control.Layout R] :
    CheckedProbe (fun x : ℕ × R => x.1 = 0) :=
  compile_checked_probe(fun x : ℕ × R => x.1 = 0)

def remaining (y : Loop Store) : ℕ := y.1
def never (_ : Loop Store) : ℕ := 0

theorem run_never (f : Loop Store → Loop Store) (k : ℕ) (y : Loop Store) :
    Countdown.run never f k y = f^[k] y := by
  induction k generalizing y with
  | zero => rfl
  | succ k ih =>
    rw [Countdown.run, never, if_pos rfl, ih]
    rfl

instance : Growth (remaining (Store := Store)) := by
  unfold remaining
  infer_instance

noncomputable def loopProbe (Store : Type) [MachineKit.Control.Layout Store]
    [Formalgo.Code Store ℕ] :
    CheckedProbe (Countdown.more (remaining (Store := Store)) never) := by
  have h : Countdown.more (remaining (Store := Store)) never = fun y => 0 < y.1 := by
    funext y
    simp [Countdown.more, remaining, never]
  rw [h]
  exact natProbe _

theorem sizeOK_rows {A B : Type} [Formalgo.Code A ℕ] [Formalgo.Code B ℕ] (n : ℕ)
    (xs : List (A × B)) : SizeOK n xs ↔
      xs.length < n ∧ (xs.flatMap words).length < n ∧ ∀ p ∈ xs, ∀ w ∈ words p, w < n := by
  have h : SizeOK n xs ↔ SizeOK n (MachineKit.Control.rows xs) :=
    ⟨fun h => ⟨h.fits, h.bounded⟩, fun h => ⟨h.fits, h.bounded⟩⟩
  rw [h]
  unfold MachineKit.Control.rows
  rw [SizeOK.pair_iff, SizeOK.nat_iff, SizeOK.list_iff]
  simp only [List.mem_flatMap, forall_exists_index, and_imp]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, fun p hp w hw => c w p hp hw⟩,
    fun ⟨a, b, c⟩ => ⟨a, b, fun w p hp hw => c p hp w hw⟩⟩

theorem sizeOK_parts (n : ℕ) (xs : List Parts) :
    SizeOK n xs ↔ xs.length < n ∧ 2 * xs.length < n ∧ ∀ p ∈ xs, p.1 < n ∧ p.2 < n := by
  have hl : (xs.flatMap words).length = 2 * xs.length := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons, List.length_append, ih, show (words p).length = 2 from rfl,
        List.length_cons]
      omega
  have hw : ∀ p : Parts, (∀ w ∈ words p, w < n) ↔ p.1 < n ∧ p.2 < n := by
    intro p
    change (∀ w ∈ [p.1, p.2], w < n) ↔ _
    simp
  rw [sizeOK_rows, hl]
  simp only [hw]

theorem sizeOK_ratios (n : ℕ) (xs : List (Parts × ℕ)) (hlen : 3 * xs.length < n)
    (h : ∀ p ∈ xs, p.1.1 < n ∧ p.1.2 < n ∧ p.2 < n) : SizeOK n xs := by
  have hl : (xs.flatMap words).length = 3 * xs.length := by
    clear hlen h
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons, List.length_append, ih, show (words p).length = 3 from rfl,
        List.length_cons]
      omega
  refine (sizeOK_rows n xs).mpr ⟨by omega, by omega, fun p hp w hw => ?_⟩
  change w ∈ [p.1.1, p.1.2, p.2] at hw
  have := h p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> omega

theorem read_bound {α : Type} [Inhabited α] (P : α → Prop) (xs : List α) (i : ℕ)
    (h : ∀ a ∈ xs, P a) (h0 : P default) : P (Coordinates.read xs i) := by
  unfold Coordinates.read
  cases he : xs[i]? with
  | none => exact h0
  | some a => exact h a (List.mem_of_getElem? he)

theorem foldl_set_bound {α : Type} (P : α → Prop) (idx : ℕ → ℕ) (val : ℕ → α)
    (hv : ∀ k, P (val k)) (bank : List α) (h : ∀ a ∈ bank, P a) (is : List ℕ) :
    (is.foldl (fun b k => b.set (idx k) (val k)) bank).length = bank.length ∧
      ∀ a ∈ is.foldl (fun b k => b.set (idx k) (val k)) bank, P a := by
  induction is generalizing bank with
  | nil => exact ⟨rfl, h⟩
  | cons k ks ih =>
    have h' : ∀ a ∈ bank.set (idx k) (val k), P a := by
      intro a ha
      rcases List.mem_or_eq_of_mem_set ha with ha | rfl
      · exact h a ha
      · exact hv k
    have := ih _ h'
    rw [List.length_set] at this
    exact this

section Bound
variable {E : Evaluator Store} (ob : OutputBound E.run)

def valueCap (m k : ℕ) : ℕ := m * ob.cap.eval (4 * m + k + 1) 0 * m + 4 * m + k + 1

theorem valueCap_mono {m n i j : ℕ} (hm : m ≤ n) (hi : i ≤ j) :
    valueCap ob m i ≤ valueCap ob n j := by
  unfold valueCap
  have h := ob.cap.mono (i := 0) (j := 0) (show 4 * m + i + 1 ≤ 4 * n + j + 1 by omega) le_rfl
  have := Nat.mul_le_mul (Nat.mul_le_mul hm h) hm
  omega

def loopCap : Envelope where
  eval m k := (k + 1) * valueCap ob m k + m
  mono hm hi := Nat.add_le_add (Nat.mul_le_mul (by omega) (valueCap_mono ob hm hi)) hm
  covers _ _ := Nat.le_add_left _ _
  small := by
    intro A _ f g hf hg
    letI := hf
    letI := hg
    letI h4 : Growth (fun x => 4 * f x) := Growth.mul (f := fun _ => 4) (g := f)
    letI h1 : Growth (fun x => 4 * f x + g x) := Growth.add (f := fun x => 4 * f x) (g := g)
    letI h2 : Growth (fun x => 4 * f x + g x + 1) :=
      Growth.add (f := fun x => 4 * f x + g x) (g := fun _ => 1)
    letI hc : Growth (fun x => ob.cap.eval (4 * f x + g x + 1) 0) :=
      ob.cap.small (f := fun x => 4 * f x + g x + 1) (g := fun _ => 0) h2 inferInstance
    letI h5 : Growth (fun x => f x * ob.cap.eval (4 * f x + g x + 1) 0) :=
      Growth.mul (f := f)
    letI h6 : Growth (fun x => f x * ob.cap.eval (4 * f x + g x + 1) 0 * f x) :=
      Growth.mul (g := f)
    letI h7 : Growth (fun x => f x * ob.cap.eval (4 * f x + g x + 1) 0 * f x + 4 * f x) :=
      Growth.add (g := fun x => 4 * f x)
    letI h8 : Growth
        (fun x => f x * ob.cap.eval (4 * f x + g x + 1) 0 * f x + 4 * f x + g x) :=
      Growth.add (g := g)
    letI hv : Growth (fun x => valueCap ob (f x) (g x)) := by
      unfold valueCap
      exact Growth.add (g := fun _ => 1)
    letI hg1 : Growth (fun x => g x + 1) := Growth.add (f := g) (g := fun _ => 1)
    letI hm : Growth (fun x => (g x + 1) * valueCap ob (f x) (g x)) :=
      Growth.mul (f := fun x => g x + 1)
    exact Growth.add (g := f)

def LoopInv (m k : ℕ) (y : Loop Store) : Prop :=
  SizeOK m y.2.2.2.2.1 ∧ SizeOK m y.2.2.2.2.2 ∧ y.1 < m ∧ y.2.1 ≤ m + k ∧
    y.2.2.1 ≤ m + k * valueCap ob m k ∧ 2 * y.2.2.2.1.length < m ∧
    ∀ p ∈ y.2.2.2.1, p.1 < valueCap ob m k ∧ p.2 < valueCap ob m k

theorem loop_step {m k : ℕ} {y : Loop Store} (h : LoopInv ob m k y) :
    LoopInv ob m (k + 1) (step E y) := by
  obtain ⟨rem, i, cost, bank, e, store⟩ := y
  obtain ⟨he, hs, hrem, hi, hc, hbl, hb⟩ := h
  obtain ⟨dir, members, load, table, bits, S, W, αμ, μ⟩ := e
  try dsimp only at he hs hrem hi hc hbl hb
  have he' := he
  simp only [SizeOK.pair_iff, SizeOK.nat_iff, sizeOK_parts] at he
  obtain ⟨hdir, hmem, ⟨hll, -, hload⟩, htable, hbits, hS, hW, hαμ, hμ⟩ := he
  set c := ob.cap.eval (4 * m + k + 1) 0 with hcdef
  have hm : 0 < m := by omega
  have hcnt : (Coordinates.read dir i).2 < m := by
    refine read_bound (fun p : ℕ × ℕ => p.2 < m) dir i (fun p hp => ?_) hm
    exact (hdir.2.2 p hp).2
  have hreq : SizeOK (4 * m + k + 1) (store, request (dir, members, load, table, bits, S, W, αμ, μ)
      i) := by
    unfold request
    simp only [SizeOK.pair_iff, SizeOK.nat_iff, Env.bits, Env.S, Env.W, Env.dir]
    refine ⟨hs.widen (by omega), by omega, by omega, by omega, by omega, ?_⟩
    refine sizeOK_ratios _ _ (by simp; omega) (fun p hp => ?_)
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hp
    unfold pointEntry pointIn
    dsimp only [Env.load, Env.αμ]
    have := read_bound (fun p : Parts => p.1 < m ∧ p.2 < m) load
      (Coordinates.read members ((Coordinates.read (Env.dir (dir, members, load, table, bits, S, W,
          αμ, μ)) i).1 + j))
      hload ⟨hm, hm⟩
    exact ⟨by exact lt_of_lt_of_le this.1 (by omega),
      by exact lt_of_lt_of_le this.2 (by omega), by omega⟩
  have hout := (SizeOK.pair_iff.mp (ob.size hreq)).2
  rw [← hcdef] at hout
  set a := answer E store (dir, members, load, table, bits, S, W, αμ, μ) i with ha
  have hout' : SizeOK c a := hout
  obtain ⟨hval, hgrads⟩ := SizeOK.pair_iff.mp hout'
  have hv1 : a.1.2 < c := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hval).2
  have htab : ∀ j, Coordinates.read table j ≤ m := by
    intro j
    refine (read_bound (fun v => v ≤ m) table j (fun v hv => ?_) (Nat.zero_le _))
    exact ((SizeOK.list_iff.mp htable).2 v hv).le
  have hfix : ∀ w : Words, w.2 ≤ c → fixW S μ table w < valueCap ob m k := by
    intro w hw
    have hmain : fixW S μ table w ≤ m * c * m := by
      have h1 : μ * w.2 ≤ m * c := Nat.mul_le_mul hμ.le hw
      unfold fixW
      try dsimp only
      split
      · exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul h1 (htab _))
      · exact (Nat.div_le_self _ _).trans (h1.trans (Nat.le_mul_of_pos_right _ hm))
    unfold valueCap
    rw [← hcdef]
    omega
  have hmono : valueCap ob m k ≤ valueCap ob m (k + 1) := valueCap_mono ob le_rfl (by omega)
  have hgrad : ∀ j, (Coordinates.read a.2 j).2.2 ≤ c := by
    intro j
    refine read_bound (fun w : ℕ × Words => w.2.2 ≤ c) a.2 j (fun w hw => ?_) (Nat.zero_le _)
    refine (((sizeOK_rows c a.2).mp hgrads).2.2 w hw w.2.2 ?_).le
    change w.2.2 ∈ [w.1, w.2.1.1, w.2.1.2, w.2.2]
    simp
  have hbank := foldl_set_bound
    (fun p : Parts => p.1 < valueCap ob m k ∧ p.2 < valueCap ob m k)
    (fun j => Coordinates.read members ((Coordinates.read dir i).1 + j))
    (fun j => if (Coordinates.read a.2 j).1 = 0 then (fixW S μ table (Coordinates.read a.2 j).2, 0)
      else (0, fixW S μ table (Coordinates.read a.2 j).2))
    (fun j => by
      have h1 := hfix _ (hgrad j)
      have h0 : 0 < valueCap ob m k := by omega
      try dsimp only
      split
      · exact ⟨h1, h0⟩
      · exact ⟨h0, h1⟩)
    bank hb (List.range (Coordinates.read dir i).2)
  have hstore : (E.run (store, request (dir, members, load, table, bits, S, W, αμ, μ) i)).1 =
      store := E.keeps _
  unfold LoopInv step
  try dsimp only [Env.S, Env.μ, Env.table]
  rw [← ha, hstore]
  refine ⟨he', hs, by omega, by omega, ?_, ?_, ?_⟩
  · have h1 := (hfix _ hv1.le).le.trans hmono
    have h2 := Nat.mul_le_mul_left k hmono
    rw [Nat.succ_mul]
    omega
  · change 2 * (nextBank _ i a bank).length < m
    unfold nextBank
    rw [show (List.range _).foldl (scatterStep _) bank = _ from rfl]
    exact lt_of_eq_of_lt (congrArg (2 * ·) hbank.1) hbl
  · intro p hp
    have := hbank.2 p hp
    exact ⟨lt_of_lt_of_le this.1 hmono, lt_of_lt_of_le this.2 hmono⟩

def loopBound (price : Loop Store → ℕ) : IterationBound (Kernel.call (step E) price) where
  cap := loopCap ob
  inv := LoopInv ob
  start := by
    intro m y h
    obtain ⟨rem, i, cost, bank, e, store⟩ := y
    obtain ⟨hrem, h⟩ := SizeOK.pair_iff.mp h
    obtain ⟨hi, h⟩ := SizeOK.pair_iff.mp h
    obtain ⟨hc, h⟩ := SizeOK.pair_iff.mp h
    obtain ⟨hbank, h⟩ := SizeOK.pair_iff.mp h
    obtain ⟨he, hs⟩ := SizeOK.pair_iff.mp h
    replace hrem := SizeOK.nat_iff.mp hrem
    replace hi := SizeOK.nat_iff.mp hi
    replace hc := SizeOK.nat_iff.mp hc
    obtain ⟨-, h2, h3⟩ := (sizeOK_parts _ _).mp hbank
    have hv : m ≤ valueCap ob m 0 := by unfold valueCap; omega
    exact ⟨he, hs, hrem, by simpa using hi.le, by simpa using hc.le, h2,
      fun p hp => ⟨lt_of_lt_of_le (h3 p hp).1 hv, lt_of_lt_of_le (h3 p hp).2 hv⟩⟩
  step := by
    intro m k x y j hx hr
    obtain ⟨rfl, -⟩ := hr
    exact loop_step ob hx
  fits := by
    intro m k y _ h
    obtain ⟨rem, i, cost, bank, e, store⟩ := y
    obtain ⟨he, hs, hrem, hi, hc, hbl, hb⟩ := h
    change SizeOK m e at he
    change SizeOK m store at hs
    change rem < m at hrem
    change i ≤ m + k at hi
    change cost ≤ m + k * valueCap ob m k at hc
    change 2 * bank.length < m at hbl
    change ∀ p ∈ bank, p.1 < valueCap ob m k ∧ p.2 < valueCap ob m k at hb
    have hV : 4 * m + k + 1 ≤ valueCap ob m k := by unfold valueCap; omega
    have hcap : (loopCap ob).eval m k = k * valueCap ob m k + valueCap ob m k + m := by
      change (k + 1) * valueCap ob m k + m = _
      rw [Nat.succ_mul]
    have hm : m ≤ (loopCap ob).eval m k := (loopCap ob).covers m k
    refine SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega), SizeOK.pair_iff.mpr
      ⟨SizeOK.nat_iff.mpr (by omega), SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr (by omega),
        SizeOK.pair_iff.mpr ⟨(sizeOK_parts _ _).mpr ⟨by omega, by omega,
          fun p hp => ?_⟩, SizeOK.pair_iff.mpr ⟨he.widen hm, hs.widen hm⟩⟩⟩⟩⟩
    have := hb p hp
    omega

end Bound

noncomputable def outputBound (E : Evaluator Store) : OutputBound E.run :=
  letI := E.region.growth
  Classical.choice (E.region.code.outputBound E.region.plan.correct)

noncomputable def loopRegion (E : Evaluator Store) : VerifiedRegion (loopF E) :=
  (VerifiedRegion.countdown remaining never (step E) (stepRegion E) (loopProbe Store)
    (fun _ _ => rfl) (loopBound (outputBound E) (stepRegion E).plan.cost)).congr
      (fun y => run_never (step E) y.1 y)

theorem loopRegion_cost (E : Evaluator Store) (y : Loop Store) :
    (loopRegion E).plan.cost y =
      Countdown.metered remaining never (step E) (stepRegion E).plan.cost y := rfl


/-- Everything alive at the feasibility branch. -/
abbrev Live (Store : Type) :=
  ArcRowsWords.Input × List ℕ × List ℕ × List ℕ × List Parts × List (ℕ × ℕ) × List ℕ × List ℕ
      × List Parts × List Parts × List Parts × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Store

/-- What the returned reply is built from. -/
abbrev Kept (Store : Type) :=
  List Parts × List Parts × List ℕ × List Parts × ℕ × Store

/-! ## The stages up to the feasibility check -/

noncomputable def p1 (E : Evaluator Store) :=
  let w := Wire.id (Store × Call)
  (wired
    (Wire.pair (Wire.pair (Wire.pair w.snd.snd.snd.fst.fst (Wire.pair w.snd.snd.fst.fst
      (Wire.pair w.snd.snd.snd.fst.snd.fst (Wire.pair w.snd.snd.snd.fst.snd.snd.fst
      w.snd.snd.snd.fst.snd.snd.snd)))) w.snd.snd.snd.snd.snd.snd) (Wire.pair w.fst (Wire.pair
      w.snd.fst.fst (Wire.pair w.snd.fst.snd.fst (Wire.pair w.snd.fst.snd.snd.fst (Wire.pair
      w.snd.fst.snd.snd.snd.fst (Wire.pair w.snd.fst.snd.snd.snd.snd.fst (Wire.pair
      w.snd.fst.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.fst.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.fst.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.fst.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.fst.snd.snd.snd.snd.snd.snd.snd.snd.snd (Wire.pair w.snd.snd.fst.fst (Wire.pair
      w.snd.snd.fst.snd.fst (Wire.pair w.snd.snd.fst.snd.snd.fst (Wire.pair
      w.snd.snd.fst.snd.snd.snd.fst (Wire.pair w.snd.snd.fst.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.fst.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.fst.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.fst.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.fst.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.fst.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.fst.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.fst.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.fst.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd (Wire.pair
      w.snd.snd.snd.snd.fst w.snd.snd.snd.snd.snd.fst)))))))))))))))))))))))))) (by wires)).thenDo
      ((priceRegion).first _)

noncomputable def p2 (E : Evaluator Store) :=
  let w := out (p1 E)
  (wired
    (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst
      (Wire.pair w.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd
      w.fst)))))))))))))))))))))))))) (by wires)).thenDo ((capRegion).first _)

noncomputable def p3 (E : Evaluator Store) :=
  let w := out (p2 E)
  (wired
    (Wire.pair (Wire.pair w.snd.snd.fst.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst))
      (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair w.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd
      (Wire.pair w.fst.fst w.fst.snd)))))))))))))))))))))))))) (by wires)).thenDo
      ((weightRegion).first _)

noncomputable def p4 (E : Evaluator Store) :=
  let w := out (p3 E)
  (wired
    (Wire.pair w.snd.snd.fst.snd.fst (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair
      w.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd
      (Wire.pair w.fst.fst.snd.fst (Wire.pair w.fst.fst.snd.snd
      w.fst.snd))))))))))))))))))))))))))))) (by wires)).thenDo ((oneRegion).first _)

noncomputable def p5 (E : Evaluator Store) :=
  let w := out (p4 E)
  (wired
    (Wire.pair (Wire.pair w.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst)))
      (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair w.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd)))))))))))))))))))))))))) (by wires)).thenDo ((blendRegion).first _)

noncomputable def p6 (E : Evaluator Store) :=
  let w := out (p5 E)
  (wired
    (Wire.pair (Wire.pair w.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst)) (Wire.pair
      w.snd.fst (Wire.pair w.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.fst)))))))))))))))))))))))) (by wires)).thenDo ((forestRegion).first _)

noncomputable def p7 (E : Evaluator Store) :=
  let w := out (p6 E)
  (wired
    (Wire.pair (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd
      w.snd.snd.snd.snd.snd.fst) (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair
      w.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.fst.fst (Wire.pair w.fst.snd.fst w.fst.snd.snd))))))))))))))))))))))))) (by
      wires)).thenDo ((routeCapRegion).first _)

noncomputable def p8 (E : Evaluator Store) :=
  let w := out (p7 E)
  (wired
    (Wire.pair w.fst.fst.snd (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair
      w.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd
      (Wire.pair w.fst.fst.fst w.fst.snd))))))))))))))))))))))))))) (by wires)).thenDo
      ((copyRegion).first _)

noncomputable def p9 (E : Evaluator Store) :=
  let w := out (p8 E)
  (wired
    (Wire.pair (Wire.pair (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst)
      w.fst.snd) (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair w.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd
      w.fst.fst)))))))))))))))))))))))))) (by wires)).thenDo ((residualRegion).first _)

noncomputable def p10 (E : Evaluator Store) :=
  let w := out (p9 E)
  (wired
    (Wire.pair (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair (Wire.pair w.fst.fst.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst))
      w.fst.snd)) (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair w.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd
      w.fst.fst.snd)))))))))))))))))))))))) (by wires)).thenDo ((routeRegion).first _)

noncomputable def p11 (E : Evaluator Store) :=
  let w := out (p10 E)
  (wired
    (Wire.pair (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd
      w.fst.snd) (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair w.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.fst.fst)))))))))))))))))))))))) (by wires)).thenDo ((addRegion).first _)

noncomputable def p12 (E : Evaluator Store) :=
  let w := out (p11 E)
  (wired
    (Wire.pair (Wire.pair (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst)))
      (Wire.zero _)) (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair w.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd)))))))))))))))))))))) (by wires)).thenDo ((marginRegion).first _)

noncomputable def p13 (E : Evaluator Store) :=
  let w := out (p12 E)
  (wired
    (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair w.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd
      (Wire.pair w.fst.fst.snd.fst (Wire.pair w.fst.fst.snd.snd.fst
      w.fst.snd))))))))))))))))))))))))) (by wires)).thenDo ((zeroRegion).first _)

noncomputable def p14 (E : Evaluator Store) :=
  let w := out (p13 E)
  (wired
    (Wire.pair (Wire.pair (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst)
      w.fst.snd) (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair w.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd))))))))))))))))))))))) (by wires)).thenDo ((balanceRegion).first _)

noncomputable def p15 (E : Evaluator Store) :=
  let w := out (p14 E)
  (wired
    (Wire.pair (Wire.pair (Wire.pair w.fst.fst.fst.fst (Wire.pair w.fst.snd
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst))
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd)
      (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair w.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.fst.fst.fst w.fst.fst.snd))))))))))))))))))))))) (by wires)).thenDo
      ((compareRegion).first _)

noncomputable def p16 (E : Evaluator Store) :=
  let w := out (p15 E)
  wired
    (Wire.pair w.fst.snd (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.fst (Wire.pair w.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.snd.fst))))))))))))))))))))))) (by wires)

noncomputable def preF (E : Evaluator Store) (x : Store × Call) :=
  fn (p16 E) (fn (p15 E) (fn (p14 E) (fn (p13 E) (fn (p12 E) (fn (p11 E) (fn (p10 E) (fn (p9
      E) (fn (p8 E) (fn (p7 E) (fn (p6 E) (fn (p5 E) (fn (p4 E) (fn (p3 E) (fn (p2 E) (fn (p1 E)
      (x))))))))))))))))

set_option maxHeartbeats 4000000 in
-- Composing the stages of one pipeline.
noncomputable def preRegion (E : Evaluator Store) : VerifiedRegion (preF E) := by
  let c1 := (opq (p1 E))
  let c2 := c1.thenDo (opq (p2 E))
  let c3 := c2.thenDo (opq (p3 E))
  let c4 := c3.thenDo (opq (p4 E))
  let c5 := c4.thenDo (opq (p5 E))
  let c6 := c5.thenDo (opq (p6 E))
  let c7 := c6.thenDo (opq (p7 E))
  let c8 := c7.thenDo (opq (p8 E))
  let c9 := c8.thenDo (opq (p9 E))
  let c10 := c9.thenDo (opq (p10 E))
  let c11 := c10.thenDo (opq (p11 E))
  let c12 := c11.thenDo (opq (p12 E))
  let c13 := c12.thenDo (opq (p13 E))
  let c14 := c13.thenDo (opq (p14 E))
  let c15 := c14.thenDo (opq (p15 E))
  let c16 := c15.thenDo (opq (p16 E))
  exact c16.congr (fun _ => rfl)

/-! ## The stages of the evaluator pass -/

noncomputable def v1 (E : Evaluator Store) :=
  let w := Wire.id (ℕ × Live Store)
  (wired
    (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.fst (Wire.pair
      w.snd.snd.fst (Wire.pair w.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd)))))))))))))))))))))) (by wires)).thenDo ((copyRegion).first _)

noncomputable def v2 (E : Evaluator Store) :=
  let w := out (v1 E)
  (wired
    (Wire.pair (Wire.pair (Wire.pair w.snd.fst.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair
      w.snd.snd.snd.fst w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst))) w.fst.snd) (Wire.pair
      w.snd.fst (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd
      w.fst.fst)))))))))))))))))))) (by wires)).thenDo ((loadRegion).first _)

noncomputable def v3 (E : Evaluator Store) :=
  let w := out (v2 E)
  (wired
    (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.fst
      (Wire.pair w.snd.snd.fst (Wire.pair w.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd (Wire.pair
      w.fst.fst.snd.fst (Wire.pair w.fst.fst.snd.snd.fst (Wire.pair w.fst.fst.snd.snd.snd
      w.fst.snd)))))))))))))))))))))))) (by wires)).thenDo ((logRegion).first _)

noncomputable def v4 (E : Evaluator Store) :=
  let w := out (v3 E)
  (wired
    (Wire.pair w.fst (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair w.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd)))))))))))))))))))))))) (by wires)).thenDo ((add2Region).first _)

noncomputable def v5 (E : Evaluator Store) :=
  let w := out (v4 E)
  (wired
    (Wire.pair (Wire.pair w.fst w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst)
      (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair w.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd)))))))))))))))))))))))) (by wires)).thenDo ((tableFillRegion).first _)

noncomputable def v6 (E : Evaluator Store) :=
  let w := out (v5 E)
  (wired
    (Wire.pair (Wire.pair (Wire.pair w.fst.fst.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst) w.fst.snd) (Wire.pair w.snd.fst
      (Wire.pair w.snd.snd.fst (Wire.pair w.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd)))))))))))))))))))))))) (by wires)).thenDo ((tableRegion).first _)

noncomputable def v7 (E : Evaluator Store) :=
  let w := out (v6 E)
  (wired
    (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair
      w.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd
      w.fst.snd)))))))))))))))))))))))) (by wires)).thenDo ((lengthRegion).first _)

noncomputable def v8 (E : Evaluator Store) :=
  let w := out (v7 E)
  (wired
    (Wire.pair (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd.snd.fst) (Wire.pair w.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair
      w.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd
      (Wire.pair w.fst.fst w.fst.snd)))))))))))))))))))))))))) (by wires)).thenDo
      ((mulRegion).first _)

noncomputable def v9 (E : Evaluator Store) :=
  let w := out (v8 E)
  (wired
    (Wire.pair (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd
      (Wire.pair (Wire.zero _) (Wire.pair (Wire.zero _) (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.fst
      w.snd.snd.snd.snd.snd.snd.snd.fst))))))))
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst)))))
      (Wire.pair w.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.fst (Wire.pair w.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst
      (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd)))))))))))))))) (by wires)).thenDo ((loopRegion E).first _)

noncomputable def v10 (E : Evaluator Store) :=
  let w := out (v9 E)
  (wired
    (Wire.pair (Wire.pair (Wire.pair w.snd.fst.snd.fst (Wire.pair w.snd.fst (Wire.pair
      w.snd.snd.fst (Wire.pair w.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.fst.snd.snd.snd.fst w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst))))))))
      (Wire.pair (Wire.zero _) (Wire.zero _))) (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd (Wire.pair
      w.fst.snd.snd.fst (Wire.pair w.fst.snd.snd.snd.snd.fst.snd.snd.snd.snd.snd.snd.snd.snd
      w.fst.snd.snd.snd.snd.snd))))))))))))) (by wires)).thenDo ((gapRegion).first _)

noncomputable def v11 (E : Evaluator Store) :=
  let w := out (v10 E)
  (wired
    (Wire.pair (Wire.pair w.fst.snd (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst
      (Wire.pair w.fst.fst.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst)))))))))) (Wire.pair w.snd.fst (Wire.pair
      w.fst.fst.snd.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.fst (Wire.pair
      w.fst.fst.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd)))))) (by wires)).thenDo
      ((testRegion).first _)

noncomputable def verdictF (E : Evaluator Store) (x : ℕ × Live Store) :=
  fn (v11 E) (fn (v10 E) (fn (v9 E) (fn (v8 E) (fn (v7 E) (fn (v6 E) (fn (v5 E) (fn (v4 E) (fn
      (v3 E) (fn (v2 E) (fn (v1 E) (x)))))))))))

set_option maxHeartbeats 4000000 in
-- Composing the stages of one pipeline.
noncomputable def verdictRegion (E : Evaluator Store) : VerifiedRegion (verdictF E) := by
  let c1 := (opq (v1 E))
  let c2 := c1.thenDo (opq (v2 E))
  let c3 := c2.thenDo (opq (v3 E))
  let c4 := c3.thenDo (opq (v4 E))
  let c5 := c4.thenDo (opq (v5 E))
  let c6 := c5.thenDo (opq (v6 E))
  let c7 := c6.thenDo (opq (v7 E))
  let c8 := c7.thenDo (opq (v8 E))
  let c9 := c8.thenDo (opq (v9 E))
  let c10 := c9.thenDo (opq (v10 E))
  let c11 := c10.thenDo (opq (v11 E))
  exact c11.congr (fun _ => rfl)

noncomputable def skipRegion (E : Evaluator Store) :=
  let w := Wire.id (ℕ × Live Store)
  wired
    (Wire.pair (Wire.zero _) (Wire.pair w.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst (Wire.pair
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd.snd)))))) (by wires)

/-! ## The stages of the reply -/

noncomputable def q1 (E : Evaluator Store) :=
  let w := Wire.id (ℕ × Kept Store)
  (wired
    (Wire.pair (Wire.pair w.snd.fst w.snd.snd.fst) (Wire.pair w.fst (Wire.pair w.snd.snd.snd.fst
      (Wire.pair w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd.fst
      w.snd.snd.snd.snd.snd.snd))))) (by wires)).thenDo ((addRegion).first _)

noncomputable def q2 (E : Evaluator Store) :=
  let w := out (q1 E)
  (wired
    (Wire.pair (Wire.pair w.snd.snd.fst w.snd.snd.snd.fst) (Wire.pair w.snd.fst (Wire.pair
      w.snd.snd.snd.snd.fst (Wire.pair w.snd.snd.snd.snd.snd w.fst)))) (by wires)).thenDo
      ((gatherRegion).first _)

noncomputable def q3 (E : Evaluator Store) :=
  let w := out (q2 E)
  wired
    (Wire.pair w.snd.snd.snd.fst (Wire.pair w.snd.fst (Wire.pair w.snd.snd.snd.snd (Wire.pair
      w.fst.snd w.snd.snd.fst)))) (by wires)

noncomputable def postF (E : Evaluator Store) (x : ℕ × Kept Store) :=
  fn (q3 E) (fn (q2 E) (fn (q1 E) (x)))

set_option maxHeartbeats 4000000 in
-- Composing the stages of one pipeline.
noncomputable def postRegion (E : Evaluator Store) : VerifiedRegion (postF E) := by
  let c1 := (opq (q1 E))
  let c2 := c1.thenDo (opq (q2 E))
  let c3 := c2.thenDo (opq (q3 E))
  exact c3.congr (fun _ => rfl)

/-! ## The whole exit -/

noncomputable def checkedRegion (E : Evaluator Store) :=
  VerifiedRegion.branch (fun x : ℕ × Live Store => x.1 = 0) (flagProbe (Live Store))
    (verdictRegion E) (opq (skipRegion E))

noncomputable def exitRegion (E : Evaluator Store) :=
  ((preRegion E).thenDo (checkedRegion E)).thenDo (postRegion E)

end BlockFlow.Word.Exit.Region
