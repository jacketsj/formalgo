import Formalgo.Lib.IR.Specification
import Formalgo.Core.TDAlgorithm
import Mathlib.Data.Nat.Log

/-! Relating a finite numeric input code to the word size selected by a TD
algorithm. A bound on every encoded word and on the code length is enough;
no evaluation of the source algorithm is needed for this observation. -/

namespace Engine.WordMetric

open Formalgo Formalgo.Lib.IR

/-- All words in the standard natural encoding fit a given magnitude. -/
def Fits {A : Type*} [Code A Nat] (cap : Nat) (x : A) : Prop :=
  ∀ w ∈ Code.encode (Value := Nat) x, w ≤ cap

theorem nat {cap x : Nat} (h : x ≤ cap) : Fits cap x := by
  intro w hw
  change w ∈ [x] at hw
  obtain rfl := List.mem_singleton.mp hw
  exact h

theorem prod {A B : Type*} [Code A Nat] [Code B Nat] {cap : Nat} {a : A} {b : B}
    (ha : Fits cap a) (hb : Fits cap b) : Fits cap (a,b) := by
  intro w hw
  change w ∈ Code.encode (Value := Nat) a ++ Code.encode (Value := Nat) b at hw
  exact (List.mem_append.mp hw).elim (ha w) (hb w)

theorem list {A : Type*} [Code A Nat] {cap : Nat} {xs : List A}
    (hlen : xs.length ≤ cap) (h : ∀ x ∈ xs, Fits cap x) : Fits cap xs := by
  intro w hw
  change w ∈ xs.length :: xs.flatMap (Code.encode (Value := Nat)) at hw
  rcases List.mem_cons.mp hw with he | he
  · exact he ▸ hlen
  · obtain ⟨a, ha, hw⟩ := List.mem_flatMap.mp he
    exact h a ha w hw

theorem nat_iff (cap n : Nat) : Fits cap n ↔ n ≤ cap := by
  constructor
  · intro h
    exact h n (by change n ∈ [n]; simp)
  · exact nat

theorem prod_iff {A B : Type*} [Code A Nat] [Code B Nat] (cap : Nat) (a : A) (b : B) :
    Fits cap (a,b) ↔ Fits cap a ∧ Fits cap b := by
  constructor
  · intro h
    exact ⟨fun w hw => h w (List.mem_append_left _ hw),
      fun w hw => h w (List.mem_append_right _ hw)⟩
  · rintro ⟨ha,hb⟩
    exact prod ha hb

theorem list_iff {A : Type*} [Code A Nat] (cap : Nat) (xs : List A) :
    Fits cap xs ↔ xs.length ≤ cap ∧ ∀ a ∈ xs, Fits cap a := by
  constructor
  · intro h
    refine ⟨h _ (by change xs.length ∈ xs.length :: _; simp), ?_⟩
    intro a ha w hw
    apply h w
    change w ∈ xs.length :: xs.flatMap (Code.encode (Value := Nat))
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a,ha,hw⟩)
  · rintro ⟨hlen,h⟩
    exact list hlen h

/-- The metric itself always bounds the storage words. -/
theorem fits_metric {A : Type*} [Code A Nat] (x : A) : Fits (inputMetric x) x :=
  fun _ hw => le_inputMetric x hw

/-- The input metric includes both the largest word and the code length. -/
theorem metric_le {A : Type*} [Code A Nat] {cap : Nat} {x : A}
    (h : Fits cap x) (hlen : (Code.encode (Value := Nat) x).length ≤ cap) :
    inputMetric x ≤ cap := by
  unfold inputMetric
  let words := Code.encode (Value := Nat) x
  change words.foldr max words.length ≤ cap
  have aux (ws : List Nat) (init : Nat) (hi : init ≤ cap)
      (hw : ∀ w ∈ ws, w ≤ cap) : ws.foldr max init ≤ cap := by
    induction ws with
    | nil => exact hi
    | cons w rest ih => exact max_le (hw w (by simp)) (ih (fun a ha => hw a (by simp [ha])))
  exact aux words words.length hlen h

/-- A polynomial bound on the natural input metric gives a linear bound
on the input logarithm used by the TD word-size selector. -/
theorem log_le {A : Type*} [Code A Nat] {x : A} {bits : Nat}
    (h : inputMetric x ≤ 2 ^ bits) : Nat.log 2 (inputMetric x) ≤ bits := by
  exact (Nat.log_mono_right h).trans_eq (Nat.log_pow (by decide) bits)

/-- Any TD algorithm whose word-size selector is bounded by `scale * logInputSize` selects
at most an affine function of the input bit budget. -/
theorem wordSize_le {Instruction : Nat → Type*} {PC Input Output : Type*}
    [Fintype PC] [Code Input Nat] (a : TDAlgorithm Instruction PC Input Output)
    {scale : Nat} (hbits : ∀ y, a.wordBits y ≤ scale * TDMachine.logInputSize y)
    (x : Input) {bits : Nat} (h : inputMetric x ≤ 2 ^ bits) :
    a.wordSize x ≤ a.width + scale * (bits + 1) := by
  have h1 : a.wordBits x ≤ scale * (bits + 1) :=
    (hbits x).trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right (log_le h) 1))
  exact max_le (Nat.le_add_right _ _) (h1.trans (Nat.le_add_left _ _))

end Engine.WordMetric
