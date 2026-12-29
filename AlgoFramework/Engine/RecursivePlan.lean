import Engine.Interaction
import Mathlib.Data.List.Forall2

/-! A recurrence with one recursive child can save a frame on descent
and apply it during unwinding. The mathematical recursion, its
representations, and the executable traversal are independent. -/
namespace Engine

structure Recursion (A F B : Type) where
  done : A → Prop
  base : A → B
  child : A → A
  save : A → F
  combine : F → B → B

namespace Recursion
variable {A F B X G Y : Type}

/-- Mathematical correctness and termination only on valid arguments. -/
structure Solves (r : Recursion A F B) (valid : A → Prop) (f : A → B) (rank : A → Nat) :
    Prop where
  base_eq : ∀ a, valid a → r.done a → f a = r.base a
  step_eq : ∀ a, valid a → ¬ r.done a → f a = r.combine (r.save a) (f (r.child a))
  child_valid : ∀ a, valid a → ¬ r.done a → valid (r.child a)
  drop : ∀ a, valid a → ¬ r.done a → rank (r.child a) < rank a

/-- Save one frame per nonterminal argument. -/
def descend (r : Recursion A F B) : Kernel (A × List F) (A × List F) :=
  Kernel.loop (fun s => ¬ r.done s.1)
    (Kernel.act (fun s => (r.child s.1, r.save s.1 :: s.2)))

/-- Remove and apply the top frame until the stack is empty. -/
def unwind (r : Recursion A F B) [Inhabited F] : Kernel (B × List F) (B × List F) :=
  Kernel.loop (fun s => s.2 ≠ [])
    (Kernel.act (fun s => (r.combine (s.2.headD default) s.1, s.2.tail)))

/-- Execute using a supplied frame stack, returning that stack after
unwinding so its storage can be reused by another invocation. -/
def planWithFrames (r : Recursion A F B) [Inhabited F] : Kernel (A × List F) (B × List F) :=
  r.descend.thenDo ((Kernel.act (fun s => (r.base s.1, s.2))).thenDo r.unwind)

/-- Initialize and project away an empty frame stack for a standalone
invocation. -/
def plan (r : Recursion A F B) [Inhabited F] : Kernel A B :=
  (r.planWithFrames.prepare (fun a => (a, ([] : List F)))).map Prod.fst

/-- Compatibility of a concrete recursion with an abstract one, for
frames whose interpretation is independent of the rest of the state. -/
structure Represents (r : Recursion A F B) (q : Recursion X G Y)
    (input : X → A → Prop) (frame : G → F → Prop) (output : Y → B → Prop) : Prop where
  test : ∀ x a, input x a → (q.done x ↔ r.done a)
  base : ∀ x a, input x a → r.done a → output (q.base x) (r.base a)
  child : ∀ x a, input x a → ¬ r.done a → input (q.child x) (r.child a)
  save : ∀ x a, input x a → ¬ r.done a → frame (q.save x) (r.save a)
  combine : ∀ y b g f, output y b → frame g f → output (q.combine g y) (r.combine f b)

/-- A frame can instead refer to data held in the current argument or
result representation. Old frame meanings must survive each descent,
base conversion and unwind step. This permits persistent storage to
grow while frames retain only their references. -/
structure PersistentRepresents (r : Recursion A F B) (q : Recursion X G Y)
    (input : X → A → Prop) (frameIn : X → G → F → Prop)
    (frameOut : Y → G → F → Prop) (output : Y → B → Prop) : Prop where
  test : ∀ x a, input x a → (q.done x ↔ r.done a)
  base : ∀ x a, input x a → r.done a → output (q.base x) (r.base a)
  child : ∀ x a, input x a → ¬ r.done a → input (q.child x) (r.child a)
  save : ∀ x a, input x a → ¬ r.done a → frameIn (q.child x) (q.save x) (r.save a)
  descFrame : ∀ x a, input x a → ¬ r.done a →
    ∀ g f, frameIn x g f → frameIn (q.child x) g f
  baseFrame : ∀ x a, input x a → r.done a →
    ∀ g f, frameIn x g f → frameOut (q.base x) g f
  combine : ∀ y b g f, output y b → frameOut y g f → output (q.combine g y) (r.combine f b)
  unwindFrame : ∀ y b g f, output y b → frameOut y g f →
    ∀ g' f', frameOut y g' f' → frameOut (q.combine g y) g' f'

namespace Represents

variable {r : Recursion A F B} {q : Recursion X G Y}
  {input : X → A → Prop} {frame : G → F → Prop} {output : Y → B → Prop}

/-- State-independent frame interpretations need no transport laws. -/
theorem persistent (h : Represents r q input frame output) :
    PersistentRepresents r q input (fun _ => frame) (fun _ => frame) output where
  test := h.test
  base := h.base
  child := h.child
  save := h.save
  descFrame _ _ _ _ _ _ hr := hr
  baseFrame _ _ _ _ _ _ hr := hr
  combine := h.combine
  unwindFrame _ _ _ _ _ _ _ _ hr := hr

theorem refl (r : Recursion A F B) : Represents r r Eq Eq Eq where
  test := by rintro _ _ rfl; exact Iff.rfl
  base := by rintro _ _ rfl _; rfl
  child := by rintro _ _ rfl _; rfl
  save := by rintro _ _ rfl _; rfl
  combine := by rintro _ _ _ _ rfl rfl; rfl

end Represents

namespace PersistentRepresents

variable {r : Recursion A F B} {q : Recursion X G Y}
  {input : X → A → Prop} {frameIn : X → G → F → Prop}
  {frameOut : Y → G → F → Prop} {output : Y → B → Prop}
  {valid : A → Prop} {f : A → B} {rank : A → Nat}

private theorem descend_meets (h : PersistentRepresents r q input frameIn frameOut output)
    (solved : r.Solves valid f rank) {x : X} {a : A} (related : input x a) (ha : valid a) :
    q.descend.Meets (x, []) (fun s => q.done s.1 ∧ ∃ b fs, input s.1 b ∧ valid b ∧
      List.Forall₂ (frameIn s.1) s.2 fs ∧ s.2.length ≤ rank a ∧
      fs.foldl (fun z frame => r.combine frame z) (f b) = f a ∧
      (∀ g frame, frameIn x g frame → frameIn s.1 g frame)) (2 * rank a + 1) := by
  let inv (s : X × List G) (w : A × List F) :=
    input s.1 w.1 ∧ valid w.1 ∧ List.Forall₂ (frameIn s.1) s.2 w.2 ∧
      s.2.length + rank w.1 ≤ rank a ∧
      w.2.foldl (fun z frame => r.combine frame z) (f w.1) = f a ∧
      (∀ g frame, frameIn x g frame → frameIn s.1 g frame)
  have advance : ∀ s w, inv s w → ¬ q.done s.1 → ∃ t v k,
      (Kernel.act (fun s : X × List G => (q.child s.1, q.save s.1 :: s.2))).run s t k ∧
      inv t v ∧ 1 + k + 2 * rank v.1 ≤ 2 * rank w.1 := by
    rintro ⟨y, gs⟩ ⟨b, fs⟩ ⟨hr, hv, hf, hlen, hfold, held⟩ hg
    have more : ¬ r.done b := fun hd => hg ((h.test y b hr).mpr hd)
    have drop := solved.drop b hv more
    refine ⟨(q.child y, q.save y :: gs), (r.child b, r.save b :: fs), 1,
      ⟨rfl, rfl⟩, ⟨h.child y b hr more, solved.child_valid b hv more, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact .cons (h.save y b hr more) (hf.imp (h.descFrame y b hr more))
    · change gs.length + 1 + rank (r.child b) ≤ rank a
      change gs.length + rank b ≤ rank a at hlen
      omega
    · change fs.foldl (fun z frame => r.combine frame z)
        (r.combine (r.save b) (f (r.child b))) = f a
      rw [← solved.step_eq b hv more]
      exact hfold
    · exact fun g frame hf => h.descFrame y b hr more g frame (held g frame hf)
    · simp only
      omega
  have run := Kernel.meets_loop_with_witness inv (fun _ w => 2 * rank w.1) advance
    (x := (x, [])) (m := (a, []))
    ⟨related, ha, .nil, by simp, rfl, fun _ _ hf => hf⟩
  refine run.weaken ?_ le_rfl
  rintro s ⟨stop, ⟨b, fs⟩, hr, hv, hf, hlen, hfold, held⟩
  exact ⟨Classical.not_not.mp stop, b, fs, hr, hv, hf,
    Nat.le_trans (Nat.le_add_right _ _) hlen, hfold, held⟩

private theorem unwind_meets [Inhabited G]
    (h : PersistentRepresents r q input frameIn frameOut output)
    {y : Y} {b result : B} {gs : List G} {fs : List F}
    (related : output y b) (frames : List.Forall₂ (frameOut y) gs fs)
    (fold : fs.foldl (fun z frame => r.combine frame z) b = result) :
    q.unwind.Meets (y, gs) (fun s => output s.1 result ∧ s.2 = [] ∧
      ∀ g frame, frameOut y g frame → frameOut s.1 g frame) (2 * gs.length + 1) := by
  let inv (s : Y × List G) (w : B × List F) :=
    output s.1 w.1 ∧ List.Forall₂ (frameOut s.1) s.2 w.2 ∧
      w.2.foldl (fun z frame => r.combine frame z) w.1 = result ∧
      (∀ g frame, frameOut y g frame → frameOut s.1 g frame)
  have advance : ∀ s w, inv s w → s.2 ≠ [] → ∃ t v k,
      (Kernel.act (fun s : Y × List G => (q.combine (s.2.headD default) s.1, s.2.tail))).run
        s t k ∧ inv t v ∧ 1 + k + 2 * t.2.length ≤ 2 * s.2.length := by
    rintro ⟨z, gs⟩ ⟨b, fs⟩ ⟨hr, hf, hfold, held⟩ hg
    cases hf with
    | nil => exact False.elim (hg rfl)
    | @cons g frame gs fs hgf htail =>
      refine ⟨(q.combine g z, gs), (r.combine frame b, fs), 1, ⟨rfl, rfl⟩,
        ⟨h.combine z b g frame hr hgf, htail.imp (h.unwindFrame z b g frame hr hgf),
          hfold, ?_⟩, ?_⟩
      · exact fun g' frame' hf =>
          h.unwindFrame z b g frame hr hgf g' frame' (held g' frame' hf)
      · simp only [List.length_cons]
        omega
  have run := Kernel.meets_loop_with_witness inv (fun s _ => 2 * s.2.length) advance
    (x := (y, gs)) (m := (b, fs)) ⟨related, frames, fold, fun _ _ hf => hf⟩
  refine run.weaken ?_ le_rfl
  rintro ⟨z, remaining⟩ ⟨stop, ⟨b, fs⟩, hr, hf, hfold, held⟩
  have he : remaining = [] := Classical.not_not.mp stop
  subst remaining
  cases hf
  exact ⟨hfold ▸ hr, rfl, held⟩

/-- Execute with an initially empty supplied frame stack, returning it
empty for reuse. Every initially represented frame keeps its meaning. -/
theorem meetsKeepingWithFrames [Inhabited G]
    (h : PersistentRepresents r q input frameIn frameOut output)
    (solved : r.Solves valid f rank) {x : X} {a : A} (related : input x a) (ha : valid a) :
    q.planWithFrames.Meets (x, []) (fun y => output y.1 (f a) ∧ y.2 = [] ∧
      ∀ g frame, frameIn x g frame → frameOut y.1 g frame) (4 * rank a + 3) := by
  obtain ⟨⟨stop, gs⟩, i, hd, ⟨hdone, b, fs, hr, hv, hf, hlen, hfold, held⟩, hi⟩ :=
    h.descend_meets solved related ha
  have hdone' := (h.test stop b hr).mp hdone
  have hbase := h.base stop b hr hdone'
  have hframes := hf.imp (h.baseFrame stop b hr hdone')
  have hbaseFold : fs.foldl (fun z frame => r.combine frame z) (r.base b) = f a := by
    rw [← solved.base_eq b hv hdone']
    exact hfold
  obtain ⟨⟨result, rest⟩, j, hu, ⟨hy, hempty, preserve⟩, hj⟩ :=
    h.unwind_meets hbase hframes hbaseFold
  refine ⟨(result, rest), i + (1 + j), ?_, ⟨hy, hempty, ?_⟩, ?_⟩
  · exact ⟨(stop, gs), i, 1 + j, hd,
      ⟨(q.base stop, gs), 1, j, ⟨rfl, rfl⟩, hu, rfl⟩, rfl⟩
  · exact fun g frame hf =>
      preserve g frame (h.baseFrame stop b hr hdone' g frame (held g frame hf))
  · change gs.length ≤ rank a at hlen
    change j ≤ 2 * gs.length + 1 at hj
    omega

theorem meetsWithFrames [Inhabited G] (h : PersistentRepresents r q input frameIn frameOut output)
    (solved : r.Solves valid f rank) {x : X} {a : A} (related : input x a) (ha : valid a) :
    q.planWithFrames.Meets (x, []) (fun y => output y.1 (f a) ∧ y.2 = []) (4 * rank a + 3) :=
  (h.meetsKeepingWithFrames solved related ha).weaken (fun _ hy => ⟨hy.1, hy.2.1⟩) le_rfl

/-- Execute from any related valid argument. All initially represented
frames remain represented in the result. -/
theorem meetsKeeping [Inhabited G] (h : PersistentRepresents r q input frameIn frameOut output)
    (solved : r.Solves valid f rank) {x : X} {a : A} (related : input x a) (ha : valid a) :
    q.plan.Meets x (fun y => output y (f a) ∧
      ∀ g frame, frameIn x g frame → frameOut y g frame) (4 * rank a + 5) := by
  have run := Kernel.Meets.prepare (fun x => (x, [])) (h.meetsKeepingWithFrames solved related ha)
  exact (run.map Prod.fst (fun _ hy => ⟨hy.1, hy.2.2⟩)).weaken
    (fun _ hy => hy) (by omega)

theorem meets [Inhabited G] (h : PersistentRepresents r q input frameIn frameOut output)
    (solved : r.Solves valid f rank) {x : X} {a : A} (related : input x a) (ha : valid a) :
    q.plan.Meets x (fun y => output y (f a)) (4 * rank a + 5) :=
  (h.meetsKeeping solved related ha).weaken (fun _ hy => hy.1) le_rfl

end PersistentRepresents

namespace Represents

variable {r : Recursion A F B} {q : Recursion X G Y}
  {input : X → A → Prop} {frame : G → F → Prop} {output : Y → B → Prop}
  {valid : A → Prop} {f : A → B} {rank : A → Nat}

theorem meetsWithFrames [Inhabited G] (h : Represents r q input frame output)
    (solved : r.Solves valid f rank) {x : X} {a : A} (related : input x a) (ha : valid a) :
    q.planWithFrames.Meets (x, []) (fun y => output y.1 (f a) ∧ y.2 = []) (4 * rank a + 3) :=
  h.persistent.meetsWithFrames solved related ha

theorem meets [Inhabited G] (h : Represents r q input frame output)
    (solved : r.Solves valid f rank) {x : X} {a : A} (related : input x a) (ha : valid a) :
    q.plan.Meets x (fun y => output y (f a)) (4 * rank a + 5) :=
  h.persistent.meets solved related ha

end Represents

theorem Solves.meetsWithFrames [Inhabited F] {r : Recursion A F B}
    {valid : A → Prop} {f : A → B} {rank : A → Nat}
    (h : r.Solves valid f rank) {a : A} (ha : valid a) :
    r.planWithFrames.Meets (a, []) (fun y => y.1 = f a ∧ y.2 = []) (4 * rank a + 3) :=
  (Represents.refl r).meetsWithFrames h rfl ha

theorem Solves.meets [Inhabited F] {r : Recursion A F B}
    {valid : A → Prop} {f : A → B} {rank : A → Nat}
    (h : r.Solves valid f rank) {a : A} (ha : valid a) :
    r.plan.Meets a (fun y => y = f a) (4 * rank a + 5) :=
  (Represents.refl r).meets h rfl ha

end Recursion
end Engine
