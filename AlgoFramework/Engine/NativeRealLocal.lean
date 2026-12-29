import Engine.NativeRealProgram.Basic
import Engine.CodeFragmentUntil

/-! # Inline register instructions in a native loop

A statically known list compiles directly, using one native
instruction per record. The runtime register bank may be placed
at any fixed offset. The same semantic steps are used by the
interpreter for dynamically supplied circuit records. -/
namespace Engine.NativeReal.LocalCode

open Formalgo RegisterProgram

variable {n : ℕ}
abbrev Bank (n : ℕ) := Fin n → ℝ
abbrev Block := ℕ → Code

def segment (r n : ℕ) : Segment := ⟨r,n⟩

/-- Every run is uniform over placements and surrounding memory. -/
def Runs (p : Block) (x y : Bank n) (k : ℕ) : Prop :=
  ∀ r (t : Memory), (segment r n).Rep x t →
    ∃ u, (p r).Runs sem t u k ∧ (segment r n).Rep y u ∧
      PreservesOutside t u (segment r n).contains

def instruction (i : Step n) (r : ℕ) : Code :=
  match i with
  | .literal j a => constant (r+j.val) a
  | .move j l => copy (r+j.val) (r+l.val)
  | .binary j op l k => binary op (r+j.val) (r+l.val) (r+k.val)

variable {x y z : Bank n} {p q : Block} {a b : ℕ}

theorem execute (i : Step n) (x : Bank n) : Runs (instruction i) x (i.run x) 1 := by
  intro r t ht
  let s := segment r n
  let dst := s.addr i.target
  have hr : (instruction i r).Runs sem t (t.write dst (i.value x)) 1 := by
    have hx (j : Fin n) : t.read (r+j.val) = x j := ht j
    unfold dst
    cases i with
    | literal j c => exact constant_runs _ _ _
    | move j l =>
      rw [Step.value,← hx l]
      exact copy_runs _ _ _
    | binary j op l k =>
      rw [Step.value,← hx l,← hx k]
      exact binary_runs _ _ _ _ _
  refine ⟨_,hr,?_,(PreservesOutside.write t dst _).mono ?_⟩
  · intro j
    by_cases h : j = i.target
    · subst j
      simp [Step.run,Tape.write,dst,s]
    have hne : s.addr j ≠ dst := fun he => h (s.addr_injective he)
    change (if s.addr j = dst then i.value x else t.read (s.addr j)) =
      Function.update x i.target (i.value x) j
    rw [if_neg hne,ht j]
    exact (Function.update_of_ne h (i.value x) x).symm
  · rintro j rfl
    exact s.contains_addr _

def seq (p q : Block) : Block := fun r => (p r).thenDo (q r)

theorem Runs.seq (hp : Runs p x y a) (hq : Runs q y z b) :
    Runs (LocalCode.seq p q) x z (a+b) := by
  intro r t ht
  obtain ⟨u,hu,hy,h₁⟩ := hp r t ht
  obtain ⟨v,hv,hz,h₂⟩ := hq r u hy
  exact ⟨v,hu.thenDo hv,hz,fun i hi => (h₂ i hi).trans (h₁ i hi)⟩

def emit : RegisterProgram.Program n → Block
  | [] => fun _ => CodeFragment.skip _
  | i :: is => seq (instruction i) (emit is)

theorem emit_runs (is : RegisterProgram.Program n) (x : Bank n) :
    Runs (emit is) x (run is x) is.length := by
  induction is generalizing x with
  | nil => exact fun _ t h => ⟨t,CodeFragment.runs_skip _ _,h,fun _ _ => rfl⟩
  | cons i is ih =>
    rw [List.length_cons,Nat.add_comm]
    exact (execute i x).seq (ih _)


def loop (i j : Fin n) (p : Block) : Block := fun r =>
  CodeFragment.repeatUntil (equal (r+i.val) (r+j.val)) (p r)

theorem stop (i j : Fin n) (p : Block) (he : x i = x j) :
    Runs (loop i j p) x x 1 := by
  intro r t ht
  have hh : t.read (r+i.val) = t.read (r+j.val) :=
    (ht i).trans (he.trans (ht j).symm)
  exact ⟨t,CodeFragment.until_stop (equal_true t _ _ hh),ht,fun _ _ => rfl⟩

theorem more {i j : Fin n} (he : x i ≠ x j) (h : Runs p x y a)
    (htail : Runs (loop i j p) y z b) : Runs (loop i j p) x z (a+b+1) := by
  intro r t ht
  have hn : t.read (r+i.val) ≠ t.read (r+j.val) :=
    fun hh => he ((ht i).symm.trans (hh.trans (ht j)))
  obtain ⟨u,hu,hy,h₁⟩ := h r t ht
  obtain ⟨v,hv,hz,h₂⟩ := htail r u hy
  exact ⟨v,CodeFragment.until_step (equal_false t _ _ hn) hu hv,hz,
    fun l hl => (h₂ l hl).trans (h₁ l hl)⟩

end Engine.NativeReal.LocalCode
