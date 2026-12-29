import BlockFlow.MaxFlow.Public.Width

/-! # Charge a full tape selected by the public dimensions

Take a tape of length (m+1) A v^b. Its length depends only on
the number of edges and the bit parameter. All surplus bits remain
independent and are included in every runtime estimate.
-/
namespace BlockFlow.MaxFlow.Public.Setup
open Engine Engine.Wide Formalgo Formalgo.Algorithms.MaxFlow MachineKit.Control
open WordFlow

def length (A b : ℕ) (P : Input) := (P.m+1)*(A*(Pack.labelBits P+1)^b)
def digits (A b : ℕ) (G : Network) := G.time A b

variable (s : Setup) (A b : ℕ)

def Covers : Prop :=
  ∀ P : Input, WordFlow.reserve P s.a ≤ s.W P ∧ s.W P < s.L P ∧
    tapeLength P s.a ≤ length A b P ∧ length A b P ≤ s.T P ∧
    ∀ xs : List (Fin 2), xs.length = length A b P →
      Size.SizedRun s.p P s.a (s.W P) (s.L P) (s.T P) xs

-- Sketch: The reliability law applies whenever the allocation
-- covers the solver's requests, including unused suffix bits.
theorem failure_full (h : s.Covers A b) (P : Input) :
    (Independent.Law.uniform (Fin 2)).probability (length A b P)
      (fun xs => Return.result P (s.result P xs) = none) ≤ 1 / ((P.m : ℚ)+1)^s.a :=
  WordFlow.numerical_failure P BlockFlow.Impl.CMGGame.LocalNodeWords.node_live
    BlockFlow.Impl.CMGGame.LocalNodeWords.concrete_replay Installed.coeff Installed.degree
    Installed.metric s.a (s.W P) (length A b P) (h P).1 (h P).2.2.1

theorem run_full (h : s.Covers A b) (P : Input) (xs : List (Fin 2))
    (hx : xs.length = length A b P) :
    s.run (raw P xs) = Cut.output (Read.clipped (limit P) (s.result P xs)) := by
  obtain ⟨K,d,hp⟩ := VM.binaryArithmetic.priced
  unfold run
  rw [generated_eq]
  exact congrArg Cut.output (s.execute_sized P xs hp ((h P).2.2.2.2 xs hx)).1

-- Sketch: The common budget pays for the extra bits and the
-- entire program, including both adapters, on every full tape.
theorem bound_full (h : s.Covers A b) (H : ℕ) :
    ∃ C d : ℕ, ∀ G : Input,
      length A b G ≤ (G.m+1)*(C*(Pack.labelBits G+1)^d) ∧
      ∀ xs : List (Fin 2), xs.length = length A b G →
        H * total s.region.plan.cost (raw G xs) ≤ (G.m+1)*(C*(Pack.labelBits G+1)^d) := by
  obtain ⟨K,e,hp⟩ := VM.binaryArithmetic.priced
  obtain ⟨F,hF⟩ := Write.region_cost s.p s.a
  have linearLength : Size.Linear (length A b) :=
    ⟨_,Size.monomial_small A b,fun _ => le_rfl⟩
  obtain ⟨C,d,hC⟩ := (((s.linear F K e).scale H).add linearLength).bound
  refine ⟨C,d,fun G => ?_⟩
  have hg := hC G
  rw [Nat.mul_comm C,Nat.mul_assoc] at hg
  refine ⟨(Nat.le_add_left _ _).trans hg,fun xs hx => ?_⟩
  have ht := hx.le.trans (h G).2.2.2.1
  exact (Nat.mul_le_mul_left H (s.total_sized G hF hp xs ht ((h G).2.2.2.2 xs hx))).trans
    ((Nat.le_add_right _ _).trans hg)

end BlockFlow.MaxFlow.Public.Setup
