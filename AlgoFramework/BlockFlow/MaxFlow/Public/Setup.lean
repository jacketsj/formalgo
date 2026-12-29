import BlockFlow.MaxFlow.Public.SizeUniform
import BlockFlow.MaxFlow.Public.Schedule
import BlockFlow.MaxFlow.Bridge.WordReliability

/-! # A fixed program setup for each accuracy exponent

The static parameters contain only the installed code and constants.
The machine measures the instance and computes every dynamic field.
-/
namespace BlockFlow.MaxFlow.Public
open Engine Formalgo Formalgo.Lib.IR WordFlow

structure Setup where
  p : Prog
  a : ℕ
  R : ℕ
  r : ℕ
  D : ℕ
  j : ℕ

namespace Setup
variable (s : Setup) (P : Input)
def W := s.R*(Pack.labelBits P+1)^s.r
def L := s.D*(Pack.labelBits P+1)^s.j
def T := (P.m+1)*s.L P
def generated (x : Raw) := Schedule.scheduled s.R s.r s.D s.j (Measure.measure x)

def Ready : Prop :=
  ∀ G : Input, WordFlow.reserve G s.a ≤ s.W G ∧ s.W G < s.L G ∧
    tapeLength G s.a ≤ s.T G ∧ ∀ xs : List (Fin 2), xs.length = tapeLength G s.a →
      Size.SizedRun s.p G s.a (s.W G) (s.L G) (s.T G) xs

theorem choose (a : ℕ) : ∃ s : Setup, s.a = a ∧ s.Ready := by
  obtain ⟨p,h⟩ := Size.sized_funded
  obtain ⟨R,r,D,j,hr⟩ := h a
  exact ⟨⟨p,a,R,r,D,j⟩,rfl,hr⟩

def job (xs : List (Fin 2)) : Job := (s.L P,s.T P,s.W P,raw P xs)
def packet (xs : List (Fin 2)) := WordFlow.input P s.a (2^s.W P) xs
def info (xs : List (Fin 2)) : Meta :=
  (s.L P,(Code.encode (Value := ℕ) (s.packet P xs)).length,limit P)

theorem generated_eq (xs : List (Fin 2)) :
    s.generated (raw P xs) = (s.job P xs, s.info P xs) := by
  rw [generated,Measure.result]
  have he : Schedule.payload (raw P xs) =
      (Code.encode (Value := ℕ) (s.packet P xs)).length := by
    unfold packet
    change _ = (MachineKit.Control.words (WordFlow.input P s.a (2^s.W P) xs)).length
    rw [input_length,Pack.graph_length,Pack.count_graph]
    simp only [Schedule.payload,raw,Pack.count_graph,List.length_map]
    omega
  unfold Schedule.scheduled
  simp only [he]
  rw [show Pack.count (raw P xs).1 = P.m from Pack.count_graph P]
  rfl

noncomputable def result (xs : List (Fin 2)) := WordFlow.output Installed.call (s.packet P xs)

-- Sketch: The verified numerical driver is exact on every tape
-- with the required length. The reserve dominates its minimum.
theorem failure (h : s.Ready) :
    (Independent.Law.uniform (Fin 2)).probability (tapeLength P s.a)
      (fun xs => Return.result P (s.result P xs) = none) ≤ 1 / ((P.m : ℚ)+1)^s.a :=
  WordFlow.numerical_failure P BlockFlow.Impl.CMGGame.LocalNodeWords.node_live
    BlockFlow.Impl.CMGGame.LocalNodeWords.concrete_replay Installed.coeff Installed.degree
    Installed.metric s.a (s.W P) (tapeLength P s.a) (h P).1 le_rfl

theorem shape (xs : List (Fin 2)) : Return.Shape P (s.result P xs) :=
  Return.shape P (flow (Installed.call (request (s.packet P xs))))

end Setup
end BlockFlow.MaxFlow.Public
