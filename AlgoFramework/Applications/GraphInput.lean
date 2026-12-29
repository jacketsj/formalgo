import Applications.BreadthProof
import Engine.ImagePack
import Engine.Layout
import Applications.DepthProof

/-! Concrete inputs for both scans. The output addresses are in vertex order.
The sparse image is the input to the machine. -/
namespace Applications.GraphInput
open Engine.Access Engine.Access.Linked
open scoped BigOperators

variable {n : ℕ} (adj : Fin n → List (Fin n)) (r : Fin n)

def tag (rootLabel : ℕ) (v : Fin n) := if v = r then rootLabel else 0

def image (rootLabel : ℕ) : Offline.Image :=
  Offline.pack (capacity adj) (contents adj (tag r rootLabel) (addr r)) (addr r)
    ((List.finRange n).map (fun v => addr v - 1)) (by
      intro i hi
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hi
      unfold addr
      omega)

theorem layout (x : ℕ) :
    Represents (image adj r x).initial adj (tag r x) (addr r) :=
  fun _ hi hl => Offline.pack_cell hi hl

def dfsTask (d : Offline.Image) (ys : List ℕ) : Prop :=
  ∀ (n : ℕ) (adj : Fin n → List (Fin n)) (r : Fin n),
    d = image adj r (addr r) → (∀ u v, v ∈ adj u → u ∈ adj v) →
    ∃ s : DFSTrial.State (Fin n),
      ys = (List.finRange n).map (DepthProof.parentAddr s) ∧
      (r ∉ s.unseen ∧ s.path r = [r]) ∧
      (∀ x, x ∉ s.unseen → ∀ y ∈ adj x, y ∉ s.unseen) ∧
      (∀ x y, x ∉ s.unseen → y ∉ s.unseen → y ∈ adj x →
        s.path x <:+ s.path y ∨ s.path y <:+ s.path x) ∧
      (∀ x, x ∉ s.unseen → x ≠ r →
        ∃ p, p ∉ s.unseen ∧ x ∈ adj p ∧ s.path x = x :: s.path p)

theorem depth_correct : MachineKit.Refines (Offline.spec Scan.depth) (Offline.task dfsTask) := by
  apply DepthProof.correct.trans
  intro q ys valid d hd n adj r eq symm
  subst d
  refine ⟨(DFSTrial.run adj r).result, ?_, (DFSTrial.tremaux adj r symm).1⟩
  apply valid _ hd n adj r (List.finRange n) symm _ _ _ rfl
  · change 3*n+2 ≤ capacity adj
    unfold capacity
    omega
  · change CursorDFS.rank (CursorDFS.initial adj r) ≤ capacity adj
    have hc := Finset.card_le_univ ((DFSTrial.Initial r).unseen)
    simp only [Fintype.card_fin] at hc
    simp only [CursorDFS.rank, CursorDFS.initial, DFSTrial.rank, CursorDFS.remaining,
      capacity, slots_length]
    change 2 * (DFSTrial.Initial r).unseen.card + 1 + _ ≤ _
    omega
  · have rep := layout adj r (addr r)
    refine ⟨rfl, rep.table, ?_⟩
    intro v
    rw [(rep.record v).2.1]
    by_cases h : v = r <;>
      simp [tag, DepthProof.parentAddr, CursorDFS.initial, DFSTrial.Initial, h]

theorem initialized : BreadthProof.initialized (image adj r 1) adj r := by
  have h := layout adj r 1
  refine ⟨?_, ?_, rfl, h.table, h.first, fun v => (h.record v).2.1, fun v => (h.record v).2.2, rfl⟩
  · change 3*n+2 ≤ capacity adj
    unfold capacity
    omega
  · change FifoScan.budget adj ≤ capacity adj
    rw [FifoScan.budget, capacity, slots_length]
    omega

def bfsTask (d : Offline.Image) (ys : List ℕ) : Prop :=
  ∀ (n : ℕ) (adj : Fin n → List (Fin n)) (r : Fin n), d = image adj r 1 →
    ∃ distance : Fin n → Option ℕ,
      ys = (List.finRange n).map (fun v => ((distance v).map (·+1)).getD 0) ∧
      ∀ v, BreadthProof.shortest adj r v (distance v)

theorem breadth_correct : MachineKit.Refines (Offline.spec Scan.breadth) (Offline.task bfsTask) := by
  apply BreadthProof.correct.trans
  intro q ys valid d hd n adj r eq
  subst d
  exact valid _ hd n adj r (initialized adj r)

/-- Run the same input protocol as the compiler, including initialization and readout. -/
def execute (f : Request) (d : Offline.Image) :=
  d.decode (run (Offline.program f).request d.encode)

end Applications.GraphInput
