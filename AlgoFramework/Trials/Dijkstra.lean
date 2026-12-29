import CompilerLab.Work
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Find

namespace DijkstraTrial

open CompilerLab

noncomputable section

variable {n : ℕ}

abbrev Graph (n : ℕ) := Fin n → Fin n → Option ℕ

inductive Walk (g : Graph n) (source : Fin n) : ℕ → Fin n → Prop
  | start : Walk g source 0 source
  | extend {d w u v} : Walk g source d u → g u v = some w → Walk g source (d+w) v

structure State (n : ℕ) where
  unseen : Finset (Fin n)
  dist : Fin n → ℕ

def Optimal (g : Graph n) (source : Fin n) (d : ℕ) (v : Fin n) : Prop :=
  Walk g source d v ∧ ∀ k, Walk g source k v → d ≤ k

def Valid (g : Graph n) (source : Fin n) (s : State n) : Prop :=
  source ∉ s.unseen ∧ ∀ v, v ∉ s.unseen → Optimal g source (s.dist v) v

def Cross (g : Graph n) (s : State n) (d : ℕ) (v : Fin n) : Prop :=
  v ∈ s.unseen ∧ ∃ u w, u ∉ s.unseen ∧ g u v = some w ∧ d = s.dist u + w

def Candidate (g : Graph n) (s : State n) (d : ℕ) : Prop :=
  ∃ v, Cross g s d v

/-- Every walk to an unseen vertex crosses the current frontier. -/
theorem cross_le {g : Graph n} {source : Fin n} {s : State n}
    (valid : Valid g source s) {k v} (p : Walk g source k v) :
    v ∈ s.unseen → ∃ d, Candidate g s d ∧ d ≤ k := by
  induction p with
  | start =>
    intro hv
    exact (valid.1 hv).elim
  | @extend k w u v p e ih =>
    intro hv
    by_cases hu : u ∈ s.unseen
    · obtain ⟨d, hd, hle⟩ := ih hu
      exact ⟨d, hd, by omega⟩
    · have hle := (valid.2 u hu).2 k p
      exact ⟨s.dist u + w, ⟨v, hv, u, w, hu, e, rfl⟩, by omega⟩

def active (g : Graph n) (s : State n) : Bool := by
  classical
  exact decide (∃ d, Candidate g s d)

def settle (s : State n) (v : Fin n) (d : ℕ) : State n :=
  ⟨s.unseen.erase v, fun u => if u = v then d else s.dist u⟩

/-- One unit for a combined minimum frontier selection and settling operation.
The minimum is specified mathematically, with arbitrary tie breaking. -/
def step (g : Graph n) (s : State n) : Job (State n) := by
  classical
  exact if h : ∃ d, Candidate g s d then
    ⟨settle s (Classical.choose (Nat.find_spec h)) (Nat.find h), 1⟩
  else ⟨s, 0⟩

theorem settle_valid {g : Graph n} {source : Fin n} {s : State n}
    (valid : Valid g source s) {d v} (cross : Cross g s d v)
    (minim : ∀ k, Candidate g s k → d ≤ k) :
    Valid g source (settle s v d) := by
  have hv := cross.1
  have opt : Optimal g source d v := by
    constructor
    · obtain ⟨u, w, hu, edge, he⟩ := cross.2
      rw [he]
      exact Walk.extend (valid.2 u hu).1 edge
    · intro k walk
      obtain ⟨b, hb, hle⟩ := cross_le valid walk hv
      exact (minim b hb).trans hle
  refine ⟨fun h => valid.1 (Finset.mem_of_mem_erase h), ?_⟩
  intro u hu
  by_cases e : u = v
  · subst u
    simpa [settle] using opt
  · have old : u ∉ s.unseen := fun h => hu (Finset.mem_erase.mpr ⟨e, h⟩)
    simpa [settle, e] using valid.2 u old

def rank (s : State n) := s.unseen.card

theorem step_spec {g : Graph n} {source : Fin n} {s : State n}
    (valid : Valid g source s) (ha : active g s = true) :
    Valid g source (step g s).result ∧ rank (step g s).result < rank s ∧
      1 + (step g s).work + 2 * rank (step g s).result ≤ 2 * rank s := by
  classical
  have h : ∃ d, Candidate g s d := of_decide_eq_true ha
  rw [step, dif_pos h]
  let d := Nat.find h
  let v := Classical.choose (Nat.find_spec h)
  have cross : Cross g s d v := Classical.choose_spec (Nat.find_spec h)
  change Valid g source (settle s v d) ∧ rank (settle s v d) < rank s ∧
    1 + 1 + 2 * rank (settle s v d) ≤ 2 * rank s
  refine ⟨settle_valid valid cross (fun k hk => Nat.find_min' h hk), ?_⟩
  have pos := Finset.card_pos.mpr ⟨v, cross.1⟩
  have decrease := Finset.card_erase_of_mem cross.1
  change (s.unseen.erase v).card < s.unseen.card ∧
    1 + 1 + 2 * (s.unseen.erase v).card ≤ 2 * s.unseen.card
  omega

def initial (source : Fin n) : State n :=
  ⟨Finset.univ.erase source, fun _ => 0⟩

theorem initial_valid (g : Graph n) (source : Fin n) : Valid g source (initial source) := by
  refine ⟨fun h => (Finset.ne_of_mem_erase h) rfl, ?_⟩
  intro v hv
  have eq : v = source := by
    by_contra h
    exact hv (Finset.mem_erase.mpr ⟨h, Finset.mem_univ _⟩)
  subst v
  exact ⟨Walk.start, fun k _ => Nat.zero_le k⟩

def answer (s : State n) (v : Fin n) : Option ℕ :=
  if v ∈ s.unseen then none else some (s.dist v)

def Distance (g : Graph n) (source v : Fin n) : Option ℕ → Prop
  | none => ∀ k, ¬ Walk g source k v
  | some d => Optimal g source d v

/-- Charge one per frontier test and one per minimum selection plus settlement.
Initialization and the returned distance lookup carry no charge. -/
def run (g : Graph n) (source : Fin n) : Job (Fin n → Option ℕ) :=
  (Job.loop (active g) (step g) (rank (initial source)) (initial source)).thenDo
    fun s => ⟨answer s, 0⟩

theorem run_spec (g : Graph n) (source : Fin n) :
    (run g source).Meets (fun a => ∀ v, Distance g source v (a v))
      (2 * rank (initial source) + 1) := by
  classical
  have hs := Job.loop_spec (active g) (step g) (Valid g source) rank
    (fun s => 2 * rank s) (fun _ hv ha => step_spec hv ha)
    (rank (initial source)) (initial source) (initial_valid g source) (Nat.le_refl _)
  let j := Job.loop (active g) (step g) (rank (initial source)) (initial source)
  change j.Meets _ _ at hs
  change (∀ v, Distance g source v (answer j.result v)) ∧
    j.work + 0 ≤ 2 * rank (initial source) + 1
  refine ⟨?_, by simpa using hs.2⟩
  let s := j.result
  have out : Valid g source s ∧ active g s = false := hs.1
  change ∀ v, Distance g source v (answer s v)
  intro v
  by_cases hv : v ∈ s.unseen
  · simp only [answer, if_pos hv, Distance]
    intro k walk
    obtain ⟨d, hd, _⟩ := cross_le out.1 walk hv
    have hfalse : ¬ ∃ d, Candidate g s d := of_decide_eq_false out.2
    exact hfalse ⟨d, hd⟩
  · simp only [answer, if_neg hv, Distance]
    exact out.1.2 v hv

end
end DijkstraTrial
