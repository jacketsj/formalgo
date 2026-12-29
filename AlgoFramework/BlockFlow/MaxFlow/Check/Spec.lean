import BlockFlow.MaxFlow.Check.Scan
import BlockFlow.MaxFlow.MaxFlowLaw

/-!
# Representation and certificate theorem

The graph is public. The checker accepts arbitrary natural-valued
candidate lists, including malformed lengths. The definition of
acceptance is independent of the construction of the candidate.
-/

namespace BlockFlow.MaxFlow.Check

open Finset

variable (P : Input)

/-- The public graph in edge order, with no side information. -/
def graph : Graph :=
  (P.n, P.s.val, P.t.val,
    List.ofFn fun e => ((P.G.tail e).val, (P.G.head e).val, P.cap e))

/-- Candidates must have one flow per edge and one mark per vertex. -/
def Sized (y : Candidate) : Prop := y.2.1.length = P.m ∧ y.2.2.length = P.n

/-- Decode the source side from nonzero flags. -/
def sourceSide (y : Candidate) : Finset (Fin P.n) :=
  univ.filter fun v => y.2.2.getD v.val 0 ≠ 0

/-- Any candidate, even one of the wrong size, has a total decoding. -/
def decode (y : Candidate) : P.MaxFlowResult :=
  ⟨y.1, fun e => y.2.1.getD e.val 0, sourceSide P y⟩

/-- Canonical candidate built from a typed result. -/
def encode (o : P.MaxFlowResult) : Candidate :=
  (o.value, List.ofFn o.flow, List.ofFn fun v => if v ∈ o.cut then 1 else 0)

-- Sketch: Read the position by its bounded index.
theorem read_ofFn {n : ℕ} {A : Type} (f : Fin n → A) (i : Fin n) (b : A) :
    (List.ofFn f).getD i.val b = f i := by
  simp [List.getD_eq_getElem?_getD, i.isLt]

-- Sketch: Only the source-side indicator matters, regardless of mark magnitude.
theorem mem_side (y : Candidate) (v : Fin P.n) :
    v ∈ (decode P y).cut ↔ y.2.2.getD v.val 0 ≠ 0 := by
  simp [decode, sourceSide]

-- Sketch: The two output lengths are determined by their index types.
theorem sized_encode (o : P.MaxFlowResult) : Sized P (encode P o) := by
  simp [Sized, encode]

-- Sketch: Read the flow table pointwise and use extensionality of cuts.
theorem decode_encode (o : P.MaxFlowResult) : decode P (encode P o) = o := by
  have he : sourceSide P (encode P o) = o.cut := by
    ext v
    simp [sourceSide, encode]
  rw [decode, he]
  simp only [encode, read_ofFn]

/-- The four directly checkable certificate conditions. -/
def Certified (o : P.MaxFlowResult) : Prop :=
  P.IsFlow o.flow ∧ P.IsCut o.cut ∧ P.value o.flow = o.value ∧ P.cutCapacity o.cut = o.value

-- Sketch: Every competing flow is bounded by the given cut. Every
-- competing cut dominates the given flow. Equality certifies both.
theorem certified_iff (o : P.MaxFlowResult) :
    Certified P o ↔ P.MaxFlowSolved o := by
  constructor
  · rintro ⟨hf, hs, hv, hc⟩
    refine ⟨⟨hf, fun g hg => ?_⟩, hv, ⟨hs, fun t ht => ?_⟩, hc⟩
    · rw [hv, ← hc]
      exact P.value_le_cutCapacity hg hs
    · have h := P.value_le_cutCapacity hf ht
      rw [hv, ← hc] at h
      exact_mod_cast h
  · rintro ⟨hf, hv, hs, hc⟩
    exact ⟨hf.1, hs.1, hv, hc⟩

/-- Machine postcondition. It states exact behavior on all requests
and the independent max-flow specification on every public graph. -/
def Valid (x : Request) (r : Nat) : Prop :=
  r = check x ∧ ∀ P : Input, x.1 = graph P →
    (r = 1 ↔ Sized P x.2 ∧ P.MaxFlowSolved (decode P x.2))

end BlockFlow.MaxFlow.Check
