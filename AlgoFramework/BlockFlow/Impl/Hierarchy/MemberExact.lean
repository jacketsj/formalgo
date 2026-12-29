import BlockFlow.Impl.Hierarchy.SuffixExact
import BlockFlow.Impl.Hierarchy.Input
import Engine.Library.FamilyTransposeFinite

/-! # The inverse membership table of the committed prefix

The physical transpose works on the actual finite family.
Its ordered inverse rows agree with the indexed source rows
even after the source casts row names to semantic cut indices.
-/

namespace BlockFlow.Impl.Hierarchy.MemberWords
open Engine Engine.Library BlockFlow.Gen.IncidentPack

variable {N M J : ℕ}

def encode (r : Fin N → List (Fin J)) :=
  Segments.encode (List.ofFn fun v => (r v).map Fin.val)

-- Sketch: Erase the finite bound after casting. Row indices
-- are unchanged, including indices of repeated cuts.
theorem index_eq {cuts : List (Finset (Fin N))} (rs : Vector (List (Fin N)) J)
    (h : J = cuts.length) :
    encode (Buckets.row (indexCast rs h)) = encode (Buckets.row (PackedFamily.index rs)) := by
  subst J
  rfl

theorem finite_eq (rs : List (List (Fin N))) :
    (FamilyTranspose.output (FamilyTranspose.finiteSource rs)).2 =
      encode (Buckets.row (PackedFamily.index (⟨rs.toArray,by simp⟩ :
        Vector (List (Fin N)) rs.length))) := by
  rw [FamilyTranspose.output_finite,encode]
  congr 2
  funext v
  rw [PackedFamily.index,Buckets.row_transpose]
  congr 2

def transposeInput (z : SuffixWords.Keep) : FamilyTranspose.Input :=
  (z.1.2.1,z.2.1.length,z.2)

variable (s : PrefixData N) (c : ℕ)

theorem request_eq :
    transposeInput (SuffixWords.input s c,SuffixWords.familyTable s) =
      FamilyTranspose.finiteSource (refinementDataPlan s).value.rows := by
  simp only [transposeInput,SuffixWords.input,SuffixWords.familyTable,Segments.encode_count,
    FamilyTranspose.finiteSource,FamilyTranspose.source,FamilyTranspose.finiteRows]

variable {V : Type} {G : Digraph N M}

-- Sketch: Specialize the finite table identity at the exact
-- physical row count, then transport through the erased cast.
theorem members_eq (inc : Incidence G) (a : Fin M → V) :
    (FamilyTranspose.output
      (transposeInput (SuffixWords.input s c,SuffixWords.familyTable s))).2 =
    encode ((refinementDataPlan s).value.input inc a).members := by
  rw [request_eq,finite_eq]
  exact (index_eq _ (refinementDataPlan s).value.family_count).symm

end BlockFlow.Impl.Hierarchy.MemberWords
