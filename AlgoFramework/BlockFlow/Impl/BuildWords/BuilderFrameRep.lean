import BlockFlow.Impl.BuildWords.BuilderFrame
import BlockFlow.Impl.BuildWords.BalanceBatchRep
import BlockFlow.Impl.BuildWords.LoadBatchRep
import BlockFlow.Impl.BuildWords.CutCrossingRep

/-! The source frame contains precisely the rational builder's
original scalar fields and structural arrays. This packing relation
is used only to state the value theorem for the actual word program. -/

namespace BlockFlow.Impl.BuildWords.BuilderFrame
open Engine Engine.RationalWords BlockFlow.Spec
variable {n₀ m₀ J L K : Nat} (x : IpmIn ℚ n₀ m₀ J L K)

def vertexRecord (v : Fin n₀) : Vertex :=
  (encode (x.sDemand v),encode (x.yBal v))
def edgeRecord (e : Fin m₀) : Edge :=
  ((x.tail e).val,(x.head e).val,(x.group e).val,encode (x.flow e),encode (x.slack e),
    encode (x.cap e),encode (x.coeff e),encode (x.cFlow e),encode (x.cSlack e),encode (x.yCap e))
def groupRecord (j : Fin J) : Group :=
  ((x.blockOf j).val,x.groupSize j,encode (x.load j),encode (x.yLoad j),encode (x.w j),encode (x.cLoad j))

def pack (C₀ : Nat) : Input :=
  ((n₀,m₀,J,L,K),(C₀,encode x.alpha,encode x.h,encode x.tau),
    (BalanceBatch.segments x,LoadBatch.segments x,Segments.encode (CutCrossingRep.memberRows x),
      List.ofFn (fun b => (l3a_coordOfBlock x b).val)),
    List.ofFn (vertexRecord x),List.ofFn (edgeRecord x),List.ofFn (groupRecord x))

@[simp] theorem vertex_pack (C₀ : Nat) (v : Fin n₀) :
    vertex (pack x C₀) v.val=vertexRecord x v := by simp [vertex,pack,Coordinates.read,v.isLt]
@[simp] theorem edge_pack (C₀ : Nat) (e : Fin m₀) :
    edge (pack x C₀) e.val=edgeRecord x e := by simp [edge,pack,Coordinates.read,e.isLt]
@[simp] theorem group_pack (C₀ : Nat) (j : Fin J) :
    group (pack x C₀) j.val=groupRecord x j := by simp [group,pack,Coordinates.read,j.isLt]

theorem range_map_ofFn {A : Type} {k : Nat} {f : Nat→A} {g : Fin k→A}
    (h : ∀ i : Fin k, f i.val=g i) : (List.range k).map f=List.ofFn g := by
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simpa using h ⟨i,by simpa using hi⟩

end BlockFlow.Impl.BuildWords.BuilderFrame
