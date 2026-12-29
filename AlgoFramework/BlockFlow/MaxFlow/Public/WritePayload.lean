import BlockFlow.MaxFlow.Public.WriteLayout
import MachineKit.Wide.Initial
import Formalgo.Core.Code

/-! Mathematical observation of the source input code. The ordinary
word read and the distinguished exponential setting are proved
against the original pair/list serialization, including its edge
record order and list-length headers. -/
namespace BlockFlow.MaxFlow.Public.Write
open Engine Formalgo

def payload (x : Data) : List Nat :=
  Code.encode (Value := Nat) (graph x.2,(x.1,240,2^(W x.2)),bits x.2)

def edgeWords (es : List Check.Edge) := es.flatMap (fun e=>[e.1,e.2.1,e.2.2])

def graphWords (x : Input) := [(graph x).1,(graph x).2.1,(graph x).2.2.1,(edges x).length]++edgeWords (edges x)
def tailWords (x : Data) := [x.1,240,2^(W x.2),(bits x.2).length]++bits x.2

private theorem nat_flatMap (xs : List Nat) : xs.flatMap (fun z=>[z])=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

-- Sketch: Products serialize in order, and each list begins
-- with its length. Flattening singleton bit words is the identity.
theorem payload_eq (x : Data) : payload x=graphWords x.2++tailWords x := by
  unfold payload graphWords tailWords edgeWords
  change ([_,_,_,_]++((edges x.2).flatMap fun e=>[e.1,e.2.1,e.2.2]))++
    ([x.1,240,2^(W x.2),(bits x.2).length]++(bits x.2).flatMap (fun z=>[z]))=_
  rw [nat_flatMap]; rfl

@[simp] theorem edgeWords_length (es : List Check.Edge) : (edgeWords es).length=3*es.length := by
  simp [edgeWords,List.length_flatMap,List.map_const',Nat.mul_comm]
@[simp] theorem graphWords_length (x : Input) : (graphWords x).length=settings x := by simp [graphWords,settings]; omega
@[simp] theorem tailWords_length (x : Data) : (tailWords x).length=4+(bits x.2).length := by simp [tailWords]; omega

-- Sketch: The encoded payload has all graph and tape list headers.
theorem payload_length (x : Data) : (payload x).length=payloadLength x.2 := by
  rw [payload_eq,List.length_append,graphWords_length,tailWords_length]
  unfold payloadLength
  omega

-- Sketch: Each edge contributes exactly three words. Removing
-- the first triple reduces the record number by one.
private theorem edge_packet (es : List Check.Edge) (k r : Nat) (hk : k<es.length) (hr : r<3) :
    Coordinates.read (edgeWords es) (3*k+r)=edgeField (Coordinates.read es k) r := by
  induction es generalizing k with
  | nil => simp at hk
  | cons e es ih =>
    cases k with
    | zero =>
      unfold edgeWords
      simp only [List.flatMap_cons,Nat.mul_zero,Nat.zero_add,Coordinates.read,List.getElem?_cons_zero,Option.getD_some]
      rw [List.getElem?_append_left (by simpa using hr)]
      have he : r=0 ∨ r=1 ∨ r=2 := by omega
      rcases he with rfl|rfl|rfl <;> rfl
    | succ k =>
      have hk' : k<es.length := by simpa using hk
      change Coordinates.read ([e.1,e.2.1,e.2.2]++edgeWords es) (3*(k+1)+r)=edgeField (Coordinates.read es k) r
      unfold Coordinates.read
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_cons,List.length_nil]
      rw [show 3*(k+1)+r-3=3*k+r by omega]
      exact ih k hk'

theorem edge_read (es : List Check.Edge) (i : Nat) (hi : i<3*es.length) :
    Coordinates.read (edgeWords es) i=edgeCell es i := by
  have hk : i/3<es.length := (Nat.div_lt_iff_lt_mul (by decide : 0<3)).2 (by omega)
  have hr : i%3<3 := Nat.mod_lt _ (by decide)
  have he := edge_packet es (i/3) (i%3) hk hr
  rwa [show 3*(i/3)+i%3=i by omega] at he

-- Sketch: The graph prefix and setting/tape suffix are indexed
-- directly. The only value omitted physically is the power slot.
theorem payload_read (x : Data) (i : Nat) :
    Coordinates.read (payload x) i=
      if i=capIndex x.2 then 2^(W x.2) else scalarPayload x i := by
  let k := settings x.2
  have heq : settings x.2=k := rfl
  have hk : 4≤k := by unfold k settings; omega
  rw [payload_eq]
  by_cases hi : i<k
  · have hcap : i≠capIndex x.2 := by unfold capIndex; change i≠k+2; omega
    rw [if_neg hcap]
    unfold Coordinates.read
    rw [List.getElem?_append_left (by rw [graphWords_length]; exact hi)]
    change Coordinates.read (graphWords x.2) i=_
    unfold graphWords
    by_cases h4 : i<4
    · unfold Coordinates.read
      rw [List.getElem?_append_left (by simpa using h4)]
      have he : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
      rcases he with rfl|rfl|rfl|rfl <;> rfl
    · unfold Coordinates.read
      rw [List.getElem?_append_right (by simp; omega)]
      change Coordinates.read (edgeWords (edges x.2)) (i-4)=_
      have hb : i-4<3*(edges x.2).length := by unfold k settings at hi; omega
      rw [edge_read _ _ hb]
      unfold scalarPayload
      rw [heq]
      simp only [if_neg (by omega : i≠0),if_neg (by omega : i≠1),if_neg (by omega : i≠2),if_neg (by omega : i≠3),if_pos hi]
  · unfold Coordinates.read
    rw [List.getElem?_append_right (by rw [graphWords_length]; exact by omega),graphWords_length]
    change Coordinates.read (tailWords x) (i-k)=_
    by_cases h4 : i<k+4
    · have he : i=k ∨ i=k+1 ∨ i=k+2 ∨ i=k+3 := by omega
      have h0 : i≠0 := by omega
      have h1 : i≠1 := by omega
      have h2 : i≠2 := by omega
      have h3 : i≠3 := by omega
      unfold scalarPayload capIndex
      rw [heq]
      change _ = if i=k+2 then _ else if i=0 then _ else if i=1 then _ else if i=2 then _ else if i=3 then _ else if i<k then _ else _
      simp only [if_neg hi,if_neg h0,if_neg h1,if_neg h2,if_neg h3]
      rcases he with h|h|h|h
      all_goals rw [h]
      all_goals simp [tailWords,Coordinates.read]
    · unfold tailWords Coordinates.read
      rw [List.getElem?_append_right (by simp; omega)]
      change Coordinates.read (bits x.2) (i-k-4)=_
      have he : i-k-4=i-(k+4) := by omega
      rw [he]
      unfold scalarPayload capIndex
      rw [heq]
      change _ = if i=k+2 then _ else if i=0 then _ else if i=1 then _ else if i=2 then _ else if i=3 then _ else if i<k then _ else _
      simp only [if_neg hi,if_neg (by omega : i≠0),if_neg (by omega : i≠1),
        if_neg (by omega : i≠2),if_neg (by omega : i≠3),if_neg (by omega : i≠k),
        if_neg (by omega : i≠k+1),if_neg (by omega : i≠k+2),if_neg (by omega : i≠k+3)]

end BlockFlow.MaxFlow.Public.Write
