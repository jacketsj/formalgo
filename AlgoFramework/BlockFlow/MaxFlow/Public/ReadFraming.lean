import BlockFlow.MaxFlow.Public.ReadParse
import Formalgo.Core.Code

/-! # The finite parser agrees with the ordinary natural output code

This proof isolates the framing from the physical bit scan. An
arbitrary suffix is allowed after the complete encoded result.
Capping payload values preserves the list framing as long as the
three length headers fit the supplied cap.
-/
namespace BlockFlow.MaxFlow.Public.Read

open Engine Formalgo

def packet (y : Return.Output) : List Nat :=
  [y.1,y.2.1,y.2.2.1.length] ++ y.2.2.1 ++
    [y.2.2.2.1.length] ++ y.2.2.2.1 ++
    [y.2.2.2.2.length] ++ y.2.2.2.2

private theorem code_list (xs : List Nat) : Code.encode (Value := Nat) xs=xs.length::xs := by
  change xs.length::(xs.flatMap (fun a=>[a]))=_
  simp

theorem code_packet (y : Return.Output) : Code.encode (Value := Nat) y=packet y := by
  rcases y with ⟨tag,value,flow,marks,labels⟩
  change [tag]++([value]++(Code.encode (Value := Nat) flow++(Code.encode (Value := Nat) marks++
    Code.encode (Value := Nat) labels)))=_
  rw [code_list,code_list,code_list]
  simp [packet,List.append_assoc]

theorem packet_length (y : Return.Output) :
    (Code.encode (Value := Nat) y).length=5+y.2.2.1.length+y.2.2.2.1.length+y.2.2.2.2.length := by
  rw [code_packet]
  simp only [packet,List.length_append,List.length_cons,List.length_nil]
  omega

private theorem read_header (pre rest : List Nat) (head : Nat) :
    Coordinates.read (pre++head::rest) pre.length=head := by
  unfold Coordinates.read
  rw [List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

-- Sketch: Reading a whole known segment by consecutive indices
-- reconstructs its values, regardless of the surrounding lists.
private theorem gather_segment (pre payload rest : List Nat) :
    Coordinates.tabulate payload.length
      (fun j=>Coordinates.read (pre++(payload++rest)) (pre.length+j))=payload := by
  apply Coordinates.ext (n := payload.length) (by simp) rfl
  funext j
  change Coordinates.read (Coordinates.tabulate payload.length
    (fun i=>Coordinates.read (pre++(payload++rest)) (pre.length+i))) j.val=Coordinates.read payload j.val
  rw [Coordinates.read_tabulate _ j.isLt]
  unfold Coordinates.read
  rw [List.getElem?_append_right (by omega : pre.length ≤ pre.length+j.val),
    Nat.add_sub_cancel_left,List.getElem?_append_left j.isLt]

-- Sketch: The complete code prefix fits the finite stream, so all
-- three clamped lengths agree with their stored headers. The three
-- gathers then return the exact lists.
theorem parse_packet (y : Return.Output) (rest : List Nat) : parse (packet y++rest)=y := by
  rcases y with ⟨tag,value,flow,marks,labels⟩
  let fpre := [tag,value,flow.length]
  let mhead := fpre++flow
  let mpre := mhead++[marks.length]
  let lhead := mpre++marks
  let lpre := lhead++[labels.length]
  let xs := packet (tag,value,flow,marks,labels)++rest
  have hxs : xs.length=5+flow.length+marks.length+labels.length+rest.length := by
    unfold xs packet
    simp
    omega
  have hF : xs=fpre++(flow++(marks.length::(marks++(labels.length::(labels++rest))))) := by
    simp [xs,packet,fpre,List.append_assoc]
  have hMh : xs=mhead++marks.length::(marks++(labels.length::(labels++rest))) := by
    rw [hF]
    simp [mhead,List.append_assoc]
  have hM : xs=mpre++(marks++(labels.length::(labels++rest))) := by
    rw [hMh]
    simp [mpre,List.append_assoc]
  have hLh : xs=lhead++labels.length::(labels++rest) := by
    rw [hM]
    simp [lhead,List.append_assoc]
  have hL : xs=lpre++(labels++rest) := by
    rw [hLh]
    simp [lpre,List.append_assoc]
  have hfpre : fpre.length=3 := rfl
  have hmhead : mhead.length=3+flow.length := by simp [mhead,fpre]; omega
  have hmpre : mpre.length=3+flow.length+1 := by simp [mpre,hmhead]
  have hlhead : lhead.length=3+flow.length+1+marks.length := by simp [lhead,hmpre]
  have hlpre : lpre.length=3+flow.length+1+marks.length+1 := by simp [lpre,hlhead]
  have htag : Coordinates.read xs 0=tag := by rw [hF]; rfl
  have hv : Coordinates.read xs 1=value := by rw [hF]; rfl
  have hfhead : Coordinates.read xs 2=flow.length := by rw [hF]; rfl
  have hf : flowLength xs=flow.length := by
    unfold flowLength lengthAt
    rw [hfhead,hxs]
    exact min_eq_left (by omega)
  have mh : markHeader xs=mhead.length := by unfold markHeader; rw [hf,hmhead]
  have hm : markLength xs=marks.length := by
    unfold markLength lengthAt
    rw [mh,hMh,read_header,hmhead]
    have hh : (mhead++marks.length::(marks++(labels.length::(labels++rest)))).length=
        5+flow.length+marks.length+labels.length+rest.length := hMh ▸ hxs
    rw [hh]
    exact min_eq_left (by omega)
  have lh : labelHeader xs=lhead.length := by unfold labelHeader; rw [mh,hm,hmhead,hlhead]
  have hl : labelLength xs=labels.length := by
    unfold labelLength lengthAt
    rw [lh,hLh,read_header,hlhead]
    have hh : (lhead++labels.length::(labels++rest)).length=5+flow.length+marks.length+labels.length+rest.length :=
      hLh ▸ hxs
    rw [hh]
    exact min_eq_left (by omega)
  have hgF : Coordinates.tabulate (flowLength xs) (flowCell xs)=flow := by
    rw [hf]
    unfold flowCell
    rw [hF,← hfpre]
    exact gather_segment fpre flow _
  have hgM : Coordinates.tabulate (markLength xs) (markCell xs)=marks := by
    rw [hm]
    unfold markCell
    rw [mh,hmhead,← hmpre,hM]
    exact gather_segment mpre marks _
  have hgL : Coordinates.tabulate (labelLength xs) (labelCell xs)=labels := by
    rw [hl]
    unfold labelCell
    rw [lh,hlhead,← hlpre,hL]
    exact gather_segment lpre labels rest
  change parse xs=_
  unfold parse
  rw [htag,hv,hgF,hgM,hgL]

theorem parse_code (y : Return.Output) (rest : List Nat) :
    parse (Code.encode (Value := Nat) y++rest)=y := by
  rw [code_packet]
  exact parse_packet y rest

-- The header words are unchanged by capping when lengths fit.
theorem code_clipped (y : Return.Output) (c : Nat)
    (hf : y.2.2.1.length ≤ c) (hm : y.2.2.2.1.length ≤ c) (hl : y.2.2.2.2.length ≤ c) :
    Code.encode (Value := Nat) (clipped c y)=(Code.encode (Value := Nat) y).map (min c) := by
  rw [code_packet,code_packet]
  simp [clipped,packet,min_eq_right hf,min_eq_right hm,min_eq_right hl,List.map_append]

end BlockFlow.MaxFlow.Public.Read
