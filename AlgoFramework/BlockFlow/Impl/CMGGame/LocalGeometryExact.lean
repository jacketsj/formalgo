import BlockFlow.Impl.CMGGame.LocalSetupWords
import BlockFlow.Impl.PackedGraph.ParentGeometryWord
import BlockFlow.Impl.CMGPrep.NaturalWeightsExact
import BlockFlow.Approx.AuxDefs
import Engine.RationalGridLift

/-! Exact compact local setup. The stored capacity words are
lifted to their represented common numerator grid. The auxiliary endpoint list agrees in order with the original
represented fair request. -/
namespace BlockFlow.Impl.CMGGame.LocalSetupWords

open Engine Engine.Library Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Gen.IncidentPack BlockFlow.Approx BlockFlow.Impl.PackedGraph.ParentWords
open BlockFlow.Impl.CMGPrep NaturalDegree

variable {n₀ m₀ a k l L : Nat}

def sourceInput (c : Control) (d : BlockFlow.Gen.IncidentPack.Materialized ℚ n₀ m₀ a k l)
    (rs : Vector (List (Fin (k+3))) L) : Input :=
  (c,materializedWords d,Segments.encode (rs.toList.map (List.map Fin.val)))

def on (v : Fin k) (a : Nat) : Bool := decide (v.val < a)

private theorem naturalLift (D u : Nat) (hD : 0<D) :
    let q := numValue D u
    ((encode q).1.1-(encode q).1.2)*(D/(encode q).2)=u := by
  let q := numValue D u
  have hq : 0 ≤ q := by unfold q numValue; positivity
  have hn : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  have hz : (encode q).1.2=0 := by
    simp [encode,MachineKit.Signed.domain_encode,MachineKit.Signed.neg,Int.toNat_of_nonpos (neg_nonpos.mpr hn)]
  have hd : q.den ∣ D := by
    simpa [q,numValue,Denom] using Denom.frac (u:Int) D
  have he := GridLift.raw_lift hd
  simp only [GridLift.lift,Engine.FixedGrid.scale,Engine.FixedGrid.raw,hz,Nat.mul_zero,
    Nat.cast_mul,Nat.cast_zero,sub_zero] at he
  have hval : (q:ℝ)=(u:ℝ)/D := by simp [q,numValue]
  rw [hval] at he
  have hD' : (D:ℝ)≠0 := by exact_mod_cast hD.ne'
  have he' : (D/(encode q).2:Nat)*(encode q).1.1=u := by
    have h : ((D/(encode q).2:Nat):ℝ)*((encode q).1.1:ℝ)=(u:ℝ) := by
      rw [he]
      field_simp
    exact_mod_cast h
  change ((encode q).1.1-(encode q).1.2)*(D/(encode q).2)=u
  rw [hz,Nat.sub_zero,Nat.mul_comm]
  exact he'

variable (c : Control) (d : BlockFlow.Gen.IncidentPack.Materialized ℚ n₀ m₀ a k l)
    (rs : Vector (List (Fin (k+3))) L)
local notation "I" => sourceInput c d rs

theorem oldEnd_source (e : Fin l) :
    oldEnd I e.val=((d.graph.tail e).val,(d.graph.head e).val) := by
  simp [oldEnd,sourceInput,materializedWords,edges,Coordinates.read,e.isLt,
    BlockFlow.Gen.IncidentPack.Materialized.graph,Method.readVector]

theorem oldCap_source (u : Fin l → Nat) (hD : 0<D c)
    (hc : ∀ e, d.cap e=numValue (D c) (u e)) (e : Fin l) : oldCap I e.val=u e := by
  have h : ((Coordinates.read (edges I) e.val).2.2.2)=encode (d.cap e) := by
    simp [edges,sourceInput,materializedWords,Coordinates.read,e.isLt,
      BlockFlow.Gen.IncidentPack.Materialized.cap,Method.readVector]
  unfold oldCap
  rw [h,hc e]
  exact naturalLift _ _ hD

theorem graph_source (u : Fin l → Nat) (hD : 0<D c)
    (hc : ∀ e, d.cap e=numValue (D c) (u e)) :
    graph I=NaturalWeightsWords.source d.graph (D c) u d.labels (fun v => on v a) := by
  have he : origEnds I=List.ofFn (fun e : Fin l => ((d.graph.tail e).val,(d.graph.head e).val)) := by
    apply List.ext_getElem
    · simp [origEnds,m,sourceInput,materializedWords]
    · intro i hi hj
      have h : i < l := by simpa using hj
      simp only [origEnds,List.getElem_map,List.getElem_range,List.getElem_ofFn]
      exact oldEnd_source c d rs ⟨i,h⟩
  have hu : origCaps I=List.ofFn u := by
    apply List.ext_getElem
    · simp [origCaps,m,sourceInput,materializedWords]
    · intro i hi hj
      have h : i < l := by simpa using hj
      simp only [origCaps,List.getElem_map,List.getElem_range,List.getElem_ofFn]
      exact oldCap_source c d rs u hD hc ⟨i,h⟩
  have hp : parentBits I=List.ofFn (fun v : Fin k => if on v a then 1 else 0) := by
    apply List.ext_getElem
    · simp [parentBits,n,sourceInput,materializedWords]
    · intro i hi hj
      simp [parentBits,parentBit,sourceInput,n,active,materializedWords,on]
  have ht : tops I=List.ofFn d.labels := by
    apply List.ext_getElem
    · simp [tops,sourceInput,materializedWords]
    · intro i hi hj
      simp [tops,sourceInput,materializedWords,BlockFlow.Gen.IncidentPack.Materialized.labels,Method.readVector]
  unfold graph NaturalWeightsWords.source
  rw [he,hu,hp,ht]
  rfl

private theorem auxEnd_source (e : Fin (l+(k+(k+k)))) :
    auxEnd I e.val=((auxGraph d.graph).tail e |>.val,(auxGraph d.graph).head e |>.val) := by
  refine Fin.addCases (fun e => ?_) (fun rest => ?_) e
  · have he : e.val < l := e.isLt
    change (if e.val < l then oldEnd I e.val else _) = _
    rw [if_pos he,oldEnd_source]
    simp [auxGraph]
  · refine Fin.addCases (fun v => ?_) (fun rest => ?_) rest
    · have hv : v.val < k := v.isLt
      simp [auxEnd,sourceInput,n,m,materializedWords,auxGraph,
        show ¬l+v.val < l by omega,show l+v.val < l+k by omega]
    · refine Fin.addCases (fun v => ?_) (fun v => ?_) rest
      · have hv : v.val < k := v.isLt
        have h1 : ¬l+(k+v.val) < l := by omega
        have h2 : ¬l+(k+v.val) < l+k := by omega
        have h3 : l+(k+v.val) < l+2*k := by omega
        simp [auxEnd,sourceInput,n,m,materializedWords,auxGraph,h1,h2,h3]
      · have hv : v.val < k := v.isLt
        simp [auxEnd,sourceInput,n,m,materializedWords,auxGraph]
        have he : v.addNat k = Fin.natAdd k v := by apply Fin.ext; simp [Nat.add_comm]
        rw [if_neg (by omega),he,Fin.addCases_right,Fin.addCases_right]
        simp
        omega

theorem auxiliary_source :
    auxiliary I=NaturalIncidence.Endpoint.finiteInput (auxGraph d.graph).tail (auxGraph d.graph).head := by
  have he : auxEnds I=List.ofFn (fun e : Fin (l+(k+(k+k))) =>
      ((auxGraph d.graph).tail e |>.val,(auxGraph d.graph).head e |>.val)) := by
    apply List.ext_getElem
    · simp [auxEnds,m,n,sourceInput,materializedWords]
      omega
    · intro i hi hj
      have h : i < l+(k+(k+k)) := by simpa using hj
      simp only [auxEnds,List.getElem_map,List.getElem_range,List.getElem_ofFn]
      exact auxEnd_source c d rs ⟨i,h⟩
  unfold auxiliary NaturalIncidence.Endpoint.finiteInput
  rw [he]
  change (k+3,l+3*k,_)=(k+3,l+(k+(k+k)),_)
  congr 2
  omega


end BlockFlow.Impl.CMGGame.LocalSetupWords
