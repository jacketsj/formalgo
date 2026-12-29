import BlockFlow.Impl.CMGPrep.MatchingWords
import BlockFlow.Impl.CMGPrep.RawInputWordLink
import BlockFlow.Impl.Shortcut.ReverseMethodExact

/-! The complete compiled matching has an unchanged
rational source observation. Common-grid raw orientation
and imbalance, tie-exact shortcut elimination and canonical
greedy output all link in their actual evaluation order. -/

namespace BlockFlow.Impl.CMGPrep.MatchingWords

open Engine Engine.FixedGrid Engine.RationalWords Engine.Library BlockFlow.Spec BlockFlow.Gen BlockFlow.Approx
open BlockFlow.Impl.Shortcut.StoreWords RawFlowWordLink GridInflowLink

variable {n m : Nat} (G : Digraph n m)

/-- Input from the same fair answer, clipped parent mask,
and requested matching source targets. -/
def source (C D cap F : Nat) (φ : ℚ) (f : Fin (m+(n+(n+n))) → ℚ) (blocked : Fin n → Bool) (want : Fin n → Nat) : Input :=
  ((C,encode φ),(D,cap,n,m,List.ofFn (fun e => ((G.tail e).val,(G.head e).val)),List.ofFn (maskWord ∘ blocked),List.ofFn (encode ∘ f)),F,List.ofFn want)

-- Sketch: The rational raw reply links to the real raw
-- flow and its exact source/sink table. Exact balance
-- follows directly from the signed-imbalance split.
theorem raw_balanced {φ : ℚ} {f : Fin (m+(n+(n+n))) → ℚ} {blocked : Fin n → Bool}
    {r : RawReply ℚ n m} (hr : evalRat (rawM G φ f blocked)=some r) :
    ∀ v, G.inflow (fun e => (r.flow e : ℝ)) v = (r.sink v : ℝ)-(r.source v : ℝ) := by
  obtain ⟨a,ha,hcast⟩ := rawM_rat G (show ScalarRep φ (φ:ℝ) from rfl) (g := fun e => (f e:ℝ)) (fun _ => rfl) blocked
  have he := Option.some.inj (ha.symm.trans hr)
  subst a
  let raw := evalExact (rawFlowM G (φ:ℝ) (fun e => (f e:ℝ)) blocked)
  have he : evalExact (rawM G (φ:ℝ) (fun e => (f e:ℝ)) blocked) = ⟨raw,roundRawSource G raw,roundRawSink G raw⟩ := by
    unfold rawM; rw [evalExact_bind,evalExact_bind,supplyM_eval]; rfl
  rw [he] at hcast
  have hflow : (fun e => (r.flow e:ℝ))=raw := funext hcast.flow
  intro v
  rw [hflow,show (r.source v:ℝ)=roundRawSource G raw v from hcast.source v,show (r.sink v:ℝ)=roundRawSink G raw v from hcast.sink v]
  exact roundRaw_balance G raw v

-- Sketch: Identifying a decoded list's indexed function
-- supplies the exact rational read on every valid index.
theorem read_eq {A B : Type} [Inhabited A] {k : Nat} {xs : List A} {F : A → B} {f : Fin k → B}
    (h : xs.map F=List.ofFn f) (i : Fin k) : F (Coordinates.read xs i.val)=f i := by
  have hlen : xs.length=k := by simpa using congrArg List.length h
  have hi : i.val<xs.length := hlen ▸ i.isLt
  have hp := congrArg (fun ys : List B => ys[i.val]?) h
  simp only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_ofFn,i.isLt,dif_pos,Option.map_some,Option.some.injEq] at hp
  simpa [Coordinates.read,hi] using hp

theorem read_list {A : Type} [Inhabited A] {k : Nat} {xs : List A} (h : xs.length=k) :
    List.ofFn (fun i : Fin k => Coordinates.read xs i.val)=xs := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi hj; simp [Coordinates.read,hj]

-- Sketch: The guarded common scale is the exact one.
-- Its physical raw output determines the same flow and
-- source/sink arrays as the rational method. The verified
-- common-grid pipeline is then exactly the original greedy
-- matching continuation, including every operation count.
theorem matching_exact (C D cap F M : Nat) (φ : ℚ) (f : Fin (m+(n+(n+n))) → ℚ)
    (blocked left : Fin n → Bool) (d : Fin n → ℚ) (want : Fin n → Nat)
    (hD : 0 < D) (hF : 0 < F) (hf : ∀ e, Denom D (f e))
    (hm : ∀ e, |rawFlow G φ f blocked e|≤M) (hcap : 2*m*(rawGrid D φ*M)≤cap)
    (hwant : ∀ v, (want v:ℝ)/F=if left v then (d v:ℝ)/24 else 0)
    (hscale : RawScaleWord.scale (RawScaleWord.output (C,encode φ))=(1,encode (rawScale φ))) :
    ∃ r, evalRat (greedyMatchingM G φ f blocked left d)=some (some r) ∧
      output (source G C D cap F φ f blocked want)=replyWords r := by
  let x := source G C D cap F φ f blocked want
  let y := NaturalRawFlow.output (RawFlowWordLink.source G D cap φ f blocked)
  let E := rawGrid D φ
  obtain ⟨r,hr,hgrid,hf',hs',ht'⟩ := raw_input_exact G D cap M φ f blocked hf hD hm hcap
  have hgrid : y.2.1=E := hgrid
  have hf' : y.2.2.1.map (decodeCell E)=List.ofFn r.flow := by rw [← hgrid]; exact hf'
  have hs' : y.2.2.2.map (fun a => decodeCell E (a.2,0))=List.ofFn r.source := by rw [← hgrid]; exact hs'
  have ht' : y.2.2.2.map (fun a => decodeCell E (a.1,0))=List.ofFn r.sink := by rw [← hgrid]; exact ht'
  let flow (e : Fin m) := Coordinates.read y.2.2.1 e.val
  let imb (v : Fin n) := Coordinates.read y.2.2.2 v.val
  have hfread : decodeCell E ∘ flow=r.flow := funext (read_eq hf')
  have hsread : (fun v => decodeCell E ((imb v).2,0))=r.source := funext (read_eq hs')
  have htread : (fun v => decodeCell E ((imb v).1,0))=r.sink := funext (read_eq ht')
  have hdiv : ∀ v, G.inflow (flowVal E flow) v=sinkVal E imb v-sourceVal E imb v := by
    have he : flowVal E flow = fun e => (r.flow e:ℝ) := by funext e; rw [← hfread]; exact (decode_value _ _).symm
    have hsrc : sourceVal E imb = fun v => (r.source v:ℝ) := by
      funext v; rw [← hsread]; rw [decode_value]; simp [sourceVal,value,raw]
    have hsnk : sinkVal E imb = fun v => (r.sink v:ℝ) := by
      funext v; rw [← htread]; rw [decode_value]; simp [sinkVal,value,raw]
    rw [he,hsrc,hsnk]
    exact raw_balanced G hr
  obtain ⟨out,ho,hout⟩ := continuation_exact G E F (Nat.mul_pos (rawScale φ).den_pos hD) hF flow imb d left want hdiv hwant
  rw [hfread,hsread,htread] at ho
  have hflow : List.ofFn flow=y.2.2.1 := read_list (by simpa using congrArg List.length hf')
  have himb : List.ofFn imb=y.2.2.2 := read_list (by simpa using congrArg List.length hs')
  have hraw : rawInput (scaleStage x)=(RawFlowWordLink.source G D cap φ f blocked,1,F,List.ofFn want) := by
    unfold rawInput scaleStage x source
    rw [hscale]
    rfl
  have hpipe : pipelineInput (rawStage (scaleStage x))=(BlockFlow.Impl.Shortcut.StoreWords.pipelineInput G E F flow imb want,1) := by
    unfold rawStage; rw [hraw]
    change ((n,m,y.2.1,F,List.ofFn (fun e => ((G.tail e).val,(G.head e).val)),y.2.2.1,y.2.2.2,List.ofFn want),1)=_
    rw [hgrid,← hflow,← himb]; rfl
  refine ⟨out,?_,?_⟩
  · have he : greedyMatchingM G φ f blocked left d = (rawM G φ f blocked >>= fun z => pruneContinuation G z.flow z.source z.sink d left) := by
      unfold greedyMatchingM
      congr 1
      funext z
      unfold pruneContinuation
      congr 1
      funext dec
      cases dec <;> rfl
    rw [he,evalRat_bind,hr,Option.bind_some]
    exact ho
  · change recordStage (pipelineStage (rawStage (scaleStage x)))=replyWords out
    unfold pipelineStage
    rw [hpipe]
    change finish (ShortcutRecordsWord.output (ShortcutPipeline.reverseOutput (BlockFlow.Impl.Shortcut.StoreWords.pipelineInput G E F flow imb want)),1)=_
    rw [hout]
    rfl

end BlockFlow.Impl.CMGPrep.MatchingWords
