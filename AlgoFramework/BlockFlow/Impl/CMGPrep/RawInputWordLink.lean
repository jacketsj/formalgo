import BlockFlow.Impl.CMGPrep.RawFlowWordLink

/-! Exact physical matching input with a shared integer grid.
The signed raw amounts and terminal imbalance cells decode
to the original rational method, and their normalized signs
give its positive supplies and absorptions. -/

namespace BlockFlow.Impl.CMGPrep.RawFlowWordLink

open Engine Engine.FixedGrid Engine.RationalWords BlockFlow.Spec BlockFlow.Gen
open GridInflowLink (decodeCell decode_value)

variable {n m : Nat} (G : Digraph n m)

-- Sketch: Each raw signed numerator is normalized by the
-- shared-grid product operation. Every exact incidence write
-- likewise normalizes its sum or difference.
theorem inflow_canonical (x : NaturalGridInflow.Input) (M : Nat) (hf : NaturalGridInflow.bounded M (NaturalGridInflow.flow x))
    (hcap : 2*NaturalGridInflow.m x*M ≤ NaturalGridInflow.cap x) :
    ∀ p ∈ (NaturalGridInflow.output x).2, canonical p := by
  rw [NaturalGridInflow.output_exact x M hf hcap]
  have h (is : List Nat) (s : List Parts) (hs : ∀ p ∈ s, canonical p) :
      ∀ p ∈ is.foldl (NaturalGridInflow.exactStep x) s, canonical p := by
    induction is generalizing s with
    | nil => exact hs
    | cons i is ih =>
      rw [List.foldl_cons]
      apply ih
      intro p hp
      unfold NaturalGridInflow.exactStep at hp
      dsimp only at hp
      rcases List.mem_or_eq_of_mem_set hp with hp | rfl
      · rcases List.mem_or_eq_of_mem_set hp with hp | rfl
        · exact hs p hp
        · exact normalize_canonical _
      · exact normalize_canonical _
  apply h
  intro p hp
  unfold NaturalGridInflow.seed at hp
  have he := (List.mem_replicate.mp hp).2
  subst p
  exact Or.inl rfl

-- Sketch: The signed imbalance has only one nonzero part.
-- Decoding its separate negative and positive magnitudes
-- gives the exact terminal source and sink pair.
theorem parts_eval (D : Nat) (a : Parts) (h : canonical a) :
    evalRat (imbalanceParts (0:ℚ) (decodeCell D a)) =
      some (decodeCell D (a.2,0),decodeCell D (a.1,0)) := by
  have hp : decodeCell D (a.1,0) = (a.1:ℚ)/D := by
    simp [decodeCell,decode_eq,MachineKit.Signed.domain_decode]
  have hn : decodeCell D (a.2,0) = (a.2:ℚ)/D := by
    simp [decodeCell,decode_eq,MachineKit.Signed.domain_decode]
  have ha : decodeCell D a = (a.1:ℚ)/D-(a.2:ℚ)/D := by
    simp [decodeCell,decode_eq,MachineKit.Signed.domain_decode,sub_div]
  rw [ha,hp,hn]
  rcases h with h | h
  · have h' : 0 ≤ (a.2:ℚ)/D := by positivity
    simp only [h,Nat.cast_zero,zero_div,zero_sub]
    by_cases hz : (a.2:ℚ)/D = 0
    · simp [hz,imbalanceParts,evalRat_bind,evalRat_ask,replyRat]
    · have hlt : ¬ 0 ≤ -(a.2:ℚ)/D := by
        have hh : 0 < (a.2:ℚ)/D := lt_of_le_of_ne h' (Ne.symm hz)
        simpa [neg_div] using not_le.mpr (neg_neg_of_pos hh)
      have hle : ¬ (a.2:ℚ)/D ≤ 0 := fun hh => hz (le_antisymm hh h')
      simp only [imbalanceParts,evalRat_bind,evalRat_ask,replyRat,decide_eq_true_eq,neg_nonneg,hle,if_false,Option.bind_some]
      simp
  · have h' : 0 ≤ (a.1:ℚ)/D := by positivity
    simp [h,imbalanceParts,evalRat_bind,evalRat_ask,replyRat,h']

-- Sketch: The physically computed raw vector and signed
-- inflow table decode to the two actual rational method
-- gathers. Terminal copies merely read their nonnegative
-- signed parts on the common denominator.
theorem raw_input_exact (D C M : Nat) (φ : ℚ) (f : Fin (m+(n+(n+n))) → ℚ) (blocked : Fin n → Bool)
    (hf : ∀ e, Denom D (f e)) (hD : 0 < D) (hm : ∀ e, |rawFlow G φ f blocked e| ≤ M)
    (hc : 2*m*(rawGrid D φ*M) ≤ C) :
    let y := NaturalRawFlow.output (source G D C φ f blocked)
    ∃ out, evalRat (rawM G φ f blocked) = some out ∧
      y.2.1 = rawGrid D φ ∧
      y.2.2.1.map (decodeCell y.2.1) = List.ofFn out.flow ∧
      y.2.2.2.map (fun a => decodeCell y.2.1 (a.2,0)) = List.ofFn out.source ∧
      y.2.2.2.map (fun a => decodeCell y.2.1 (a.1,0)) = List.ofFn out.sink := by
  let x := source G D C φ f blocked
  let a (e : Fin m) := NaturalRawFlow.rawCell x e.val
  let E := rawGrid D φ
  have hparts : (NaturalRawFlow.rawCells x).2 = List.ofFn a := by
    apply List.ext_getElem
    · simp [NaturalRawFlow.rawCells,NaturalRawFlow.m,x,source]
    · intro i hi hj
      simp [NaturalRawFlow.rawCells,a]
  have hval (e : Fin m) : decodeCell E (a e) = rawFlow G φ f blocked e := by
    apply Rat.cast_injective (α := ℝ)
    rw [decode_value]
    exact rawCell_value G D C φ f blocked hf hD e
  have hfun : decodeCell E ∘ a = rawFlow G φ f blocked := funext hval
  have hbound (e : Fin m) : magnitude (a e) ≤ E*M := rawCell_magnitude G D C φ f blocked hf hD M hm e
  obtain ⟨imb,himb,himb'⟩ := GridInflowLink.output_exact E C G a (E*M) hbound hc
  rw [hfun] at himb
  have hinput : NaturalRawFlow.inflowInput (NaturalRawFlow.rawCells x) =
      (C,n,m,List.ofFn (fun e => ((G.tail e).val,(G.head e).val)),List.ofFn a) := by
    unfold NaturalRawFlow.inflowInput
    rw [hparts]
    rfl
  let bs := (NaturalGridInflow.output (NaturalRawFlow.inflowInput (NaturalRawFlow.rawCells x))).2
  have hbdecode : bs.map (decodeCell E) = List.ofFn imb := by unfold bs; rw [hinput]; exact himb'
  have hbsize : bs.length = n := by simpa using congrArg List.length hbdecode
  have hcanonical : ∀ a ∈ bs, canonical a := by
    unfold bs
    rw [hinput]
    apply inflow_canonical (C,n,m,List.ofFn (fun e => ((G.tail e).val,(G.head e).val)),List.ofFn a) (E*M) _ hc
    intro a ha
    change a ∈ List.ofFn (fun e => NaturalRawFlow.rawCell x e.val) at ha
    obtain ⟨e,rfl⟩ := List.mem_ofFn.mp ha
    exact hbound e
  let v (i : Fin n) : Parts := bs[i.val]'(by simpa [hbsize] using i.isLt)
  have hv (i : Fin n) : decodeCell E (v i) = imb i := by
    have he := congrArg (fun l : List ℚ => l[i.val]?) hbdecode
    have hi : i.val < bs.length := by rw [hbsize]; exact i.isLt
    simp only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_ofFn,i.isLt,dif_pos,Option.map_some,Option.some.injEq] at he
    exact he
  let out : RawReply ℚ n m := ⟨rawFlow G φ f blocked,fun i => decodeCell E ((v i).2,0),fun i => decodeCell E ((v i).1,0)⟩
  have hsupply : evalRat (supplyM G (rawFlow G φ f blocked)) = some (out.source,out.sink) := by
    unfold supplyM
    simp only [evalRat_bind,himb,Option.bind_some,evalRat_ask,replyRat]
    have hpair : evalRat (Method.gather (fun i => imbalanceParts (0:ℚ) (imb i))) =
        some (fun i => (out.source i,out.sink i)) := by
      apply evalRat_gather
      intro i
      change evalRat (imbalanceParts (0:ℚ) (imb i)) = _
      rw [← hv i]
      exact parts_eval E (v i) (hcanonical _ (List.getElem_mem _))
    rw [hpair]
    rfl
  refine ⟨out,?_,rfl,?_,?_,?_⟩
  · simp only [rawM,evalRat_bind,rawFlow_eval G φ f blocked,Option.bind_some,hsupply,evalRat_pure]
    rfl
  · change (NaturalRawFlow.rawCells x).2.map (decodeCell E) = _
    rw [hparts,List.map_ofFn,hfun]
  · change bs.map (fun a => decodeCell E (a.2,0)) = _
    apply List.ext_getElem
    · simp [hbsize]
    · intro i hi hj
      simp [out,v]
  · change bs.map (fun a => decodeCell E (a.1,0)) = _
    apply List.ext_getElem
    · simp [hbsize]
    · intro i hi hj
      simp [out,v]

end BlockFlow.Impl.CMGPrep.RawFlowWordLink
