import BlockFlow.Impl.Projection.ReplayUpdateAt
import Engine.RationalHistoryReplayWord

/-! Exact replay of the flat physical history table. Each
occupied matching is related to its sparse rational source
list, and the shared guard width covers all previous
normalized projection magnitudes. The source's list replay
and the physical indexed prefix agree in order. -/

namespace BlockFlow.Impl.Projection.HistoryWords

open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Approx BlockFlow.Gen
open HistoryReplay ReplayWords

variable {n D E F L M R : Nat}

-- Sketch: The replay guard is monotone in the current
-- coordinate magnitude: the same grid is used, and all
-- included mass and width terms increase monotonically.
theorem width_mono {Z Z' : Nat} (h : Z ≤ Z') :
    guardWidth D E F L M R Z  ≤  guardWidth D E F L M R Z' := by
  have hm : mass L M R Z ≤ mass L M R Z' := Nat.mul_le_mul_left _ h
  have hb : baseWidth D E F L M R Z ≤ baseWidth D E F L M R Z' := by
    unfold baseWidth gridWidth
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.clog_mono_right 2 hm) _) _
  have hf : finalWidth D E F L M R Z ≤ finalWidth D E F L M R Z' := by unfold finalWidth; omega
  have hg : guardMass D E F L M R Z ≤ guardMass D E F L M R Z' := Nat.add_le_add hm (Nat.pow_le_pow_right (by decide) hf)
  unfold guardWidth gridWidth
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.clog_mono_right 2 hg) _) _

structure Rep (p : Env) (d : Fin n → ℚ) (hs : List (List (Edge ℚ n))) : Prop where
  vertices : HistoryReplay.n p=n
  degree : HistoryReplay.degree p=List.ofFn (encode ∘ d)
  count : rounds p=hs.length
  records : ∀ j (hj : j < hs.length), rows p j=(hs[j]).map edgeWords

-- Sketch: Reading a canonical degree entry and current
-- matching rows supplies exactly the guarded update input.
theorem request_eq {p : Env} {d : Fin n → ℚ} {hs : List (List (Edge ℚ n))} (h : Rep p d hs)
    {j : Nat} (hj : j < hs.length) (q : Fin n → ℚ) (w F : Nat) (hcap : cap p=2^w) (hgrid : grid p=F) :
    request ((p,1,List.ofFn (encode ∘ q)),j)=updateSource w F d q hs[j] := by
  have hd : degreeCopy p=List.ofFn (encode ∘ d) := by
    apply List.ext_getElem
    · simp [degreeCopy,h.vertices]
    · intro i hi hj
      have hi' : i<n := by simpa using hj
      simp [degreeCopy,h.degree,Coordinates.read,h.vertices,hi']
  have hm : length p j=hs[j].length := by simpa [rows] using congrArg List.length (h.records j hj)
  change (cap p,grid p,HistoryReplay.n p,length p j,degreeCopy p,List.ofFn (encode ∘ q),rows p j)=_
  unfold updateSource
  rw [hcap,hgrid,h.vertices,hd,hm,h.records j hj]

-- Sketch: The initial sign fill, in local vertex order,
-- emits exactly the canonical encodings of ±1.
theorem initial_eq {p : Env} {d : Fin n → ℚ} {hs : List (List (Edge ℚ n))} (h : Rep p d hs)
    (σ : Fin n → Bool) : initial (p,List.ofFn (fun v => if σ v then 1 else 0))=
      (1,List.ofFn (fun v => encode (if σ v then (1:ℚ) else -1))) := by
  change (1,(List.range (HistoryReplay.n p)).map _)=(1,_)
  congr 1
  apply List.ext_getElem
  · simp [initial,h.vertices]
  · intro i hi hj
    let v : Fin n := ⟨i,by simpa using hj⟩
    have hlt : i<n := v.isLt
    simp [initial,sign,Coordinates.read, hlt]
    change (if σ v=false then ((0,1),1) else ((1,0),1))=encode (if σ v then 1 else -1)
    cases hv : σ v <;> rfl

-- Sketch: Induction over the actual committed matching
-- prefix uses the uniform enlarged guard theorem, then the
-- original normalized update's common-grid magnitude bound.
-- Its conservative magnitude is a power of replayGrowth;
-- the supplied width covers the largest such power.
theorem output_exact {p : Env} {d : Fin n → ℚ} {hs : List (List (Edge ℚ n))} (h : Rep p d hs)
    (σ : Fin n → Bool) (w : Nat) (hcap : cap p=2^w) (hgrid : grid p=F)
    (hd : ∀ i, GridBound D L (d i)) (he : ∀ es ∈ hs, ∀ e ∈ es, GridBound E M e.amount)
    (hlen : ∀ es ∈ hs, es.length ≤ R) (hD : 0 < D) (hE : 0 < E) (hF : 0 < F)
    (hw : guardWidth D E F L M R ((replayGrowth D L M R)^hs.length) ≤ w) :
    ∃ q, evalRat (normalizedReplayM (fun a => pure (gridFloorRat F a)) d hs σ)=some q ∧
      HistoryReplay.output (p,List.ofFn (fun v => if σ v then 1 else 0))=(1,List.ofFn (encode ∘ q)) := by
  let s := initial (p,List.ofFn (fun v => if σ v then 1 else 0))
  let init (v : Fin n) := if σ v then (1:ℚ) else -1
  let growth := replayGrowth D L M R
  let upd := normalizedUpdateM (fun a => pure (gridFloorRat F a)) d
  have hG : 1 ≤ growth := by unfold growth replayGrowth; omega
  have aux (j : Nat) (hj : j ≤ hs.length) : ∃ q,
      evalRat ((hs.take j).foldlM upd init)=some q ∧
      (List.range j).foldl (HistoryReplay.step p) s=(1,List.ofFn (encode ∘ q)) ∧
      ∀ v, GridBound F (growth^j) (q v) := by
    induction j with
    | zero =>
      refine ⟨init,rfl,initial_eq h σ,?_⟩
      intro v
      change GridBound F 1 (init v)
      unfold init
      split; exact GridBound.one _; exact (GridBound.one _).neg
    | succ j ih =>
      have hj' : j < hs.length := by omega
      obtain ⟨q,hq,hphys,hbound⟩ := ih (by omega)
      let es := hs[j]
      have hmem : es∈hs := List.getElem_mem hj'
      have hz : 1 ≤ growth^j := Nat.one_le_pow _ _ hG
      have hw' : guardWidth D E F L M R (growth^j) ≤ w :=
        (width_mono (Nat.pow_le_pow_right (by omega : 0 < growth) hj'.le)).trans hw
      obtain ⟨q',heval,hupdate⟩ := guarded_update_at w hw' d q es hd hbound (he es hmem) (hlen es hmem) hD hE hF hz
      refine ⟨q',?_,?_,?_⟩
      · rw [List.take_succ_eq_append_getElem hj',List.foldlM_append,evalRat_bind,hq]
        simp only [Option.bind_some,List.foldlM_cons,List.foldlM_nil,evalRat_bind,heval,evalRat_pure]
        have heval' : evalRat (upd q hs[j])=some q' := heval
        rw [heval']
        rfl
      · rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,hphys]
        unfold HistoryReplay.step
        rw [request_eq h hj' q w F hcap hgrid,hupdate]
        rfl
      · have hb := (normalizedUpdate_bound d q es hd hbound (he es hmem) (hlen es hmem) hD hE hF hz).2 q' heval
        rw [pow_succ]
        intro v
        simpa [growth,mul_comm] using hb v
  obtain ⟨q,hq,hphys,_⟩ := aux hs.length le_rfl
  rw [List.take_length] at hq
  refine ⟨q,?_,?_⟩
  · unfold normalizedReplayM
    rw [evalRat_bind]
    have hinit : evalRat (Method.gather (fun v => Method.ask (R := OpRet ℚ) (.const (if σ v then 1 else -1))))=some init := by
      apply evalRat_gather
      intro v; cases hv : σ v <;> simp [init,hv,evalRat_ask,replyRat] <;> rfl
    rw [hinit]
    exact hq
  · change (List.range (rounds p)).foldl (HistoryReplay.step p) s=_
    rw [h.count]
    exact hphys

end BlockFlow.Impl.Projection.HistoryWords
