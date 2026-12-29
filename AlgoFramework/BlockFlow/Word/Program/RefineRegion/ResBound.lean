import BlockFlow.Word.Program.RefineRegion.BillBounds
import BlockFlow.Word.Residual

/-!
# WP6 helper: `Setup.Fine.mono_A`, `Setup.Words.Bounded.mono_v`, and live-state bound on `residualF`

1. `setupFine_mono_A`: `A₁ ≤ A₂ → Setup.Fine c hk κ W₀ A₂ j a w x → Setup.Fine c hk κ W₀ A₁ j a w x`.
2. `setupWords_bounded_mono_v`: `v₁ ≤ v₂ → x.Bounded w v₁ → x.Bounded w v₂`.
3. `residualF_value_bound`: on any `ResCtx` satisfying `CtxRows`, `WordsSmall V`, and `Residual.Fine`,
   and any retained live state `z`, every coordinate of `Residual.residualF E (x, z)` satisfies
   `|FixedGrid.value n (Storage.read (Residual.residualF E (x, z)) e.val)| ≤ 2 ^ (14 * V)`.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.Program.RefineRegion.ResBound

open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.SignedRatio
open Engine.RationalWords (encode decode)
open MachineKit.Control Formalgo
open BlockFlow.BlockInstance BlockFlow.Spec BlockFlow.Gen BlockFlow.Rbcd BlockFlow.Rbcd.Budget
open BlockFlow.Rbcd.BlockSolver
open BlockFlow.Ipm.Saddle BlockFlow.Ipm.Nonlinear BlockFlow.Ipm.Nonlinear.Refine
open BlockFlow.Ipm.Nonlinear.Cache.Live BlockFlow.Ipm.Nonlinear.Words.Runtime
open BlockFlow.Word BlockFlow.Word.Eval BlockFlow.Word.BlockStep BlockFlow.Word.Residual
open BlockFlow.Applications.Circuit.Precision.FloatWords

theorem setupFine_mono_A {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap k : ℕ}
    {c : Call d q overlap} {hk : BlockWidth I k} {κ : ℝ} {W₀ A₁ A₂ j a w : ℕ} {x : Setup.Words}
    (hA : A₁ ≤ A₂) (hf : Setup.Fine c hk κ W₀ A₂ j a w x) :
    Setup.Fine c hk κ W₀ A₁ j a w x where
  h := hf.h
  alpha := hf.alpha
  tau := hf.tau
  radius := hf.radius
  omega := hf.omega
  guard := hf.guard
  mu := hf.mu
  stepH := hf.stepH
  stepAlpha := hf.stepAlpha
  head := hf.head
  grid := hf.grid
  grid_fine :=
    (Nat.mul_le_mul_left 2
      (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA)))).trans
      hf.grid_fine
  residualGrid := hf.residualGrid
  bits_pos := hf.bits_pos
  bits := hf.bits
  scale := hf.scale
  widthBase := hf.widthBase
  width := hf.width
  radiusBits := hf.radiusBits
  fuel := hf.fuel
  clamp := hf.clamp
  reply := hf.reply
  cap := hf.cap
  gridBase := hf.gridBase
  fineBits := hf.fineBits
  fineWidth := hf.fineWidth
  fineMargin := hf.fineMargin
  fineCost := hf.fineCost

theorem setupWords_bounded_mono_v {x : Setup.Words} {w v₁ v₂ : ℕ}
    (hv : v₁ ≤ v₂) (hb : x.Bounded w v₁) : x.Bounded w v₂ where
  data := hb.data
  scales a ha := (hb.scales a ha).trans (Nat.pow_le_pow_right two_pos hv)

private theorem fits_decode_abs_le {r : Ratio} {V : ℕ} (hf : SignedRatio.Fits r V) :
    |(Engine.RationalWords.decode r : ℝ)| ≤ (2 : ℝ) ^ V := by
  by_cases hd : r.2 = 0
  · have hdec : (Engine.RationalWords.decode r : ℝ) = 0 := by
      unfold Engine.RationalWords.decode; rw [hd]; simp
    rw [hdec, abs_zero]; positivity
  · have hden_pos : 0 < r.2 := Nat.pos_of_ne_zero hd
    have hden1 : (1 : ℝ) ≤ (r.2 : ℝ) := by exact_mod_cast hden_pos
    have hnum : |(raw r.1 : ℝ)| ≤ (2 : ℝ) ^ V := by
      have hm : (magnitude r.1 : ℝ) ≤ (2 : ℝ) ^ V := by exact_mod_cast hf.num
      have hab : |(raw r.1 : ℝ)| ≤ (magnitude r.1 : ℝ) := by
        unfold raw magnitude; push_cast
        rw [abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) r.1.1, Nat.cast_nonneg (α := ℝ) r.1.2]
      exact hab.trans hm
    have hdec : (Engine.RationalWords.decode r : ℝ) = (raw r.1 : ℝ) / (r.2 : ℝ) := by
      unfold Engine.RationalWords.decode
      rw [Rat.mkRat_eq_div]
      push_cast
      unfold raw; change (((r.1.1 : ℤ) - (r.1.2 : ℤ) : ℤ) : ℝ) / (r.2 : ℝ) = _
      push_cast; rfl
    rw [hdec, abs_div, abs_of_pos (by linarith : (0 : ℝ) < r.2)]
    exact (div_le_self (abs_nonneg _) hden1).trans hnum

private theorem fits_decode_inv_le {r : Ratio} {V : ℕ} (hf : SignedRatio.Fits r V)
    (hpos : (0 : ℝ) < (Engine.RationalWords.decode r : ℝ)) :
    1 / (Engine.RationalWords.decode r : ℝ) ≤ (2 : ℝ) ^ V := by
  have hd_ne : r.2 ≠ 0 := by
    intro h0
    have : (Engine.RationalWords.decode r : ℝ) = 0 := by
      unfold Engine.RationalWords.decode; rw [h0]; simp
    linarith
  have hd_pos : (0 : ℝ) < r.2 := by exact_mod_cast Nat.pos_of_ne_zero hd_ne
  let zint : ℤ := (r.1.1 : ℤ) - (r.1.2 : ℤ)
  have hdec : (Engine.RationalWords.decode r : ℝ) = (zint : ℝ) / (r.2 : ℝ) := by
    unfold Engine.RationalWords.decode
    rw [Rat.mkRat_eq_div]
    push_cast
    rfl
  rw [hdec] at hpos ⊢
  have hr_pos : (0 : ℝ) < (zint : ℝ) := (div_pos_iff_of_pos_right hd_pos).mp hpos
  have hr_int : (1 : ℤ) ≤ zint := Int.add_one_le_iff.mpr (by exact_mod_cast hr_pos)
  have hr1 : (1 : ℝ) ≤ (zint : ℝ) := by exact_mod_cast hr_int
  rw [one_div_div]
  calc (r.2 : ℝ) / (zint : ℝ) ≤ (r.2 : ℝ) := div_le_self hd_pos.le hr1
    _ ≤ (2 : ℝ) ^ V := by exact_mod_cast hf.den

private theorem floatQ_abs_le {M T b : ℕ} {w : SignedWords} {q : ℚ}
    (hw : w.1 ≤ 1) (hv : Valid b w.2)
    (hq : floatQ M T (BlockFlow.Applications.Circuit.Precision.scale b) w = some q) :
    |(q : ℝ)| ≤ 2 * ((M : ℝ) + 1) := by
  obtain ⟨he, hle, _⟩ := replyValue_bounds hw hv
  unfold floatQ at hq
  by_cases h0 : w.2.2 = 0
  · rw [if_pos h0] at hq
    obtain rfl := Option.some.inj hq
    simp; positivity
  · rw [if_neg h0] at hq
    have hexp : replyExp w = integer w.2.1 := by unfold replyExp; rw [if_neg h0]
    by_cases hpos : 0 ≤ integer w.2.1
    · rw [if_pos hpos] at hq
      by_cases hM : 2 ^ (integer w.2.1).toNat ≤ M
      · rw [if_pos hM] at hq
        obtain rfl := Option.some.inj hq
        have hpow : (2 : ℝ) ^ (integer w.2.1) = ((2 ^ (integer w.2.1).toNat : ℕ) : ℝ) := by
          have : ((integer w.2.1).toNat : ℤ) = integer w.2.1 := Int.toNat_of_nonneg hpos
          rw [← this, zpow_natCast]; push_cast; rfl
        have hMR : ((2 ^ (integer w.2.1).toNat : ℕ) : ℝ) ≤ M := by exact_mod_cast hM
        rw [hexp, hpow] at hle
        linarith
      · rw [if_neg hM] at hq; cases hq
    · rw [if_neg hpos] at hq
      by_cases hT : 2 ^ (-integer w.2.1).toNat ≤ T
      · rw [if_pos hT] at hq
        obtain rfl := Option.some.inj hq
        have hle1 : (2 : ℝ) ^ (integer w.2.1) ≤ 1 := by
          have hlt : integer w.2.1 ≤ 0 := le_of_lt (not_le.mp hpos)
          exact zpow_le_one_of_nonpos₀ one_le_two hlt
        rw [hexp] at hle
        have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
        linarith
      · rw [if_neg hT] at hq
        obtain rfl := Option.some.inj hq
        simp; positivity

private theorem list_set_forall {α : Type} {P : α → Prop} {l : List α} {k : ℕ} {v : α}
    (hl : ∀ x ∈ l, P x) (hv : P v) : ∀ x ∈ l.set k v, P x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
  rw [List.getElem_set]
  split_ifs
  · exact hv
  · exact hl _ (List.getElem_mem (by simpa using hi))

private theorem foldl_set_forall {α : Type} {P : α → Prop}
    (ws : List (ℕ × α)) (bank : List α)
    (hb : ∀ x ∈ bank, P x) (hw : ∀ p ∈ ws, P p.2) :
    ∀ x ∈ ws.foldl (fun b p => b.set p.1 p.2) bank, P x := by
  induction ws generalizing bank with
  | nil => exact hb
  | cons p ps ih =>
    simp only [List.foldl_cons]
    exact ih _ (list_set_forall hb (hw p List.mem_cons_self))
      (fun q hq => hw q (List.mem_cons_of_mem p hq))

private theorem foldl_blocks_forall {α : Type} {P : α → Prop}
    (W : ℕ → List (ℕ × α)) (is : List ℕ) (bank : List α)
    (hb : ∀ x ∈ bank, P x) (hW : ∀ i ∈ is, ∀ p ∈ W i, P p.2) :
    ∀ x ∈ is.foldl (fun b i => (W i).foldl (fun b' p => b'.set p.1 p.2) b) bank, P x := by
  induction is generalizing bank with
  | nil => exact hb
  | cons i is ih =>
    simp only [List.foldl_cons]
    exact ih _ (foldl_set_forall (W i) bank hb (hW i List.mem_cons_self))
      (fun j hj => hW j (List.mem_cons_of_mem i hj))

private theorem mem_of_mem_slice {α : Type} (s : List ℕ × List α) (i : ℕ) {x : α}
    (hx : x ∈ Segments.slice s i) : x ∈ s.2 := by
  unfold Segments.slice at hx
  exact List.mem_of_mem_drop (List.mem_of_mem_take hx)

private theorem mapM_range_spec {f : ℕ → Option ℚ} {n : ℕ} {gs : List ℚ}
    (h : (List.range n).mapM f = some gs) :
    gs.length = n ∧ ∀ k (hk : k < n), f k = some (gs.getD k 0) := by
  have aux : ∀ (ks : List ℕ) (gs : List ℚ), ks.mapM f = some gs →
      gs.length = ks.length ∧ ∀ a (ha : a < ks.length) (hb : a < gs.length),
        f ks[a] = some gs[a] := by
    intro ks
    induction ks with
    | nil =>
      intro gs hgs
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hgs
      subst hgs
      exact ⟨rfl, fun _ ha => absurd ha (Nat.not_lt_zero _)⟩
    | cons k rest ih =>
      intro gs hgs
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hgs
      obtain ⟨g, hg, gs', hgs', rfl⟩ := hgs
      obtain ⟨hlen, hget⟩ := ih gs' hgs'
      refine ⟨by simp [hlen], fun a ha hb => ?_⟩
      cases a with
      | zero => simpa using hg
      | succ a => exact hget a (by simpa using ha) (by simpa using hb)
  obtain ⟨hlen, hget⟩ := aux (List.range n) gs h
  rw [List.length_range] at hlen
  refine ⟨hlen, fun k hk => ?_⟩
  have h1 := hget k (by simpa using hk) (by omega)
  simp only [List.getElem_range] at h1
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact h1

/-- Direct live-state magnitude bound on every entry of `Residual.residualF E (x, z)`, using only
`WordsSmall V`, `CtxRows`, `Residual.Fine`, and `Residual.call_cost`. -/
theorem residualF_value_bound {S : Type} [Layout S] [Formalgo.Code S ℕ]
    {E : Evaluator S} {F : Eval.Family} {s : S} {κ : ℝ} {W₀ : ℕ} {Tm Hm : ℕ → ℕ → ℕ}
    {I : BlockInstance} {d : Problem I} {q : ℝ} {overlap : ℕ} (c : Call d q overlap)
    {D K : ℕ} {t : Cap.Stored.Trial c.saddle D K} {pr : Cap.Stored.Precision t}
    {a : Words.Runtime.Layout} {n V : ℕ}
    {size : Fin c.saddle.q → ℕ} {order : ∀ i, Fiber c.saddle i ≃ Fin (size i)}
    {x : ResCtx S}
    (hE : Implements E F s κ W₀ Tm Hm) (hs : x.1.1 = s)
    (hrows : CtxRows c F size order x.1)
    (hsmall : WordsSmall c.saddle.q V x.1)
    (hfine : Residual.Fine c t κ W₀ size order n x)
    (ha : Config pr n a)
    (hV1 : 1 ≤ V) (hnV : n ≤ 2 ^ V) (hMV : x.2.M ≤ 2 ^ V) (hVV : x.2.V ≤ n * 2 ^ V)
    (z : Mutable) (hz : Retained pr n a (CacheRep pr n) z)
    (hl : Words.Runtime.Live c.saddle n a z) :
    ∀ e : Fin c.saddle.N,
      |FixedGrid.value n (Storage.read (Residual.residualF E (x, z)) e.val)| ≤
        (2 : ℝ) ^ (14 * V) := by
  have hn0 : 0 < n := ha.positive
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have h2V1 : (1 : ℝ) ≤ (2 : ℝ) ^ V := one_le_pow₀ one_le_two
  have h2V2 : (2 : ℝ) ≤ (2 : ℝ) ^ V := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ V := pow_le_pow_right₀ one_le_two hV1
  -- Show EVERY element in `residualF E (x, z)` satisfies `|value n p| ≤ 2^(14 * V)`.
  suffices hall : ∀ p ∈ Residual.residualF E (x, z), |FixedGrid.value n p| ≤ (2 : ℝ) ^ (14 * V) by
    intro e
    unfold Storage.read Coordinates.read
    by_cases hlt : e.val < (Residual.residualF E (x, z)).length
    · rw [List.getElem?_eq_getElem hlt, Option.getD_some]
      exact hall _ (List.getElem_mem hlt)
    · rw [List.getElem?_eq_none (not_lt.mp hlt), Option.getD_none]
      change |FixedGrid.value n (0, 0)| ≤ _
      simp [FixedGrid.value, raw]
  unfold Residual.residualF
  refine foldl_blocks_forall (blockWrites E x z) (List.range x.1.2.2.1.length)
    (List.replicate z.1.1.length (0, 0)) ?_ ?_
  · intro p hp
    obtain rfl := List.eq_of_mem_replicate hp
    simp [FixedGrid.value, raw]
  · intro i hi p hp
    rw [List.mem_range, hrows.blocks] at hi
    let fi : Fin c.saddle.q := ⟨i, hi⟩
    unfold blockWrites at hp
    cases hbg : blockGrad E x z i with
    | none =>
      rw [hbg] at hp
      obtain ⟨m, _, rfl⟩ := List.mem_map.mp hp
      have hval : FixedGrid.value n (x.2.V, 0) = (x.2.V : ℝ) / n := by
        unfold FixedGrid.value raw; push_cast; simp
      rw [hval, abs_of_nonneg (by positivity), div_le_iff₀ hnR]
      calc (x.2.V : ℝ) ≤ (n : ℝ) * (2 : ℝ) ^ V := by exact_mod_cast hVV
        _ ≤ (2 : ℝ) ^ (14 * V) * (n : ℝ) := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) hnR.le
    | some gs =>
      rw [hbg] at hp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      have hj' : j < (Segments.slice x.1.2.2.2 i).length := by simpa [rowsAt] using hj
      simp only [List.getElem_mapIdx]
      let m := (Segments.slice x.1.2.2.2 i)[j]'hj'
      let g := gs.getD j 0
      let fj : Fin (size fi) := ⟨j, by rw [← hrows.count fi]; exact hj'⟩
      have hm_eq : m = (Segments.slice x.1.2.2.2 fi.val).getD fj.val default := by
        simp only [m, fj, fi, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj', Option.getD_some]
      have hm_mem : m ∈ x.1.2.2.2.2 := mem_of_mem_slice x.1.2.2.2 i (List.getElem_mem hj')
      have hconv : |FixedGrid.value n (SignedRatio.convert x.2.n (encode (memberF x z m g))) -
          (memberF x z m g : ℝ)| ≤ 1 / (n : ℝ) := by
        rw [hfine.grid, SignedRatio.convert_eq, Engine.RationalWords.model_encode]
        exact (truncateReal_bound hn0 _).2.le
      have h1n : 1 / (n : ℝ) ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast hn0)
      -- Bound `|(g : ℝ)| ≤ 2 ^ (V + 2)`
      have hg_le : |(g : ℝ)| ≤ (2 : ℝ) ^ (V + 2) := by
        unfold blockGrad at hbg
        by_cases hskip : (headAt x i).2.1 = 0 ∨ rowsAt x i = []
        · rw [if_pos hskip] at hbg
          obtain rfl := Option.some.inj hbg
          have : g = 0 := by
            simp only [g, List.getD_eq_getElem?_getD, List.getElem?_replicate]
            split <;> rfl
          rw [this]; simp
        · rw [if_neg hskip] at hbg
          by_cases hcall : calls x z i = true
          · rw [if_pos hcall] at hbg
            obtain ⟨_, hans_ex⟩ := Residual.call_cost c hE hs hrows hfine ha z hz hl fi
            obtain ⟨B, hans⟩ := hans_ex hcall
            set y := (E.run (s, request x z i)).2
            have hbg' : decodeReply x.2 (rowsAt x i).length y = some gs := by
              simpa only [y, ← hs] using hbg
            unfold decodeReply at hbg'
            rw [hfine.scale] at hbg'
            cases hv : floatQ x.2.M x.2.T
                (BlockFlow.Applications.Circuit.Precision.scale x.2.bits) (0, y.1) with
            | none => rw [hv] at hbg'; cases hbg'
            | some val =>
              rw [hv] at hbg'; dsimp only at hbg'
              by_cases hval_le : val ≤ (x.2.Cmax : ℚ)
              · rw [if_pos hval_le] at hbg'
                obtain ⟨_, hget⟩ := mapM_range_spec hbg'
                have hfj := hget j hj'
                by_cases hjy : j < y.2.length
                · have hmemy : y.2.getD j default ∈ y.2 := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjy, Option.getD_some]
                    exact List.getElem_mem hjy
                  have hfit := hans.2.2 _ hmemy
                  have hfl := floatQ_abs_le hfit.1 hfit.2.1 hfj
                  have hMle : (x.2.M : ℝ) ≤ (2 : ℝ) ^ V := by exact_mod_cast hMV
                  have hpow2 : (2 : ℝ) ^ (V + 2) = 4 * (2 : ℝ) ^ V := by rw [pow_add]; ring
                  linarith
                · have hdef : y.2.getD j default = default := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hjy),
                      Option.getD_none]
                  rw [hdef] at hfj
                  have h0 : floatQ x.2.M x.2.T
                      (BlockFlow.Applications.Circuit.Precision.scale x.2.bits) default = some 0 := by
                    unfold floatQ; rfl
                  rw [h0] at hfj
                  have hg0 : g = 0 := (Option.some.inj hfj).symm
                  rw [hg0]; simp
              · rw [if_neg hval_le] at hbg'; cases hbg'
          · rw [if_neg hcall] at hbg; cases hbg
      -- Now bound `|(memberF x z m g : ℝ)|` using `WordsSmall V` and `Live`!
      have hsc := hrows.scalar fi
      have hmem_row := hrows.member fi fj
      dsimp only at hmem_row
      rw [← hm_eq] at hmem_row
      have hfit_h : SignedRatio.Fits x.1.2.1.2.2.2.1.1 V := hsmall.ratios _ (by simp)
      have hfit_a : SignedRatio.Fits x.1.2.1.2.2.2.1.2.1 V := hsmall.ratios _ (by simp)
      have hfit_t : SignedRatio.Fits x.1.2.1.2.2.2.1.2.2 V := hsmall.ratios _ (by simp)
      have hfit_m := hsmall.members m hm_mem
      have hh_pos : (0 : ℝ) < (hQ x : ℝ) := by
        unfold hQ; rw [hsc.1]; exact c.hyp.h_pos
      have ha_pos : (0 : ℝ) < (alphaQ x : ℝ) := by
        unfold alphaQ; rw [hsc.2.1]; exact c.hyp.α_pos
      have hb_pos : (0 : ℝ) < (decode m.2.1 : ℝ) := by
        rw [hmem_row.2.1]
        exact Oracle.source_base_pos c.hyp c.active.ipm.1.tau_pos.le fi (order fi) fj
      have hfac_pos : (0 : ℝ) < (factor x z m : ℝ) := by
        unfold factor hQ
        rw [hfine.grid]
        push_cast
        have hgv : (gridVal n (Storage.read z.1.1 m.1) : ℝ) =
            FixedGrid.value n (Storage.read z.1.1 m.1) := by
          unfold gridVal FixedGrid.value raw; push_cast; rfl
        rw [hsc.1, hgv, hmem_row.1]
        have := (div_lt_iff₀ c.hyp.h_pos).mp (hl.1 ((order fi).symm fj).val)
        change -1 < FixedGrid.value n (Storage.read z.1.1 ((order fi).symm fj).val.val) *
          c.params.h at this
        change 0 < 1 + c.params.h * _
        linarith
      -- `1 / (factor x z m : ℝ) ≤ 2 ^ (2 * V)` since `factor = 1 + hQ * (raw p / n) > 0`
      -- has denominator dividing `hQ_ratio.2 * n ≤ 2^V * 2^V = 2^(2*V)`!
      have hinv_fac : 1 / (factor x z m : ℝ) ≤ (2 : ℝ) ^ (2 * V) := by
        let hr := x.1.2.1.2.2.2.1.1
        let p := Storage.read z.1.1 m.1
        let D : ℕ := hr.2 * n
        let N : ℤ := (D : ℤ) + ((hr.1.1 : ℤ) - (hr.1.2 : ℤ)) * ((p.1 : ℤ) - (p.2 : ℤ))
        have hhr_pos : 0 < hr.2 := by
          refine Nat.pos_of_ne_zero fun h0 => ?_
          have : (hQ x : ℝ) = 0 := by
            unfold hQ Engine.RationalWords.decode
            rw [Rat.mkRat_eq_div]
            push_cast
            change (((hr.1.1 : ℤ) - (hr.1.2 : ℤ) : ℤ) : ℝ) / (hr.2 : ℝ) = 0
            rw [h0]; simp
          linarith
        have hD_pos : 0 < D := Nat.mul_pos hhr_pos hn0
        have hDR : (0 : ℝ) < D := by exact_mod_cast hD_pos
        have hfac_eq : (factor x z m : ℝ) = (N : ℝ) / (D : ℝ) := by
          unfold factor hQ gridVal Engine.RationalWords.decode
          rw [hfine.grid, Rat.mkRat_eq_div]
          push_cast
          have hd_ne : (hr.2 : ℝ) ≠ 0 := by exact_mod_cast hhr_pos.ne'
          have hn_ne : (n : ℝ) ≠ 0 := hnR.ne'
          change 1 + (((hr.1.1 : ℤ) - (hr.1.2 : ℤ) : ℤ) : ℝ) / (hr.2 : ℝ) *
            (((p.1 : ℝ) - (p.2 : ℝ)) / (n : ℝ)) = _
          push_cast [N, D]
          field_simp
        rw [hfac_eq] at hfac_pos ⊢
        have hN_pos : (0 : ℝ) < (N : ℝ) := (div_pos_iff_of_pos_right hDR).mp hfac_pos
        have hN_int : (1 : ℤ) ≤ N := by
          have : (0 : ℤ) < N := by exact_mod_cast hN_pos
          omega
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_int
        rw [one_div_div]
        have hD_le : (D : ℝ) ≤ (2 : ℝ) ^ (2 * V) := by
          have hnat : hr.2 * n ≤ 2 ^ (2 * V) := by
            calc hr.2 * n ≤ 2 ^ V * 2 ^ V := Nat.mul_le_mul hfit_h.den hnV
              _ = 2 ^ (2 * V) := by rw [← pow_add, two_mul]
          exact_mod_cast hnat
        exact (div_le_self hDR.le hN1).trans hD_le
      have hbase_le : |(decode m.2.1 : ℝ)| ≤ (2 : ℝ) ^ V := fits_decode_abs_le hfit_m.1
      have hinv_base : 1 / (decode m.2.1 : ℝ) ≤ (2 : ℝ) ^ V := fits_decode_inv_le hfit_m.1 hb_pos
      have hinv_a : 1 / (alphaQ x : ℝ) ≤ (2 : ℝ) ^ V := fits_decode_inv_le hfit_a ha_pos
      have hinv_h : 1 / (hQ x : ℝ) ≤ (2 : ℝ) ^ V := fits_decode_inv_le hfit_h hh_pos
      have htau_le : |(tauQ x : ℝ)| ≤ (2 : ℝ) ^ V := fits_decode_abs_le hfit_t
      have hlin_le : |(decode m.2.2.1 : ℝ)| ≤ (2 : ℝ) ^ V := fits_decode_abs_le hfit_m.2.1
      have hpri_le : |(decode m.2.2.2.1 : ℝ)| ≤ (2 : ℝ) ^ V := fits_decode_abs_le hfit_m.2.2.1
      have hmul_le : |(decode m.2.2.2.2 : ℝ)| ≤ (2 : ℝ) ^ V := fits_decode_abs_le hfit_m.2.2.2
      have hmem_le : |(memberF x z m g : ℝ)| ≤ (2 : ℝ) ^ (13 * V) := by
        unfold memberF
        push_cast
        rw [abs_mul]
        have hcoef : |(decode m.2.1 : ℝ) / ((alphaQ x : ℝ) * (hQ x : ℝ))| ≤ (2 : ℝ) ^ (3 * V) := by
          rw [abs_div, abs_mul, abs_of_pos ha_pos, abs_of_pos hh_pos,
            show |(decode m.2.1 : ℝ)| / ((alphaQ x : ℝ) * (hQ x : ℝ)) =
              |(decode m.2.1 : ℝ)| * (1 / (alphaQ x : ℝ)) * (1 / (hQ x : ℝ)) by ring]
          calc |(decode m.2.1 : ℝ)| * (1 / (alphaQ x : ℝ)) * (1 / (hQ x : ℝ))
              ≤ (2 : ℝ) ^ V * (2 : ℝ) ^ V * (2 : ℝ) ^ V := by
                have h1 := mul_le_mul hbase_le hinv_a (by positivity) (by positivity)
                exact mul_le_mul h1 hinv_h (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (3 * V) := by rw [← pow_add, ← pow_add]; congr 1; omega
        have ht1 : |(tauQ x : ℝ) * (g : ℝ)| ≤ (2 : ℝ) ^ (4 * V) := by
          rw [abs_mul]
          calc |(tauQ x : ℝ)| * |(g : ℝ)| ≤ (2 : ℝ) ^ V * (2 : ℝ) ^ (V + 2) :=
                mul_le_mul htau_le hg_le (abs_nonneg _) (by positivity)
            _ = (2 : ℝ) ^ (2 * V + 2) := by rw [← pow_add]; congr 1; omega
            _ ≤ (2 : ℝ) ^ (4 * V) := pow_le_pow_right₀ one_le_two (by omega)
        have ht3 : |(decode m.2.2.2.2 : ℝ) / ((decode m.2.1 : ℝ) * (factor x z m : ℝ))| ≤
            (2 : ℝ) ^ (4 * V) := by
          rw [abs_div, abs_mul, abs_of_pos hb_pos, abs_of_pos hfac_pos,
            show |(decode m.2.2.2.2 : ℝ)| / ((decode m.2.1 : ℝ) * (factor x z m : ℝ)) =
              |(decode m.2.2.2.2 : ℝ)| * (1 / (decode m.2.1 : ℝ)) * (1 / (factor x z m : ℝ)) by ring]
          calc |(decode m.2.2.2.2 : ℝ)| * (1 / (decode m.2.1 : ℝ)) * (1 / (factor x z m : ℝ))
              ≤ (2 : ℝ) ^ V * (2 : ℝ) ^ V * (2 : ℝ) ^ (2 * V) := by
                have h1 := mul_le_mul hmul_le hinv_base (by positivity) (by positivity)
                exact mul_le_mul h1 hinv_fac (by positivity) (by positivity)
            _ = (2 : ℝ) ^ (4 * V) := by rw [← pow_add, ← pow_add]; congr 1; omega
        have hinner : |(tauQ x : ℝ) * (g : ℝ) + (decode m.2.2.1 : ℝ) -
            (decode m.2.2.2.2 : ℝ) / ((decode m.2.1 : ℝ) * (factor x z m : ℝ)) -
            (decode m.2.2.2.1 : ℝ)| ≤ 4 * (2 : ℝ) ^ (4 * V) := by
          have h4V : (2 : ℝ) ^ V ≤ (2 : ℝ) ^ (4 * V) := pow_le_pow_right₀ one_le_two (by omega)
          have htri := abs_sub_le ((tauQ x : ℝ) * (g : ℝ) + (decode m.2.2.1 : ℝ) -
            (decode m.2.2.2.2 : ℝ) / ((decode m.2.1 : ℝ) * (factor x z m : ℝ))) 0 (decode m.2.2.2.1 : ℝ)
          have htri2 := abs_sub_le ((tauQ x : ℝ) * (g : ℝ) + (decode m.2.2.1 : ℝ)) 0
            ((decode m.2.2.2.2 : ℝ) / ((decode m.2.1 : ℝ) * (factor x z m : ℝ)))
          have htri3 := abs_add_le ((tauQ x : ℝ) * (g : ℝ)) (decode m.2.2.1 : ℝ)
          simp only [sub_zero, zero_sub, abs_neg] at htri htri2
          linarith
        calc |(decode m.2.1 : ℝ) / ((alphaQ x : ℝ) * (hQ x : ℝ))| *
              |(tauQ x : ℝ) * (g : ℝ) + (decode m.2.2.1 : ℝ) -
                (decode m.2.2.2.2 : ℝ) / ((decode m.2.1 : ℝ) * (factor x z m : ℝ)) -
                (decode m.2.2.2.1 : ℝ)|
            ≤ (2 : ℝ) ^ (3 * V) * (4 * (2 : ℝ) ^ (4 * V)) :=
              mul_le_mul hcoef hinner (abs_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ (7 * V + 2) := by
              rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num,
                show (2 : ℝ) ^ (3 * V) * ((2 : ℝ) ^ 2 * (2 : ℝ) ^ (4 * V)) =
                  (2 : ℝ) ^ (3 * V) * (2 : ℝ) ^ (4 * V) * (2 : ℝ) ^ 2 by ring,
                ← pow_add, ← pow_add]
              congr 1; omega
          _ ≤ (2 : ℝ) ^ (13 * V) := pow_le_pow_right₀ one_le_two (by omega)
      have htri := abs_sub_le
        (FixedGrid.value n (SignedRatio.convert x.2.n (encode (memberF x z m g))))
        (memberF x z m g : ℝ) 0
      simp only [sub_zero] at htri
      have hpow14 : (2 : ℝ) ^ (13 * V) + 1 ≤ (2 : ℝ) ^ (14 * V) := by
        have h13 : (1 : ℝ) ≤ (2 : ℝ) ^ (13 * V) := one_le_pow₀ one_le_two
        have hmul2 : (2 : ℝ) ^ (13 * V) * 2 ≤ (2 : ℝ) ^ (14 * V) := by
          rw [← pow_succ]
          exact pow_le_pow_right₀ one_le_two (by omega)
        linarith
      change |FixedGrid.value n (SignedRatio.convert x.2.n (encode (memberF x z m g)))| ≤
        (2 : ℝ) ^ (14 * V)
      linarith

end BlockFlow.Word.Program.RefineRegion.ResBound
