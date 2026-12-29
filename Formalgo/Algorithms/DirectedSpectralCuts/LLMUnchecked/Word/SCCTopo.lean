import Formalgo.Algorithms.DirectedSpectralCuts.LLMUnchecked.Word.FlatCSR

set_option linter.all false

/-!
# Linear-Time Kosaraju SCC + Topological Order (`DirectedSpectral/SCCTopo.lean`)

Compiled `O(n + m + 1)` small-word `VerifiedRegion` computing Kosaraju SCCs, topological order,
and intra-SCC arc mask (`sccTopo`, `sccTopoRegion`, `sccTopo_spec`, `scc_topological_order`,
`scc_mutually_reachable_iff`).
-/

set_option autoImplicit false
set_option synthInstance.maxSize 65536
set_option maxRecDepth 8192

namespace BlockFlow.Word.DirectedSpectral

open Engine MachineKit.Control MachineKit.Control.Layout
open Formalgo Formalgo.Lib.IR
open BlockFlow
open BlockFlow.Word.Applications.Multi

/-! ## 1. Kosaraju Pass 1: Iterative DFS Post-Order (`dfsPass1`, `dfsPass1Region`) -/

/-- Iterative DFS Pass 1 state:
`((rem, n, scanV, top, ordLen), (fwdOff, fwdAdj, heads, vis, curPtr, stk, order))`. -/
private abbrev Dfs1State :=
  (ℕ × ℕ × ℕ × ℕ × ℕ) ×
    (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

private def dfs1Rem (s : Dfs1State) : ℕ := s.1.1

private def dfs1Flag (s : Dfs1State) : ℕ :=
  if s.1.2.2.2.1 = 0 ∧ s.1.2.1 ≤ s.1.2.2.1 then 1 else 0

private def dfs1Step (s : Dfs1State) : Dfs1State :=
  let rem := s.1.1
  let n := s.1.2.1
  let scanV := s.1.2.2.1
  let top := s.1.2.2.2.1
  let ordLen := s.1.2.2.2.2
  let fwdOff := s.2.1
  let fwdAdj := s.2.2.1
  let heads := s.2.2.2.1
  let vis := s.2.2.2.2.1
  let curPtr := s.2.2.2.2.2.1
  let stk := s.2.2.2.2.2.2.1
  let order := s.2.2.2.2.2.2.2
  if 0 < top then
    let u := stk.getD (top - 1) 0
    let p := curPtr.getD u 0
    let pEnd := fwdOff.getD (u + 1) 0
    if p < pEnd then
      let e := fwdAdj.getD p 0
      let w := heads.getD e 0
      if vis.getD w 0 = 0 then
        ((rem - 1, n, scanV, top + 1, ordLen),
         (fwdOff, fwdAdj, heads, vis.set w 1, curPtr.set u (p + 1), stk.set top w, order))
      else
        ((rem - 1, n, scanV, top, ordLen),
         (fwdOff, fwdAdj, heads, vis, curPtr.set u (p + 1), stk, order))
    else
      ((rem - 1, n, scanV, top - 1, ordLen + 1),
       (fwdOff, fwdAdj, heads, vis, curPtr, stk, order.set ordLen u))
  else if scanV < n then
    if vis.getD scanV 0 = 0 then
      ((rem - 1, n, scanV + 1, 1, ordLen),
       (fwdOff, fwdAdj, heads, vis.set scanV 1, curPtr, stk.set 0 scanV, order))
    else
      ((rem - 1, n, scanV + 1, 0, ordLen),
       (fwdOff, fwdAdj, heads, vis, curPtr, stk, order))
  else
    ((rem - 1, n, scanV, top, ordLen),
     (fwdOff, fwdAdj, heads, vis, curPtr, stk, order))

private noncomputable def dfs1StepRegion : VerifiedRegion dfs1Step :=
  verified_action(dfs1Step)

private noncomputable def dfs1Probe : CheckedProbe (Countdown.more dfs1Rem dfs1Flag) :=
  compile_checked_probe(Countdown.more dfs1Rem dfs1Flag)

private def dfs1Bound :
    IterationBound (Kernel.call dfs1Step dfs1StepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK m s.1.2.1 ∧
      SizeOK (m + k) s.1.2.2.1 ∧ SizeOK (m + k) s.1.2.2.2.1 ∧ SizeOK (m + k) s.1.2.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧
      SizeOK (m + k) s.2.2.2.2.1 ∧ SizeOK (m + k) s.2.2.2.2.2.1 ∧
      SizeOK (m + k) s.2.2.2.2.2.2.1 ∧ SizeOK (m + k) s.2.2.2.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    obtain ⟨h22221, h22222⟩ := SizeOK.pair_iff.mp h2222
    obtain ⟨h222221, h222222⟩ := SizeOK.pair_iff.mp h22222
    obtain ⟨h2222221, h2222222⟩ := SizeOK.pair_iff.mp h222222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121, h1221.widen (by omega), h12221.widen (by omega),
      h12222.widen (by omega), h21, h221, h2221, h22221.widen (by omega),
      h222221.widen (by omega), h2222221.widen (by omega), h2222222.widen (by omega)⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hn, hsc, htop, hord, hoff, hadj, hhd, Hvis, hcur, hstk, hordL⟩ := hst
    have hrv := SizeOK.nat_iff.mp hrem
    have hscv := SizeOK.nat_iff.mp hsc
    have htopv := SizeOK.nat_iff.mp htop
    have hordv := SizeOK.nat_iff.mp hord
    unfold dfs1Step; dsimp only
    split_ifs <;> dsimp only
    · have hpv := sizeOK_getD_lt hcur (by omega) (s.2.2.2.2.2.2.1.getD (s.1.2.2.2.1 - 1) 0)
      have hwv := sizeOK_getD_lt hhd hm (s.2.2.1.getD
        (s.2.2.2.2.2.1.getD (s.2.2.2.2.2.2.1.getD (s.1.2.2.2.1 - 1) 0) 0) 0)
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hn,
        hsc.widen (by omega), SizeOK.nat_iff.mpr (by omega),
        hord.widen (by omega), hoff, hadj, hhd,
        SizeOK.rowSet (Hvis.widen (by omega)) (SizeOK.nat_iff.mpr (by omega)),
        SizeOK.rowSet (hcur.widen (by omega)) (SizeOK.nat_iff.mpr (by omega)),
        SizeOK.rowSet (hstk.widen (by omega)) (SizeOK.nat_iff.mpr (by omega)),
        hordL.widen (by omega)⟩
    · have hpv := sizeOK_getD_lt hcur (by omega) (s.2.2.2.2.2.2.1.getD (s.1.2.2.2.1 - 1) 0)
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hn,
        hsc.widen (by omega), htop.widen (by omega), hord.widen (by omega),
        hoff, hadj, hhd, Hvis.widen (by omega),
        SizeOK.rowSet (hcur.widen (by omega)) (SizeOK.nat_iff.mpr (by omega)),
        hstk.widen (by omega), hordL.widen (by omega)⟩
    · have huv := sizeOK_getD_lt hstk (by omega) (s.1.2.2.2.1 - 1)
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hn,
        hsc.widen (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hoff, hadj, hhd,
        Hvis.widen (by omega), hcur.widen (by omega), hstk.widen (by omega),
        SizeOK.rowSet (hordL.widen (by omega)) (SizeOK.nat_iff.mpr (by omega))⟩
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hn,
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        hord.widen (by omega), hoff, hadj, hhd,
        SizeOK.rowSet (Hvis.widen (by omega)) (SizeOK.nat_iff.mpr (by omega)),
        hcur.widen (by omega),
        SizeOK.rowSet (hstk.widen (by omega)) (SizeOK.nat_iff.mpr (by omega)),
        hordL.widen (by omega)⟩
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hn,
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        hord.widen (by omega), hoff, hadj, hhd,
        Hvis.widen (by omega), hcur.widen (by omega), hstk.widen (by omega),
        hordL.widen (by omega)⟩
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hn,
        hsc.widen (by omega), htop.widen (by omega), hord.widen (by omega),
        hoff, hadj, hhd, Hvis.widen (by omega), hcur.widen (by omega),
        hstk.widen (by omega), hordL.widen (by omega)⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hn, hsc, htop, hord, hoff, hadj, hhd, Hvis, hcur, hstk, hordL⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hn.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hsc.widen (by omega),
          SizeOK.pair_iff.mpr ⟨htop.widen (by omega), hord.widen (by omega)⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hoff.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hadj.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hhd.widen (by omega),
          SizeOK.pair_iff.mpr ⟨Hvis.widen (by omega),
           SizeOK.pair_iff.mpr ⟨hcur.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hstk.widen (by omega), hordL.widen (by omega)⟩⟩⟩⟩⟩⟩⟩

private instance : Growth dfs1Rem := by unfold dfs1Rem; infer_instance

private noncomputable def dfs1LoopRegion :
    VerifiedRegion (Countdown.output dfs1Rem dfs1Flag dfs1Step) :=
  VerifiedRegion.countdown dfs1Rem dfs1Flag dfs1Step dfs1StepRegion dfs1Probe
    (fun s _ => by unfold dfs1Rem dfs1Step; dsimp only; split_ifs <;> rfl) dfs1Bound

private theorem dfs1LoopRegion_cost (s : Dfs1State) :
    dfs1LoopRegion.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one dfs1Flag dfs1Step s.1.1 s

/-- Kosaraju Pass 1 input: `((n, m), (fwdOff, fwdAdj, heads))`. -/
abbrev Dfs1In := (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ)

/-- Run iterative DFS post-order on forward CSR `(fwdOff, fwdAdj, heads)`. Returns `order`. -/
def dfsPass1 (x : Dfs1In) : List ℕ :=
  let n := x.1.1
  let m := x.1.2
  let fwdOff := x.2.1
  let fwdAdj := x.2.2.1
  let heads := x.2.2.2
  (Countdown.output dfs1Rem dfs1Flag dfs1Step
    ((2 * n + m, n, 0, 0, 0),
     (fwdOff, fwdAdj, heads, List.replicate n 0, fwdOff,
      List.replicate n 0, List.replicate n 0))).2.2.2.2.2.2.2

/-- Compiled `O(n + m + 1)` region computing `dfsPass1`. -/
noncomputable def dfsPass1Region : VerifiedRegion dfsPass1 :=
  (verified_moving_action (fun x : Dfs1In => (x.2.1, (x.1, (x.2.2.1, x.2.2.2)))))
    |>.thenDo (copyNatListRegion.first ((ℕ × ℕ) × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × ((ℕ × ℕ) × (List ℕ × List ℕ)) => (z.2.1.1, z)))
    |>.thenDo (zerosRegion.first ((List ℕ × List ℕ) × ((ℕ × ℕ) × (List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × ((List ℕ × List ℕ) × ((ℕ × ℕ) × (List ℕ × List ℕ))) =>
        (z.2.2.1.1, (z.1, z.2))))
    |>.thenDo (zerosRegion.first
      (List ℕ × ((List ℕ × List ℕ) × ((ℕ × ℕ) × (List ℕ × List ℕ)))))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (List ℕ × ((List ℕ × List ℕ) × ((ℕ × ℕ) × (List ℕ × List ℕ)))) =>
        (z.2.2.2.1.1, (z.1, z.2))))
    |>.thenDo (zerosRegion.first
      (List ℕ × (List ℕ × ((List ℕ × List ℕ) × ((ℕ × ℕ) × (List ℕ × List ℕ))))))
    |>.thenDo (verified_moving_action
      (fun z : List ℕ × (List ℕ × (List ℕ × ((List ℕ × List ℕ) × ((ℕ × ℕ) × (List ℕ × List ℕ))))) =>
        let n := z.2.2.2.2.1.1
        let m := z.2.2.2.2.1.2
        (((2 * n + m, n, 0, 0, 0),
          (z.2.2.2.1.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2,
           z.2.2.1, z.2.2.2.1.2, z.2.1, z.1)) : Dfs1State)))
    |>.thenDo dfs1LoopRegion
    |>.thenDo (verified_moving_action (fun s : Dfs1State => s.2.2.2.2.2.2.2))
    |>.congr (fun _ => rfl)

theorem dfsPass1Region_cost (x : Dfs1In) :
    dfsPass1Region.plan.cost x ≤ 25 * x.1.1 + 4 * x.1.2 + 7 * x.2.1.length + 35 := by
  dsimp only [dfsPass1Region]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, copyNatListRegion_cost, zerosRegion_cost]
  have h1 := dfs1LoopRegion_cost
    ((2 * x.1.1 + x.1.2, x.1.1, 0, 0, 0),
     (x.2.1, x.2.2.1, x.2.2.2, List.replicate x.1.1 0, x.2.1, List.replicate x.1.1 0,
      List.replicate x.1.1 0))
  dsimp only at h1 ⊢
  omega

/-- Ghost-timestamp DFS post-order specification (sufficient for Kosaraju's theorem). -/
structure Dfs1Spec {n m : ℕ} (G : Digraph n m) (order : List ℕ) : Prop where
  order_len : order.length = n
  order_lt : ∀ i < n, order.getD i 0 < n
  order_inj : ∀ i1 i2, i1 < n → i2 < n → order.getD i1 0 = order.getD i2 0 → i1 = i2
  exists_times : ∃ (disc fin : Fin n → ℕ),
    (∀ v : Fin n, disc v < fin v) ∧
    (∀ i1 i2, (h1 : i1 < n) → (h2 : i2 < n) → i1 < i2 →
      fin ⟨order.getD i1 0, order_lt i1 h1⟩ < fin ⟨order.getD i2 0, order_lt i2 h2⟩) ∧
    (∀ x y : Fin n,
      fin x < disc y ∨ fin y < disc x ∨
      (disc x ≤ disc y ∧ fin y ≤ fin x) ∨ (disc y ≤ disc x ∧ fin x ≤ fin y)) ∧
    (∀ x y : Fin n, disc x ≤ disc y → fin y ≤ fin x → Reachable G x y) ∧
    (∀ e : Fin m,
      fin (G.head e) ≤ fin (G.tail e) ∨
      (disc (G.head e) < disc (G.tail e) ∧ fin (G.tail e) < fin (G.head e)))

theorem dfsPass1_spec {n m : ℕ} (G : Digraph n m) (fwdOff fwdAdj heads : List ℕ)
    (hcsr : CSRSpec G.tail fwdOff fwdAdj)
    (hhead : ∀ e : Fin m, heads.getD e.val 0 = (G.head e).val) :
    Dfs1Spec G (dfsPass1 ((n, m), (fwdOff, fwdAdj, heads))) := by
  have hsum_deg : ∑ u : Fin n, (fwdOff.getD (u.val + 1) 0 - fwdOff.getD u.val 0) = m := by
    have h1 : ∑ u : Fin n, (fwdOff.getD (u.val + 1) 0 - fwdOff.getD u.val 0) =
        ∑ u : Fin n, (Finset.univ.filter fun e : Fin m => G.tail e = u).card :=
      Finset.sum_congr rfl fun u _ => hcsr.off_deg u
    rw [h1, ← Finset.card_biUnion]
    · have : (Finset.univ.biUnion fun u : Fin n =>
          Finset.univ.filter fun e : Fin m => G.tail e = u) = Finset.univ := by
        ext e; simp
      rw [this]; simp
    · intro u1 _ u2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  -- Induction on remaining fuel `rem`, tracking ghost step clock `t` and `(disc, fin)`
  have hinv : ∀ (rem t scanV top ordLen : ℕ) (vis curPtr stk order : List ℕ)
      (disc fin : Fin n → ℕ),
      vis.length = n → curPtr.length = n + 1 → stk.length = n → order.length = n →
      scanV ≤ n → top + ordLen ≤ n →
      (∀ v : Fin n, vis.getD v.val 0 = 0 ∨ vis.getD v.val 0 = 1) →
      (∀ v : Fin n, v.val < scanV → vis.getD v.val 0 = 1) →
      (holt : ∀ i < ordLen, order.getD i 0 < n) →
      (∀ i1 i2, i1 < ordLen → i2 < ordLen → order.getD i1 0 = order.getD i2 0 → i1 = i2) →
      (hslt : ∀ a < top, stk.getD a 0 < n) →
      (∀ a1 a2, a1 < top → a2 < top → stk.getD a1 0 = stk.getD a2 0 → a1 = a2) →
      (∀ a < top, ∀ i < ordLen, stk.getD a 0 ≠ order.getD i 0) →
      (∀ v : Fin n, vis.getD v.val 0 = 1 ↔
        (∃ i < ordLen, order.getD i 0 = v.val) ∨ (∃ a < top, stk.getD a 0 = v.val)) →
      (∀ u : Fin n, fwdOff.getD u.val 0 ≤ curPtr.getD u.val 0 ∧
        curPtr.getD u.val 0 ≤ fwdOff.getD (u.val + 1) 0) →
      (∀ u : Fin n, ∀ p, fwdOff.getD u.val 0 ≤ p → p < curPtr.getD u.val 0 →
        vis.getD (heads.getD (fwdAdj.getD p 0) 0) 0 = 1) →
      (∀ a (ha : a < top), disc ⟨stk.getD a 0, hslt a ha⟩ < t) →
      (∀ a1 a2, (h1 : a1 < top) → (h2 : a2 < top) → a1 < a2 →
        disc ⟨stk.getD a1 0, hslt a1 h1⟩ < disc ⟨stk.getD a2 0, hslt a2 h2⟩ ∧
        Reachable G ⟨stk.getD a1 0, hslt a1 h1⟩ ⟨stk.getD a2 0, hslt a2 h2⟩) →
      (∀ i (hi : i < ordLen), let v : Fin n := ⟨order.getD i 0, holt i hi⟩;
        disc v < fin v ∧ fin v < t) →
      (∀ i1 i2, (h1 : i1 < ordLen) → (h2 : i2 < ordLen) → i1 < i2 →
        fin ⟨order.getD i1 0, holt i1 h1⟩ < fin ⟨order.getD i2 0, holt i2 h2⟩) →
      (∀ i1 i2, (h1 : i1 < ordLen) → (h2 : i2 < ordLen) →
        let x : Fin n := ⟨order.getD i1 0, holt i1 h1⟩
        let y : Fin n := ⟨order.getD i2 0, holt i2 h2⟩
        (fin x < disc y ∨ fin y < disc x ∨
          (disc x ≤ disc y ∧ fin y ≤ fin x) ∨ (disc y ≤ disc x ∧ fin x ≤ fin y)) ∧
        (disc x ≤ disc y → fin y ≤ fin x → Reachable G x y)) →
      (∀ a (ha : a < top), ∀ i (hi : i < ordLen),
        let s : Fin n := ⟨stk.getD a 0, hslt a ha⟩
        let x : Fin n := ⟨order.getD i 0, holt i hi⟩
        (fin x < disc s ∨ disc s < disc x) ∧
        (disc s < disc x → Reachable G s x)) →
      (∀ i < ordLen, ∀ e : Fin m, (G.tail e).val = order.getD i 0 →
        let u := G.tail e; let w := G.head e
        (∃ j < ordLen, order.getD j 0 = w.val ∧
          (fin w ≤ fin u ∨ (disc w < disc u ∧ fin u < fin w))) ∨
        (∃ b < top, stk.getD b 0 = w.val ∧ disc w < disc u)) →
      2 * n + m ≤ scanV + ordLen +
        (∑ u : Fin n, (curPtr.getD u.val 0 - fwdOff.getD u.val 0)) + rem →
      let finSt := Countdown.run dfs1Flag dfs1Step rem
        ((rem, n, scanV, top, ordLen), (fwdOff, fwdAdj, heads, vis, curPtr, stk, order))
      Dfs1Spec G finSt.2.2.2.2.2.2.2 := by
    intro rem
    induction rem with
    | zero =>
      intro t scanV top ordLen vis curPtr stk order disc fin hvl hcl hsl hol hsc hto h01 hscv
        holt hoinj hslt hsinj hdisj hvis hcur hscan hsd_t hs_ord hfd hf_ord hnest hsf hedge hpot
      have hcur_sum : ∑ u : Fin n, (curPtr.getD u.val 0 - fwdOff.getD u.val 0) ≤ m := by
        calc ∑ u : Fin n, (curPtr.getD u.val 0 - fwdOff.getD u.val 0)
            ≤ ∑ u : Fin n, (fwdOff.getD (u.val + 1) 0 - fwdOff.getD u.val 0) :=
              Finset.sum_le_sum fun u _ => by have := hcur u; omega
          _ = m := hsum_deg
      have hord_eq : ordLen = n := by omega
      have htop_eq : top = 0 := by omega
      subst ordLen; subst top
      simp only [Countdown.run]
      refine ⟨hol, holt, hoinj, disc, fin, ?_, hf_ord, ?_, ?_, ?_⟩
      · intro v
        have hv_surj : ∃ i < n, order.getD i 0 = v.val := by
          have := (hvis v).mp (hscv v (by omega))
          rcases this with h | ⟨a, ha, _⟩; · exact h
          · omega
        obtain ⟨i, hi, hEq⟩ := hv_surj
        have hv_eq : (⟨order.getD i 0, holt i hi⟩ : Fin n) = v := Fin.ext hEq
        rw [← hv_eq]; exact (hfd i hi).1
      · intro x y
        have hx := (hvis x).mp (hscv x (by omega))
        have hy := (hvis y).mp (hscv y (by omega))
        rcases hx with ⟨i1, h1, he1⟩ | ⟨_, ha, _⟩; swap; omega
        rcases hy with ⟨i2, h2, he2⟩ | ⟨_, ha, _⟩; swap; omega
        have hx_eq : (⟨order.getD i1 0, holt i1 h1⟩ : Fin n) = x := Fin.ext he1
        have hy_eq : (⟨order.getD i2 0, holt i2 h2⟩ : Fin n) = y := Fin.ext he2
        rw [← hx_eq, ← hy_eq]; exact (hnest i1 i2 h1 h2).1
      · intro x y hd hf
        have hx := (hvis x).mp (hscv x (by omega))
        have hy := (hvis y).mp (hscv y (by omega))
        rcases hx with ⟨i1, h1, he1⟩ | ⟨_, ha, _⟩; swap; omega
        rcases hy with ⟨i2, h2, he2⟩ | ⟨_, ha, _⟩; swap; omega
        have hx_eq : (⟨order.getD i1 0, holt i1 h1⟩ : Fin n) = x := Fin.ext he1
        have hy_eq : (⟨order.getD i2 0, holt i2 h2⟩ : Fin n) = y := Fin.ext he2
        rw [← hx_eq, ← hy_eq] at hd hf ⊢
        exact (hnest i1 i2 h1 h2).2 hd hf
      · intro e
        have ht := (hvis (G.tail e)).mp (hscv (G.tail e) (by omega))
        rcases ht with ⟨i, hi, heq⟩ | ⟨_, ha, _⟩; swap; omega
        rcases hedge i hi e heq.symm with ⟨_, _, _, hr⟩ | ⟨_, hb, _⟩
        · exact hr
        · omega
    | succ rem ih =>
      intro t scanV top ordLen vis curPtr stk order disc fin hvl hcl hsl hol hsc hto h01 hscv
        holt hoinj hslt hsinj hdisj hvis hcur hscan hsd_t hs_ord hfd hf_ord hnest hsf hedge hpot
      rw [Countdown.run]
      by_cases hdone : top = 0 ∧ n ≤ scanV
      · -- Halted early!
        have hfl : dfs1Flag ((rem + 1, n, scanV, top, ordLen),
            (fwdOff, fwdAdj, heads, vis, curPtr, stk, order)) ≠ 0 := by
          unfold dfs1Flag; dsimp only; rw [if_pos hdone]; decide
        rw [if_neg hfl]
        have htop_eq : top = 0 := hdone.1
        have hsc_eq : scanV = n := by omega
        subst top; subst scanV
        have hord_eq : ordLen = n := by
          have hall : ∀ v : Fin n, ∃ i < ordLen, order.getD i 0 = v.val := fun v => by
            rcases (hvis v).mp (hscv v v.isLt) with h | ⟨_, ha, _⟩
            · exact h
            · omega
          have hcard : n ≤ ordLen := by
            let f : Fin n → Fin ordLen := fun v => ⟨Classical.choose (hall v), (Classical.choose_spec (hall v)).1⟩
            have hinj : Function.Injective f := fun v1 v2 hEq => by
              have h1 := (Classical.choose_spec (hall v1)).2
              have h2 := (Classical.choose_spec (hall v2)).2
              have hval : (f v1).val = (f v2).val := congrArg Fin.val hEq
              exact Fin.ext (h1.symm.trans (by dsimp only [f] at hval; rw [hval]; exact h2))
            simpa using Fintype.card_le_of_injective f hinj
          omega
        subst ordLen
        refine ⟨hol, holt, hoinj, disc, fin, ?_, hf_ord, ?_, ?_, ?_⟩
        · intro v
          rcases (hvis v).mp (hscv v v.isLt) with ⟨i, hi, hEq⟩ | ⟨_, ha, _⟩; swap; omega
          have hv_eq : (⟨order.getD i 0, holt i hi⟩ : Fin n) = v := Fin.ext hEq
          rw [← hv_eq]; exact (hfd i hi).1
        · intro x y
          rcases (hvis x).mp (hscv x x.isLt) with ⟨i1, h1, he1⟩ | ⟨_, ha, _⟩; swap; omega
          rcases (hvis y).mp (hscv y y.isLt) with ⟨i2, h2, he2⟩ | ⟨_, ha, _⟩; swap; omega
          have hx_eq : (⟨order.getD i1 0, holt i1 h1⟩ : Fin n) = x := Fin.ext he1
          have hy_eq : (⟨order.getD i2 0, holt i2 h2⟩ : Fin n) = y := Fin.ext he2
          rw [← hx_eq, ← hy_eq]; exact (hnest i1 i2 h1 h2).1
        · intro x y hd hf
          rcases (hvis x).mp (hscv x x.isLt) with ⟨i1, h1, he1⟩ | ⟨_, ha, _⟩; swap; omega
          rcases (hvis y).mp (hscv y y.isLt) with ⟨i2, h2, he2⟩ | ⟨_, ha, _⟩; swap; omega
          have hx_eq : (⟨order.getD i1 0, holt i1 h1⟩ : Fin n) = x := Fin.ext he1
          have hy_eq : (⟨order.getD i2 0, holt i2 h2⟩ : Fin n) = y := Fin.ext he2
          rw [← hx_eq, ← hy_eq] at hd hf ⊢
          exact (hnest i1 i2 h1 h2).2 hd hf
        · intro e
          rcases (hvis (G.tail e)).mp (hscv (G.tail e) (G.tail e).isLt) with ⟨i, hi, heq⟩ | ⟨_, ha, _⟩
          · rcases hedge i hi e heq.symm with ⟨_, _, _, hr⟩ | ⟨_, hb, _⟩
            · exact hr
            · omega
          · omega
      · -- Active step
        have hfl : dfs1Flag ((rem + 1, n, scanV, top, ordLen),
            (fwdOff, fwdAdj, heads, vis, curPtr, stk, order)) = 0 := by
          unfold dfs1Flag; dsimp only; rw [if_neg hdone]
        rw [if_pos hfl]
        unfold dfs1Step; dsimp only
        by_cases htop_pos : 0 < top
        · rw [if_pos htop_pos]
          set u : Fin n := ⟨stk.getD (top - 1) 0, hslt (top - 1) (by omega)⟩
          have hu_eq : stk.getD (top - 1) 0 = u.val := rfl
          set p := curPtr.getD u.val 0
          have hp_b := hcur u
          by_cases hcp : p < fwdOff.getD (u.val + 1) 0
          · rw [if_pos hcp]
            obtain ⟨he_lt, he_tail⟩ := hcsr.adj_src u p hp_b.1 hcp
            set e : Fin m := ⟨fwdAdj.getD p 0, he_lt⟩
            set w : Fin n := G.head e
            have hw_eq : heads.getD e.val 0 = w.val := hhead e
            have hcur_set_sum : ∑ v : Fin n, ((curPtr.set u.val (p + 1)).getD v.val 0 - fwdOff.getD v.val 0) =
                (∑ v : Fin n, (curPtr.getD v.val 0 - fwdOff.getD v.val 0)) + 1 := by
              have hterm : ∀ v : Fin n,
                  (curPtr.set u.val (p + 1)).getD v.val 0 - fwdOff.getD v.val 0 =
                    (curPtr.getD v.val 0 - fwdOff.getD v.val 0) + (if v = u then 1 else 0) := by
                intro v
                by_cases hv : v = u
                · subst hv
                  rw [if_pos rfl, getD_set_self _ _ _ _ (by rw [hcl]; omega)]
                  change p + 1 - fwdOff.getD u.val 0 = (p - fwdOff.getD u.val 0) + 1
                  omega
                · rw [if_neg hv, List.getD_eq_getElem?_getD,
                    List.getElem?_set_ne (fun h => hv (Fin.ext h.symm)),
                    ← List.getD_eq_getElem?_getD]; omega
              simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
            by_cases hvw : vis.getD w.val 0 = 0
            · -- Push unvisited neighbor `w` onto stack, setting `disc' w := t`
              have hvw' : vis.getD (heads.getD e.val 0) 0 = 0 := by rw [hw_eq]; exact hvw
              rw [if_pos hvw']
              have hw_not_ord : ∀ i < ordLen, order.getD i 0 ≠ w.val := fun i hi hEq => by
                have := (hvis w).mpr (Or.inl ⟨i, hi, hEq⟩); omega
              have hw_not_stk : ∀ a < top, stk.getD a 0 ≠ w.val := fun a ha hEq => by
                have := (hvis w).mpr (Or.inr ⟨a, ha, hEq⟩); omega
              have hto_lt : top + ordLen < n := by
                by_contra hge
                have hsum_eq : top + ordLen = n := by omega
                let f : Fin (top + ordLen) → Fin n := fun idx =>
                  if h : idx.val < top then ⟨stk.getD idx.val 0, hslt idx.val h⟩
                  else ⟨order.getD (idx.val - top) 0, holt _ (by omega)⟩
                have hinj : Function.Injective f := fun i1 i2 hEq => by
                  dsimp only [f] at hEq
                  split_ifs at hEq with h1 h2 h2
                  · exact Fin.ext (hsinj i1.val i2.val h1 h2 (congrArg Fin.val hEq))
                  · exact absurd (congrArg Fin.val hEq) (hdisj i1.val h1 (i2.val - top) (by omega))
                  · exact absurd (congrArg Fin.val hEq).symm (hdisj i2.val h2 (i1.val - top) (by omega))
                  · have := hoinj (i1.val - top) (i2.val - top) (by omega) (by omega) (congrArg Fin.val hEq)
                    exact Fin.ext (by omega)
                have hsurj : Function.Surjective f := by
                  have hcard : Fintype.card (Fin (top + ordLen)) = Fintype.card (Fin n) := by
                    simp [hsum_eq]
                  exact (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard⟩ |>.2
                obtain ⟨idx, hidx⟩ := hsurj w
                dsimp only [f] at hidx
                split_ifs at hidx with h1
                · exact hw_not_stk idx.val h1 (congrArg Fin.val hidx)
                · exact hw_not_ord (idx.val - top) (by omega) (congrArg Fin.val hidx)
              have hstk_set : ∀ a < top, (stk.set top w.val).getD a 0 = stk.getD a 0 := fun a ha => by
                rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                  ← List.getD_eq_getElem?_getD]
              let disc' : Fin n → ℕ := fun v => if v = w then t else disc v
              have hdisc'_ne : ∀ v : Fin n, v ≠ w → disc' v = disc v := fun v hv => if_neg hv
              have hreach_to_w : ∀ a (ha : a < top), Reachable G ⟨stk.getD a 0, hslt a ha⟩ w := by
                intro a ha
                by_cases hat : a = top - 1
                · subst hat; exact Reachable.step e he_tail rfl (Reachable.refl w)
                · exact (hs_ord a (top - 1) ha (by omega) (by omega)).2.snoc e he_tail rfl
              refine ih (t + 1) scanV (top + 1) ordLen _ _ _ order disc' fin
                (by simp [hvl]) (by simp [hcl]) (by simp [hsl]) hol hsc (by omega)
                (fun v => by
                  by_cases hv : v = w
                  · subst hv; rw [← hw_eq, getD_set_self _ _ _ _ (by rw [hvl, hw_eq]; exact w.isLt)]
                    right; rfl
                  · rw [getD_set_ne _ _ _ _ _ (by rw [hw_eq]; exact fun h => hv (Fin.ext h.symm))]
                    exact h01 v)
                (fun v hv => by
                  by_cases hvw' : v = w
                  · subst hvw'; rw [← hw_eq, getD_set_self _ _ _ _ (by rw [hvl, hw_eq]; exact w.isLt)]
                  · rw [getD_set_ne _ _ _ _ _ (by rw [hw_eq]; exact fun h => hvw' (Fin.ext h.symm))]
                    exact hscv v hv)
                holt hoinj
                (fun a ha => by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | rfl
                  · rw [hw_eq, hstk_set a ha']; exact hslt a ha'
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hsl]; omega),
                      Option.getD_some, hw_eq]; exact w.isLt)
                (fun a1 a2 h1 h2 hEq => by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1' | rfl
                  · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2' | rfl
                    · rw [hw_eq, hstk_set a1 h1', hstk_set a2 h2'] at hEq
                      exact hsinj a1 a2 h1' h2' hEq
                    · rw [hw_eq, hstk_set a1 h1', getD_set_self _ _ _ _ (by rw [hsl]; omega)] at hEq
                      exact absurd hEq (hw_not_stk a1 h1')
                  · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2' | rfl
                    · rw [hw_eq, hstk_set a2 h2', getD_set_self _ _ _ _ (by rw [hsl]; omega)] at hEq
                      exact absurd hEq.symm (hw_not_stk a2 h2')
                    · rfl)
                (fun a ha i hi => by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | rfl
                  · rw [hw_eq, hstk_set a ha']; exact hdisj a ha' i hi
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hsl]; omega),
                      Option.getD_some, hw_eq]; exact (hw_not_ord i hi).symm)
                (fun v => by
                  by_cases hv : v = w
                  · subst hv
                    rw [← hw_eq, getD_set_self _ _ _ _ (by rw [hvl, hw_eq]; exact w.isLt)]
                    exact ⟨fun _ => Or.inr ⟨top, Nat.lt_succ_self top, by
                      rw [getD_set_self _ _ _ _ (by rw [hsl]; omega)]⟩, fun _ => rfl⟩
                  · have hne : heads.getD e.val 0 ≠ v.val := by
                      rw [hw_eq]; exact fun h => hv (Fin.ext h.symm)
                    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
                      ← List.getD_eq_getElem?_getD, hvis v]
                    constructor
                    · rintro (h | ⟨a, ha, hEq⟩)
                      · exact Or.inl h
                      · exact Or.inr ⟨a, Nat.lt_succ_of_lt ha, by rw [hw_eq, hstk_set a ha]; exact hEq⟩
                    · rintro (h | ⟨a, ha, hEq⟩)
                      · exact Or.inl h
                      · rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | rfl
                        · exact Or.inr ⟨a, ha', by rw [hw_eq, hstk_set a ha'] at hEq; exact hEq⟩
                        · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hsl]; omega),
                            Option.getD_some] at hEq
                          exact absurd hEq hne)
                (fun v => by
                  by_cases hv : v = u
                  · subst hv; rw [getD_set_self _ _ _ _ (by rw [hcl]; omega)]; omega
                  · rw [getD_set_ne _ _ _ _ _ (fun h => hv (Fin.ext h.symm))]; exact hcur v)
                (fun v q hq1 hq2 => by
                  by_cases hv : v = u
                  · subst hv
                    rw [getD_set_self _ _ _ _ (by rw [hcl]; omega)] at hq2
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hq2 with hq2' | rfl
                    · have h := hscan u q hq1 hq2'
                      by_cases heqv : heads.getD e.val 0 = heads.getD (fwdAdj.getD q 0) 0
                      · rw [← heqv, List.getD_eq_getElem?_getD,
                          List.getElem?_set_self (by rw [hvl, hw_eq]; exact w.isLt), Option.getD_some]
                      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne heqv,
                          ← List.getD_eq_getElem?_getD]; exact h
                    · rw [List.getD_eq_getElem?_getD,
                        List.getElem?_set_self (by rw [hvl, hw_eq]; exact w.isLt), Option.getD_some]
                  · rw [List.getD_eq_getElem?_getD,
                      List.getElem?_set_ne (fun h => hv (Fin.ext h.symm)),
                      ← List.getD_eq_getElem?_getD] at hq2
                    have h := hscan v q hq1 hq2
                    by_cases heqv : heads.getD e.val 0 = heads.getD (fwdAdj.getD q 0) 0
                    · rw [← heqv, List.getD_eq_getElem?_getD,
                        List.getElem?_set_self (by rw [hvl, hw_eq]; exact w.isLt), Option.getD_some]
                    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne heqv,
                        ← List.getD_eq_getElem?_getD]; exact h)
                (fun a ha => by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | hEq
                  · have hne_w : (⟨stk.getD a 0, hslt a ha'⟩ : Fin n) ≠ w :=
                      fun h => hw_not_stk a ha' (congrArg Fin.val h)
                    have h1 : ∀ hlt, (⟨(stk.set top (heads.getD e.val 0)).getD a 0, hlt⟩ : Fin n) =
                        ⟨stk.getD a 0, hslt a ha'⟩ := fun _ =>
                      Fin.ext (by dsimp only; rw [hw_eq, hstk_set a ha'])
                    rw [h1, hdisc'_ne _ hne_w]; have := hsd_t a ha'; omega
                  · subst a
                    have h1 : ∀ hlt, (⟨(stk.set top (heads.getD e.val 0)).getD top 0, hlt⟩ : Fin n) = w :=
                      fun _ => Fin.ext (by dsimp only; rw [getD_set_self _ _ _ _ (by rw [hsl]; omega), hw_eq])
                    rw [h1]; dsimp only [disc']; rw [if_pos rfl]; omega)
                (fun a1 a2 h1 h2 hlt => by
                  have h1' : a1 < top := by omega
                  have ha1_eq : ∀ hlt1, (⟨(stk.set top (heads.getD e.val 0)).getD a1 0, hlt1⟩ : Fin n) =
                      ⟨stk.getD a1 0, hslt a1 h1'⟩ := fun _ =>
                    Fin.ext (by dsimp only; rw [hw_eq, hstk_set a1 h1'])
                  have ha1_ne : (⟨stk.getD a1 0, hslt a1 h1'⟩ : Fin n) ≠ w :=
                    fun h => hw_not_stk a1 h1' (congrArg Fin.val h)
                  rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2' | hEq
                  · have ha2_eq : ∀ hlt2, (⟨(stk.set top (heads.getD e.val 0)).getD a2 0, hlt2⟩ : Fin n) =
                        ⟨stk.getD a2 0, hslt a2 h2'⟩ := fun _ =>
                      Fin.ext (by dsimp only; rw [hw_eq, hstk_set a2 h2'])
                    have ha2_ne : (⟨stk.getD a2 0, hslt a2 h2'⟩ : Fin n) ≠ w :=
                      fun h => hw_not_stk a2 h2' (congrArg Fin.val h)
                    rw [ha1_eq, ha2_eq, hdisc'_ne _ ha1_ne, hdisc'_ne _ ha2_ne]
                    exact hs_ord a1 a2 h1' h2' hlt
                  · subst a2
                    have ha2_eq : ∀ hlt2, (⟨(stk.set top (heads.getD e.val 0)).getD top 0, hlt2⟩ : Fin n) = w :=
                      fun _ => Fin.ext (by dsimp only; rw [getD_set_self _ _ _ _ (by rw [hsl]; omega), hw_eq])
                    rw [ha1_eq, ha2_eq, hdisc'_ne _ ha1_ne]
                    dsimp only [disc']; rw [if_pos rfl]
                    exact ⟨hsd_t a1 h1', hreach_to_w a1 h1'⟩)
                (fun i hi => by
                  have hne : (⟨order.getD i 0, holt i hi⟩ : Fin n) ≠ w :=
                    fun h => hw_not_ord i hi (congrArg Fin.val h)
                  dsimp only; rw [hdisc'_ne _ hne]
                  have := hfd i hi; omega)
                hf_ord
                (fun i1 i2 h1 h2 => by
                  have hne1 : (⟨order.getD i1 0, holt i1 h1⟩ : Fin n) ≠ w :=
                    fun h => hw_not_ord i1 h1 (congrArg Fin.val h)
                  have hne2 : (⟨order.getD i2 0, holt i2 h2⟩ : Fin n) ≠ w :=
                    fun h => hw_not_ord i2 h2 (congrArg Fin.val h)
                  dsimp only; rw [hdisc'_ne _ hne1, hdisc'_ne _ hne2]; exact hnest i1 i2 h1 h2)
                (fun a ha i hi => by
                  have hne_i : (⟨order.getD i 0, holt i hi⟩ : Fin n) ≠ w :=
                    fun h => hw_not_ord i hi (congrArg Fin.val h)
                  rcases Nat.lt_succ_iff_lt_or_eq.mp ha with ha' | hEq
                  · have ha_eq : ∀ hlta, (⟨(stk.set top (heads.getD e.val 0)).getD a 0, hlta⟩ : Fin n) =
                        ⟨stk.getD a 0, hslt a ha'⟩ := fun _ =>
                      Fin.ext (by dsimp only; rw [hw_eq, hstk_set a ha'])
                    have hne_a : (⟨stk.getD a 0, hslt a ha'⟩ : Fin n) ≠ w :=
                      fun h => hw_not_stk a ha' (congrArg Fin.val h)
                    dsimp only; rw [ha_eq, hdisc'_ne _ hne_a, hdisc'_ne _ hne_i]
                    exact hsf a ha' i hi
                  · subst a
                    have ha_eq : ∀ hlta, (⟨(stk.set top (heads.getD e.val 0)).getD top 0, hlta⟩ : Fin n) = w :=
                      fun _ => Fin.ext (by dsimp only; rw [getD_set_self _ _ _ _ (by rw [hsl]; omega), hw_eq])
                    dsimp only; rw [ha_eq, hdisc'_ne _ hne_i]
                    dsimp only [disc']; rw [if_pos rfl]
                    have hfi := hfd i hi
                    exact ⟨Or.inl hfi.2, fun h => by omega⟩)
                (fun i hi e' he' => by
                  have hne_t : G.tail e' ≠ w := fun h => hw_not_ord i hi (by rw [← he', h])
                  rcases hedge i hi e' he' with ⟨j, hj, hqj, hcond⟩ | ⟨b, hb, hsb, hdb⟩
                  · have hne_h : G.head e' ≠ w := fun h => hw_not_ord j hj (by rw [hqj, h])
                    left; refine ⟨j, hj, hqj, ?_⟩
                    rw [hdisc'_ne _ hne_t, hdisc'_ne _ hne_h]; exact hcond
                  · have hne_h : G.head e' ≠ w := fun h => hw_not_stk b hb (by rw [hsb, h])
                    right; refine ⟨b, Nat.lt_succ_of_lt hb, by rw [hw_eq, hstk_set b hb]; exact hsb, ?_⟩
                    rw [hdisc'_ne _ hne_t, hdisc'_ne _ hne_h]; exact hdb)
                (by rw [hcur_set_sum]; omega)
            · -- Already visited neighbor `w`: just advance `curPtr[u]`
              have hvw' : ¬ vis.getD (heads.getD e.val 0) 0 = 0 := by rw [hw_eq]; exact hvw
              rw [if_neg hvw']
              have hvw1 : vis.getD w.val 0 = 1 := by rcases h01 w with h | h <;> omega
              refine ih (t + 1) scanV top ordLen vis (curPtr.set u.val (p + 1)) stk order disc fin
                hvl (by simp [hcl]) hsl hol hsc hto h01 hscv holt hoinj hslt hsinj hdisj hvis
                (fun v => by
                  by_cases hv : v = u
                  · subst hv; rw [getD_set_self _ _ _ _ (by rw [hcl]; omega)]; omega
                  · rw [getD_set_ne _ _ _ _ _ (fun h => hv (Fin.ext h.symm))]; exact hcur v)
                (fun v q hq1 hq2 => by
                  by_cases hv : v = u
                  · subst hv
                    rw [getD_set_self _ _ _ _ (by rw [hcl]; omega)] at hq2
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hq2 with hq2' | rfl
                    · exact hscan u q hq1 hq2'
                    · rw [hw_eq]; exact hvw1
                  · rw [List.getD_eq_getElem?_getD,
                      List.getElem?_set_ne (fun h => hv (Fin.ext h.symm)),
                      ← List.getD_eq_getElem?_getD] at hq2
                    exact hscan v q hq1 hq2)
                (fun a ha => by have := hsd_t a ha; omega) hs_ord
                (fun i hi => by have := hfd i hi; omega) hf_ord hnest hsf hedge
                (by rw [hcur_set_sum]; omega)
          · -- Pop `u = stk[top - 1]` and record `order[ordLen] := u`, `fin' u := t`!
            rw [if_neg hcp]
            have hp_eq : curPtr.getD u.val 0 = fwdOff.getD (u.val + 1) 0 := by omega
            have hu_not_ord : ∀ i < ordLen, order.getD i 0 ≠ u.val := fun i hi hEq =>
              hdisj (top - 1) (by omega) i hi hEq.symm
            have hord_set : ∀ i < ordLen, (order.set ordLen u.val).getD i 0 = order.getD i 0 :=
              fun i hi => by
                rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                  ← List.getD_eq_getElem?_getD]
            let fin' : Fin n → ℕ := fun v => if v = u then t else fin v
            have hfin'_ne : ∀ v : Fin n, v ≠ u → fin' v = fin v := fun v hv => if_neg hv
            refine ih (t + 1) scanV (top - 1) (ordLen + 1) vis curPtr stk (order.set ordLen u.val)
              disc fin' hvl hcl hsl (by simp [hol]) hsc (by omega) h01 hscv
              (fun i hi => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
                · rw [hord_set i hi']; exact holt i hi'
                · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hol]; omega),
                    Option.getD_some]; exact u.isLt)
              (fun i1 i2 h1 h2 hEq => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1' | h1e
                · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2' | h2e
                  · rw [hord_set i1 h1', hord_set i2 h2'] at hEq; exact hoinj i1 i2 h1' h2' hEq
                  · subst i2
                    rw [hord_set i1 h1', getD_set_self _ _ _ _ (by rw [hol]; omega)] at hEq
                    exact absurd hEq (hu_not_ord i1 h1')
                · subst i1
                  rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2' | h2e
                  · rw [hord_set i2 h2', getD_set_self _ _ _ _ (by rw [hol]; omega)] at hEq
                    exact absurd hEq.symm (hu_not_ord i2 h2')
                  · exact h2e.symm)
              (fun a ha => hslt a (by omega))
              (fun a1 a2 h1 h2 => hsinj a1 a2 (by omega) (by omega))
              (fun a ha i hi => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hEq
                · rw [hord_set i hi']; exact hdisj a (by omega) i hi'
                · subst i
                  rw [getD_set_self _ _ _ _ (by rw [hol]; omega)]
                  intro hEq; have := hsinj a (top - 1) (by omega) (by omega) hEq; omega)
              (fun v => by
                rw [hvis v]
                constructor
                · rintro (⟨i, hi, hEq⟩ | ⟨a, ha, hEq⟩)
                  · exact Or.inl ⟨i, Nat.lt_succ_of_lt hi, by rw [hord_set i hi]; exact hEq⟩
                  · by_cases hat : a = top - 1
                    · subst hat
                      exact Or.inl ⟨ordLen, Nat.lt_succ_self ordLen, by
                        rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hol]; omega),
                          Option.getD_some]; exact hEq⟩
                    · exact Or.inr ⟨a, by omega, hEq⟩
                · rintro (⟨i, hi, hEq⟩ | ⟨a, ha, hEq⟩)
                  · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
                    · exact Or.inl ⟨i, hi', by rw [hord_set i hi'] at hEq; exact hEq⟩
                    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hol]; omega),
                        Option.getD_some] at hEq
                      exact Or.inr ⟨top - 1, by omega, hEq⟩
                  · exact Or.inr ⟨a, by omega, hEq⟩)
              hcur hscan
              (fun a ha => by have := hsd_t a (by omega); omega)
              (fun a1 a2 h1 h2 => hs_ord a1 a2 (by omega) (by omega))
              (fun i hi => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hEq
                · have heq : ∀ hlt, (⟨(order.set ordLen u.val).getD i 0, hlt⟩ : Fin n) =
                      ⟨order.getD i 0, holt i hi'⟩ := fun _ => Fin.ext (hord_set i hi')
                  have hne : (⟨order.getD i 0, holt i hi'⟩ : Fin n) ≠ u :=
                    fun h => hu_not_ord i hi' (congrArg Fin.val h)
                  dsimp only; rw [heq, hfin'_ne _ hne]; have := hfd i hi'; omega
                · subst i
                  have heq : ∀ hlt, (⟨(order.set ordLen u.val).getD ordLen 0, hlt⟩ : Fin n) = u :=
                    fun _ => Fin.ext (getD_set_self _ _ _ _ (by rw [hol]; omega))
                  dsimp only; rw [heq]; dsimp only [fin']; rw [if_pos rfl]
                  exact ⟨hsd_t (top - 1) (by omega), Nat.lt_succ_self t⟩)
              (fun i1 i2 h1 h2 hlt => by
                have h1' : i1 < ordLen := by omega
                have heq1 : ∀ hlt1, (⟨(order.set ordLen u.val).getD i1 0, hlt1⟩ : Fin n) =
                    ⟨order.getD i1 0, holt i1 h1'⟩ := fun _ => Fin.ext (hord_set i1 h1')
                have hne1 : (⟨order.getD i1 0, holt i1 h1'⟩ : Fin n) ≠ u :=
                  fun h => hu_not_ord i1 h1' (congrArg Fin.val h)
                rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2' | hEq
                · have heq2 : ∀ hlt2, (⟨(order.set ordLen u.val).getD i2 0, hlt2⟩ : Fin n) =
                      ⟨order.getD i2 0, holt i2 h2'⟩ := fun _ => Fin.ext (hord_set i2 h2')
                  have hne2 : (⟨order.getD i2 0, holt i2 h2'⟩ : Fin n) ≠ u :=
                    fun h => hu_not_ord i2 h2' (congrArg Fin.val h)
                  rw [heq1, heq2, hfin'_ne _ hne1, hfin'_ne _ hne2]
                  exact hf_ord i1 i2 h1' h2' hlt
                · subst i2
                  have heq2 : ∀ hlt2, (⟨(order.set ordLen u.val).getD ordLen 0, hlt2⟩ : Fin n) = u :=
                    fun _ => Fin.ext (getD_set_self _ _ _ _ (by rw [hol]; omega))
                  rw [heq1, heq2, hfin'_ne _ hne1]; dsimp only [fin']; rw [if_pos rfl]
                  exact (hfd i1 h1').2)
              (fun i1 i2 h1 h2 => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1' | h1e
                · have heq1 : ∀ hlt1, (⟨(order.set ordLen u.val).getD i1 0, hlt1⟩ : Fin n) =
                      ⟨order.getD i1 0, holt i1 h1'⟩ := fun _ => Fin.ext (hord_set i1 h1')
                  have hne1 : (⟨order.getD i1 0, holt i1 h1'⟩ : Fin n) ≠ u :=
                    fun h => hu_not_ord i1 h1' (congrArg Fin.val h)
                  rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2' | h2e
                  · have heq2 : ∀ hlt2, (⟨(order.set ordLen u.val).getD i2 0, hlt2⟩ : Fin n) =
                        ⟨order.getD i2 0, holt i2 h2'⟩ := fun _ => Fin.ext (hord_set i2 h2')
                    have hne2 : (⟨order.getD i2 0, holt i2 h2'⟩ : Fin n) ≠ u :=
                      fun h => hu_not_ord i2 h2' (congrArg Fin.val h)
                    dsimp only; rw [heq1, heq2, hfin'_ne _ hne1, hfin'_ne _ hne2]
                    exact hnest i1 i2 h1' h2'
                  · subst i2
                    have heq2 : ∀ hlt2, (⟨(order.set ordLen u.val).getD ordLen 0, hlt2⟩ : Fin n) = u :=
                      fun _ => Fin.ext (getD_set_self _ _ _ _ (by rw [hol]; omega))
                    dsimp only; rw [heq1, heq2, hfin'_ne _ hne1]; dsimp only [fin']; rw [if_pos rfl]
                    have h1sf := hsf (top - 1) (by omega) i1 h1'
                    have h1fd := hfd i1 h1'
                    constructor
                    · rcases h1sf.1 with hl | hr
                      · exact Or.inl hl
                      · exact Or.inr (Or.inr (Or.inr ⟨hr.le, h1fd.2.le⟩))
                    · intro _ hf; omega
                · subst i1
                  have heq1 : ∀ hlt1, (⟨(order.set ordLen u.val).getD ordLen 0, hlt1⟩ : Fin n) = u :=
                    fun _ => Fin.ext (getD_set_self _ _ _ _ (by rw [hol]; omega))
                  rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2' | h2e
                  · have heq2 : ∀ hlt2, (⟨(order.set ordLen u.val).getD i2 0, hlt2⟩ : Fin n) =
                        ⟨order.getD i2 0, holt i2 h2'⟩ := fun _ => Fin.ext (hord_set i2 h2')
                    have hne2 : (⟨order.getD i2 0, holt i2 h2'⟩ : Fin n) ≠ u :=
                      fun h => hu_not_ord i2 h2' (congrArg Fin.val h)
                    dsimp only; rw [heq1, heq2, hfin'_ne _ hne2]; dsimp only [fin']; rw [if_pos rfl]
                    have h2sf := hsf (top - 1) (by omega) i2 h2'
                    have h2fd := hfd i2 h2'
                    constructor
                    · rcases h2sf.1 with hl | hr
                      · exact Or.inr (Or.inl hl)
                      · exact Or.inr (Or.inr (Or.inl ⟨hr.le, h2fd.2.le⟩))
                    · intro hd _
                      have hdu : disc ⟨stk.getD (top - 1) 0, hslt (top - 1) (by omega)⟩ = disc u := rfl
                      rcases h2sf.1 with hl | hr
                      · have := h2fd.1; omega
                      · exact h2sf.2 hr
                  · subst i2; dsimp only; rw [heq1]
                    exact ⟨Or.inr (Or.inr (Or.inl ⟨le_rfl, le_rfl⟩)),
                      fun _ _ => Reachable.refl u⟩)
              (fun a ha i hi => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hEq
                · have heq : ∀ hlt, (⟨(order.set ordLen u.val).getD i 0, hlt⟩ : Fin n) =
                      ⟨order.getD i 0, holt i hi'⟩ := fun _ => Fin.ext (hord_set i hi')
                  have hne : (⟨order.getD i 0, holt i hi'⟩ : Fin n) ≠ u :=
                    fun h => hu_not_ord i hi' (congrArg Fin.val h)
                  dsimp only; rw [heq, hfin'_ne _ hne]; exact hsf a (by omega) i hi'
                · subst i
                  have heq : ∀ hlt, (⟨(order.set ordLen u.val).getD ordLen 0, hlt⟩ : Fin n) = u :=
                    fun _ => Fin.ext (getD_set_self _ _ _ _ (by rw [hol]; omega))
                  dsimp only; rw [heq]
                  have hord_sa := hs_ord a (top - 1) (by omega) (by omega) (by omega)
                  exact ⟨Or.inr hord_sa.1, fun _ => hord_sa.2⟩)
              (fun i hi e' he' => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hEq
                · rw [hord_set i hi'] at he'
                  have hne_t : G.tail e' ≠ u := fun h => hu_not_ord i hi' (by rw [← he', h])
                  rcases hedge i hi' e' he' with ⟨j, hj, hqj, hcond⟩ | ⟨b, hb, hsb, hdb⟩
                  · have hne_h : G.head e' ≠ u := fun h => hu_not_ord j hj (by rw [hqj, h])
                    left; refine ⟨j, Nat.lt_succ_of_lt hj, by rw [hord_set j hj]; exact hqj, ?_⟩
                    rw [hfin'_ne _ hne_t, hfin'_ne _ hne_h]; exact hcond
                  · by_cases hbt : b = top - 1
                    · subst hbt
                      have hh_eq : G.head e' = u := Fin.ext hsb.symm
                      left
                      refine ⟨ordLen, Nat.lt_succ_self ordLen, by
                        rw [getD_set_self _ _ _ _ (by rw [hol]; omega), hh_eq], ?_⟩
                      right
                      rw [hfin'_ne _ hne_t, hh_eq]; dsimp only [fin']; rw [if_pos rfl]
                      have hfi := hfd i hi'
                      have ht_eq : (⟨order.getD i 0, holt i hi'⟩ : Fin n) = G.tail e' := Fin.ext he'.symm
                      rw [← ht_eq]; exact ⟨by rw [← hh_eq, ht_eq]; exact hdb, hfi.2⟩
                    · right; exact ⟨b, by omega, hsb, hdb⟩
                · -- New finished vertex `u = G.tail e'`: all its edges were scanned!
                  subst i
                  rw [getD_set_self _ _ _ _ (by rw [hol]; omega)] at he'
                  have ht_eq : G.tail e' = u := Fin.ext he'
                  obtain ⟨q, hq1, hq2, hqe⟩ := hcsr.adj_surj e'
                  rw [ht_eq, ← hp_eq] at hq2
                  rw [ht_eq] at hq1
                  have hw_vis : vis.getD (G.head e').val 0 = 1 := by
                    have h := hscan u q hq1 hq2
                    rw [hqe, hhead e'] at h; exact h
                  rcases (hvis (G.head e')).mp hw_vis with ⟨j, hj, hqj⟩ | ⟨b, hb, hsb⟩
                  · have hne_h : G.head e' ≠ u := fun h => hu_not_ord j hj (by rw [hqj, h])
                    left
                    refine ⟨j, Nat.lt_succ_of_lt hj, by rw [hord_set j hj]; exact hqj, Or.inl ?_⟩
                    rw [ht_eq, hfin'_ne _ hne_h]; dsimp only [fin']; rw [if_pos rfl]
                    have hfj := hfd j hj
                    have hh_eq : (⟨order.getD j 0, holt j hj⟩ : Fin n) = G.head e' := Fin.ext hqj
                    rw [← hh_eq]; exact hfj.2.le
                  · by_cases hbt : b = top - 1
                    · subst hbt
                      have hh_eq : G.head e' = u := Fin.ext hsb.symm
                      left
                      refine ⟨ordLen, Nat.lt_succ_self ordLen, by
                        rw [getD_set_self _ _ _ _ (by rw [hol]; omega), hh_eq], Or.inl ?_⟩
                      rw [ht_eq, hh_eq]
                    · right
                      refine ⟨b, by omega, hsb, ?_⟩
                      have hb_eq : (⟨stk.getD b 0, hslt b hb⟩ : Fin n) = G.head e' := Fin.ext hsb
                      rw [ht_eq, ← hb_eq]
                      exact (hs_ord b (top - 1) hb (by omega) (by omega)).1)
              (by omega)
        · -- `top = 0`: scan next vertex `scanV < n`
          rw [if_neg htop_pos]
          have htop0 : top = 0 := by omega
          have hsc_lt : scanV < n := by omega
          rw [if_pos hsc_lt]
          set w : Fin n := ⟨scanV, hsc_lt⟩
          by_cases hvw : vis.getD w.val 0 = 0
          · rw [if_pos hvw]
            have hw_not_ord : ∀ i < ordLen, order.getD i 0 ≠ w.val := fun i hi hEq => by
              have := (hvis w).mpr (Or.inl ⟨i, hi, hEq⟩); omega
            have hord_lt_n : ordLen < n := by
              by_contra hge
              have hord_eq : ordLen = n := by omega
              have hsurj : Function.Surjective
                  (fun i : Fin n => (⟨order.getD i.val 0, holt i.val (by omega)⟩ : Fin n)) :=
                Finite.injective_iff_surjective.mp
                  (fun a b h => Fin.ext (hoinj a.val b.val (by omega) (by omega) (congrArg Fin.val h)))
              obtain ⟨i, hi⟩ := hsurj w
              exact hw_not_ord i.val (by omega) (congrArg Fin.val hi)
            let disc' : Fin n → ℕ := fun v => if v = w then t else disc v
            have hdisc'_ne : ∀ v : Fin n, v ≠ w → disc' v = disc v := fun v hv => if_neg hv
            refine ih (t + 1) (scanV + 1) 1 ordLen (vis.set scanV 1) curPtr (stk.set 0 scanV) order
              disc' fin (by simp [hvl]) hcl (by simp [hsl]) hol (by omega) (by omega)
              (fun v => by
                by_cases hv : v = w
                · subst hv; rw [getD_set_self _ _ _ _ (by rw [hvl]; exact w.isLt)]; right; rfl
                · rw [getD_set_ne _ _ _ _ _ (fun h => hv (Fin.ext h.symm))]; exact h01 v)
              (fun v hv => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv' | heq
                · by_cases hvw' : v = w
                  · subst hvw'; rw [getD_set_self _ _ _ _ (by rw [hvl]; exact w.isLt)]
                  · rw [getD_set_ne _ _ _ _ _ (fun h => hvw' (Fin.ext h.symm))]; exact hscv v hv'
                · rw [heq, getD_set_self _ _ _ _ (by rw [hvl]; exact hsc_lt)])
              holt hoinj
              (fun a ha => by
                have ha0 : a = 0 := by omega
                subst ha0; rw [getD_set_self _ _ _ _ (by rw [hsl]; omega)]; exact hsc_lt)
              (fun a1 a2 h1 h2 _ => by omega)
              (fun a ha i hi => by
                have ha0 : a = 0 := by omega
                subst ha0; rw [getD_set_self _ _ _ _ (by rw [hsl]; omega)]
                exact (hw_not_ord i hi).symm)
              (fun v => by
                by_cases hv : v = w
                · subst hv; rw [getD_set_self _ _ _ _ (by rw [hvl]; exact w.isLt)]
                  exact ⟨fun _ => Or.inr ⟨0, Nat.one_pos, by
                    rw [getD_set_self _ _ _ _ (by rw [hsl]; omega)]⟩, fun _ => rfl⟩
                · have hne : scanV ≠ v.val := fun h => hv (Fin.ext h.symm)
                  rw [getD_set_ne _ _ _ _ _ hne, hvis v]
                  constructor
                  · rintro (h | ⟨_, ha, _⟩)
                    · exact Or.inl h
                    · omega
                  · rintro (h | ⟨a, ha, hEq⟩)
                    · exact Or.inl h
                    · have ha0 : a = 0 := by omega
                      subst ha0; rw [getD_set_self _ _ _ _ (by rw [hsl]; omega)] at hEq
                      exact absurd hEq hne)
              hcur
              (fun v q hq1 hq2 => by
                have h := hscan v q hq1 hq2
                by_cases heqv : scanV = heads.getD (fwdAdj.getD q 0) 0
                · rw [← heqv, getD_set_self _ _ _ _ (by rw [hvl]; exact hsc_lt)]
                · rw [getD_set_ne _ _ _ _ _ heqv]; exact h)
              (fun a ha => by
                have ha0 : a = 0 := by omega
                subst ha0
                have h1 : ∀ hlt, (⟨(stk.set 0 scanV).getD 0 0, hlt⟩ : Fin n) = w :=
                  fun _ => Fin.ext (getD_set_self _ _ _ _ (by rw [hsl]; omega))
                rw [h1]; dsimp only [disc']; rw [if_pos rfl]; omega)
              (fun a1 a2 h1 h2 hlt => by omega)
              (fun i hi => by
                have hne : (⟨order.getD i 0, holt i hi⟩ : Fin n) ≠ w :=
                  fun h => hw_not_ord i hi (congrArg Fin.val h)
                dsimp only; rw [hdisc'_ne _ hne]; have := hfd i hi; omega)
              hf_ord
              (fun i1 i2 h1 h2 => by
                have hne1 : (⟨order.getD i1 0, holt i1 h1⟩ : Fin n) ≠ w :=
                  fun h => hw_not_ord i1 h1 (congrArg Fin.val h)
                have hne2 : (⟨order.getD i2 0, holt i2 h2⟩ : Fin n) ≠ w :=
                  fun h => hw_not_ord i2 h2 (congrArg Fin.val h)
                dsimp only; rw [hdisc'_ne _ hne1, hdisc'_ne _ hne2]; exact hnest i1 i2 h1 h2)
              (fun a ha i hi => by
                have ha0 : a = 0 := by omega
                subst ha0
                have h1 : ∀ hlt, (⟨(stk.set 0 scanV).getD 0 0, hlt⟩ : Fin n) = w :=
                  fun _ => Fin.ext (getD_set_self _ _ _ _ (by rw [hsl]; omega))
                have hne_i : (⟨order.getD i 0, holt i hi⟩ : Fin n) ≠ w :=
                  fun h => hw_not_ord i hi (congrArg Fin.val h)
                dsimp only; rw [h1, hdisc'_ne _ hne_i]; dsimp only [disc']; rw [if_pos rfl]
                have hfi := hfd i hi
                exact ⟨Or.inl hfi.2, fun h => by omega⟩)
              (fun i hi e' he' => by
                have hne_t : G.tail e' ≠ w := fun h => hw_not_ord i hi (by rw [← he', h])
                rcases hedge i hi e' he' with ⟨j, hj, hqj, hcond⟩ | ⟨_, hb, _⟩
                · have hne_h : G.head e' ≠ w := fun h => hw_not_ord j hj (by rw [hqj, h])
                  left; refine ⟨j, hj, hqj, ?_⟩
                  rw [hdisc'_ne _ hne_t, hdisc'_ne _ hne_h]; exact hcond
                · omega)
              (by omega)
          · -- Already visited `scanV`: advance `scanV`
            rw [if_neg hvw]
            have hvw1 : vis.getD w.val 0 = 1 := by rcases h01 w with h | h <;> omega
            refine ih (t + 1) (scanV + 1) 0 ordLen vis curPtr stk order disc fin
              hvl hcl hsl hol (by omega) (by omega) h01
              (fun v hv => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv' | heq
                · exact hscv v hv'
                · have : v = w := Fin.ext heq; rw [this]; exact hvw1)
              holt hoinj (fun _ h => by omega) (fun _ _ h => by omega) (fun _ h => by omega)
              (fun v => by rw [hvis v]; simp [htop0]) hcur hscan
              (fun _ h => by omega) (fun _ _ h => by omega)
              (fun i hi => by have := hfd i hi; omega) hf_ord hnest (fun _ h => by omega)
              (fun i hi e' he' => by
                rcases hedge i hi e' he' with h | ⟨_, hb, _⟩
                · exact Or.inl h
                · omega)
              (by omega)
  unfold dfsPass1; dsimp only [Countdown.output, dfs1Rem]
  exact hinv (2 * n + m) 0 0 0 0 (List.replicate n 0) fwdOff (List.replicate n 0) (List.replicate n 0)
    (fun _ => 0) (fun _ => 0)
    List.length_replicate hcsr.off_len List.length_replicate List.length_replicate
    (Nat.zero_le _) (Nat.zero_le _)
    (fun v => by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact v.isLt),
        List.getElem_replicate]; left; rfl)
    (fun _ h => by omega)
    (fun _ h => by omega) (fun _ _ h => by omega)
    (fun _ h => by omega) (fun _ _ h => by omega) (fun _ h => by omega)
    (fun v => by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact v.isLt),
        List.getElem_replicate]; simp)
    (fun u => ⟨le_rfl, hcsr.off_mono u⟩)
    (fun _ _ h1 h2 => by omega)
    (fun _ h => by omega) (fun _ _ h => by omega)
    (fun _ h => by omega) (fun _ _ h => by omega)
    (fun _ _ h => by omega) (fun _ h => by omega)
    (fun _ h => by omega) (by simp)

/-! ## 2. Kosaraju Pass 2: Reverse-Graph BFS in Decreasing Finish Order (`kosarajuPass2`) -/

/-- Kosaraju Pass 2 state:
`((rem, idx, qHead, qTail, curEdge, numComps), (bwdOff, bwdAdj, tails, order, ass, comp, q))`. -/
private abbrev Kos2State :=
  (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) ×
    (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ)

private def kos2Rem (s : Kos2State) : ℕ := s.1.1

private def kos2Flag (s : Kos2State) : ℕ :=
  if s.1.2.1 = 0 ∧ s.1.2.2.1 = s.1.2.2.2.1 then 1 else 0

private def kos2Step (s : Kos2State) : Kos2State :=
  let rem := s.1.1
  let idx := s.1.2.1
  let qHead := s.1.2.2.1
  let qTail := s.1.2.2.2.1
  let curEdge := s.1.2.2.2.2.1
  let numComps := s.1.2.2.2.2.2
  let bwdOff := s.2.1
  let bwdAdj := s.2.2.1
  let tails := s.2.2.2.1
  let order := s.2.2.2.2.1
  let assigned := s.2.2.2.2.2.1
  let comp := s.2.2.2.2.2.2.1
  let q := s.2.2.2.2.2.2.2
  if qHead < qTail then
    let u := q.getD qHead 0
    let pEnd := bwdOff.getD (u + 1) 0
    if curEdge < pEnd then
      let e := bwdAdj.getD curEdge 0
      let w := tails.getD e 0
      if assigned.getD w 0 = 0 then
        ((rem - 1, idx, qHead, qTail + 1, curEdge + 1, numComps),
         (bwdOff, bwdAdj, tails, order, assigned.set w 1, comp.set w (numComps - 1), q.set qTail w))
      else
        ((rem - 1, idx, qHead, qTail, curEdge + 1, numComps),
         (bwdOff, bwdAdj, tails, order, assigned, comp, q))
    else
      let qHead' := qHead + 1
      let curEdge' := if qHead' < qTail then bwdOff.getD (q.getD qHead' 0) 0 else 0
      ((rem - 1, idx, qHead', qTail, curEdge', numComps),
       (bwdOff, bwdAdj, tails, order, assigned, comp, q))
  else if 0 < idx then
    let idx' := idx - 1
    let v := order.getD idx' 0
    if assigned.getD v 0 = 0 then
      ((rem - 1, idx', qHead, qTail + 1, bwdOff.getD v 0, numComps + 1),
       (bwdOff, bwdAdj, tails, order, assigned.set v 1, comp.set v numComps, q.set qTail v))
    else
      ((rem - 1, idx', qHead, qTail, curEdge, numComps),
       (bwdOff, bwdAdj, tails, order, assigned, comp, q))
  else
    ((rem - 1, idx, qHead, qTail, curEdge, numComps),
     (bwdOff, bwdAdj, tails, order, assigned, comp, q))

private noncomputable def kos2StepRegion : VerifiedRegion kos2Step :=
  verified_action(kos2Step)

private noncomputable def kos2Probe : CheckedProbe (Countdown.more kos2Rem kos2Flag) :=
  compile_checked_probe(Countdown.more kos2Rem kos2Flag)

private def kos2Bound :
    IterationBound (Kernel.call kos2Step kos2StepRegion.plan.cost) where
  cap := Envelope.linear 2
  inv m k s :=
    0 < m ∧ SizeOK (m + k) s.1.1 ∧ SizeOK (m + k) s.1.2.1 ∧
      SizeOK (m + k) s.1.2.2.1 ∧ SizeOK (m + k) s.1.2.2.2.1 ∧
      SizeOK (m + k) s.1.2.2.2.2.1 ∧ SizeOK (m + k) s.1.2.2.2.2.2 ∧
      SizeOK m s.2.1 ∧ SizeOK m s.2.2.1 ∧ SizeOK m s.2.2.2.1 ∧ SizeOK m s.2.2.2.2.1 ∧
      SizeOK (m + k) s.2.2.2.2.2.1 ∧ SizeOK (m + k) s.2.2.2.2.2.2.1 ∧
      SizeOK (m + k) s.2.2.2.2.2.2.2
  start := by
    intro m s hs
    obtain ⟨h1, h2⟩ := SizeOK.pair_iff.mp hs
    obtain ⟨h11, h12⟩ := SizeOK.pair_iff.mp h1
    obtain ⟨h121, h122⟩ := SizeOK.pair_iff.mp h12
    obtain ⟨h1221, h1222⟩ := SizeOK.pair_iff.mp h122
    obtain ⟨h12221, h12222⟩ := SizeOK.pair_iff.mp h1222
    obtain ⟨h122221, h122222⟩ := SizeOK.pair_iff.mp h12222
    obtain ⟨h21, h22⟩ := SizeOK.pair_iff.mp h2
    obtain ⟨h221, h222⟩ := SizeOK.pair_iff.mp h22
    obtain ⟨h2221, h2222⟩ := SizeOK.pair_iff.mp h222
    obtain ⟨h22221, h22222⟩ := SizeOK.pair_iff.mp h2222
    obtain ⟨h222221, h222222⟩ := SizeOK.pair_iff.mp h22222
    obtain ⟨h2222221, h2222222⟩ := SizeOK.pair_iff.mp h222222
    have hm : 0 < m := by have := SizeOK.nat_iff.mp h11; omega
    exact ⟨hm, h11.widen (by omega), h121.widen (by omega), h1221.widen (by omega),
      h12221.widen (by omega), h122221.widen (by omega), h122222.widen (by omega),
      h21, h221, h2221, h22221,
      h222221.widen (by omega), h2222221.widen (by omega), h2222222.widen (by omega)⟩
  step := by
    intro m k s y j hst hrun
    obtain ⟨rfl, _⟩ := hrun
    obtain ⟨hm, hrem, hidx, hqh, hqt, hce, hnc, hoff, hadj, htl, hord, hass, hcmp, hq⟩ := hst
    have hrv := SizeOK.nat_iff.mp hrem
    have hidxv := SizeOK.nat_iff.mp hidx
    have hqhv := SizeOK.nat_iff.mp hqh
    have hqtv := SizeOK.nat_iff.mp hqt
    have hcev := SizeOK.nat_iff.mp hce
    have hncv := SizeOK.nat_iff.mp hnc
    unfold kos2Step; dsimp only
    split_ifs <;> dsimp only
    · have hwv := sizeOK_getD_lt htl hm (s.2.2.1.getD s.1.2.2.2.2.1 0)
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hidx.widen (by omega),
        hqh.widen (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hnc.widen (by omega),
        hoff, hadj, htl, hord,
        SizeOK.rowSet (hass.widen (by omega)) (SizeOK.nat_iff.mpr (by omega)),
        SizeOK.rowSet (hcmp.widen (by omega)) (SizeOK.nat_iff.mpr (by omega)),
        SizeOK.rowSet (hq.widen (by omega)) (SizeOK.nat_iff.mpr (by omega))⟩
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hidx.widen (by omega),
        hqh.widen (by omega), hqt.widen (by omega),
        SizeOK.nat_iff.mpr (by omega), hnc.widen (by omega),
        hoff, hadj, htl, hord, hass.widen (by omega), hcmp.widen (by omega), hq.widen (by omega)⟩
    · have := sizeOK_getD_lt hoff hm (s.2.2.2.2.2.2.2.getD (s.1.2.2.1 + 1) 0)
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hidx.widen (by omega),
        SizeOK.nat_iff.mpr (by omega), hqt.widen (by omega),
        SizeOK.nat_iff.mpr (by omega), hnc.widen (by omega),
        hoff, hadj, htl, hord, hass.widen (by omega), hcmp.widen (by omega), hq.widen (by omega)⟩
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hidx.widen (by omega),
        SizeOK.nat_iff.mpr (by omega), hqt.widen (by omega),
        SizeOK.nat_iff.mpr (by omega), hnc.widen (by omega),
        hoff, hadj, htl, hord, hass.widen (by omega), hcmp.widen (by omega), hq.widen (by omega)⟩
    · have hoffv := sizeOK_getD_lt hoff hm (s.2.2.2.2.1.getD (s.1.2.1 - 1) 0)
      have hordv := sizeOK_getD_lt hord hm (s.1.2.1 - 1)
      exact ⟨hm, SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hqh.widen (by omega),
        SizeOK.nat_iff.mpr (by omega), SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega),
        hoff, hadj, htl, hord,
        SizeOK.rowSet (hass.widen (by omega)) (SizeOK.nat_iff.mpr (by omega)),
        SizeOK.rowSet (hcmp.widen (by omega)) (SizeOK.nat_iff.mpr (by omega)),
        SizeOK.rowSet (hq.widen (by omega)) (SizeOK.nat_iff.mpr (by omega))⟩
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega),
        SizeOK.nat_iff.mpr (by omega), hqh.widen (by omega),
        hqt.widen (by omega), hce.widen (by omega), hnc.widen (by omega),
        hoff, hadj, htl, hord, hass.widen (by omega), hcmp.widen (by omega), hq.widen (by omega)⟩
    · exact ⟨hm, SizeOK.nat_iff.mpr (by omega), hidx.widen (by omega),
        hqh.widen (by omega), hqt.widen (by omega), hce.widen (by omega), hnc.widen (by omega),
        hoff, hadj, htl, hord, hass.widen (by omega), hcmp.widen (by omega), hq.widen (by omega)⟩
  fits := by
    intro m k s _ hst
    obtain ⟨_, hrem, hidx, hqh, hqt, hce, hnc, hoff, hadj, htl, hord, hass, hcmp, hq⟩ := hst
    change SizeOK (m + 2 * k) s
    exact SizeOK.pair_iff.mpr
      ⟨SizeOK.pair_iff.mpr ⟨hrem.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hidx.widen (by omega),
         SizeOK.pair_iff.mpr ⟨hqh.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hqt.widen (by omega),
           SizeOK.pair_iff.mpr ⟨hce.widen (by omega), hnc.widen (by omega)⟩⟩⟩⟩⟩,
       SizeOK.pair_iff.mpr ⟨hoff.widen (by omega),
        SizeOK.pair_iff.mpr ⟨hadj.widen (by omega),
         SizeOK.pair_iff.mpr ⟨htl.widen (by omega),
          SizeOK.pair_iff.mpr ⟨hord.widen (by omega),
           SizeOK.pair_iff.mpr ⟨hass.widen (by omega),
            SizeOK.pair_iff.mpr ⟨hcmp.widen (by omega), hq.widen (by omega)⟩⟩⟩⟩⟩⟩⟩

private instance : Growth kos2Rem := by unfold kos2Rem; infer_instance

private noncomputable def kos2LoopRegion :
    VerifiedRegion (Countdown.output kos2Rem kos2Flag kos2Step) :=
  VerifiedRegion.countdown kos2Rem kos2Flag kos2Step kos2StepRegion kos2Probe
    (fun s _ => by unfold kos2Rem kos2Step; dsimp only; split_ifs <;> rfl) kos2Bound

private theorem kos2LoopRegion_cost (s : Kos2State) :
    kos2LoopRegion.plan.cost s ≤ 3 * s.1.1 + 1 :=
  countdown_charge_le_const_one kos2Flag kos2Step s.1.1 s

/-- Kosaraju Pass 2 input: `((n, m), (bwdOff, bwdAdj, tails, order))`. -/
abbrev Kos2In := (ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)

/-- Run reverse-graph BFS in decreasing `order`. Returns `(numComps, comp)`. -/
def kosarajuPass2 (x : Kos2In) : ℕ × List ℕ :=
  let n := x.1.1
  let m := x.1.2
  let res := Countdown.output kos2Rem kos2Flag kos2Step
    ((2 * n + m, n, 0, 0, 0, 0),
     (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2,
      List.replicate n 0, List.replicate n 0, List.replicate n 0))
  (res.1.2.2.2.2.2, res.2.2.2.2.2.2.1)

/-- Compiled `O(n + m + 1)` region computing `kosarajuPass2`. -/
noncomputable def kosarajuPass2Region : VerifiedRegion kosarajuPass2 :=
  (verified_moving_action (fun x : Kos2In => (x.1.1, x)))
    |>.thenDo (zerosRegion.first Kos2In)
    |>.thenDo (verified_moving_action (fun z : List ℕ × Kos2In => (z.2.1.1, (z.1, z.2))))
    |>.thenDo (zerosRegion.first (List ℕ × Kos2In))
    |>.thenDo (verified_moving_action (fun z : List ℕ × (List ℕ × Kos2In) =>
      (z.2.2.1.1, (z.1, z.2))))
    |>.thenDo (zerosRegion.first (List ℕ × (List ℕ × Kos2In)))
    |>.thenDo (verified_moving_action (fun z : List ℕ × (List ℕ × (List ℕ × Kos2In)) =>
      let n := z.2.2.2.1.1
      let m := z.2.2.2.1.2
      (((2 * n + m, n, 0, 0, 0, 0),
        (z.2.2.2.2.1, z.2.2.2.2.2.1, z.2.2.2.2.2.2.1, z.2.2.2.2.2.2.2,
         z.2.2.1, z.2.1, z.1)) : Kos2State)))
    |>.thenDo kos2LoopRegion
    |>.thenDo (verified_moving_action (fun s : Kos2State =>
      (s.1.2.2.2.2.2, s.2.2.2.2.2.2.1)))
    |>.congr (fun _ => rfl)

theorem kosarajuPass2Region_cost (x : Kos2In) :
    kosarajuPass2Region.plan.cost x ≤ 25 * x.1.1 + 4 * x.1.2 + 30 := by
  dsimp only [kosarajuPass2Region]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, zerosRegion_cost]
  have h1 := kos2LoopRegion_cost
    ((2 * x.1.1 + x.1.2, x.1.1, 0, 0, 0, 0),
     (x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2,
      List.replicate x.1.1 0, List.replicate x.1.1 0, List.replicate x.1.1 0))
  dsimp only at h1 ⊢
  omega

/-- Key 10-line interval-nesting lemma: if `w ↝ r` via vertices all having `fin ≤ fin r`,
then `Reachable G r w`. -/
private theorem reachable_back_of_dfs_times {n m : ℕ} (G : Digraph n m)
    (disc fin : Fin n → ℕ)
    (hdf : ∀ v : Fin n, disc v < fin v)
    (hfin_inj : Function.Injective fin)
    (hnest : ∀ x y : Fin n,
      fin x < disc y ∨ fin y < disc x ∨
      (disc x ≤ disc y ∧ fin y ≤ fin x) ∨ (disc y ≤ disc x ∧ fin x ≤ fin y))
    (hreach : ∀ x y : Fin n, disc x ≤ disc y → fin y ≤ fin x → Reachable G x y)
    (hedge : ∀ e : Fin m,
      fin (G.head e) ≤ fin (G.tail e) ∨
      (disc (G.head e) < disc (G.tail e) ∧ fin (G.tail e) < fin (G.head e)))
    {r : Fin n} (P : Fin n → Prop)
    (hP_fin : ∀ x : Fin n, P x → fin x ≤ fin r)
    (hP_closed : ∀ e : Fin m, P (G.tail e) → Reachable G (G.head e) r → P (G.head e)) :
    ∀ w : Fin n, P w → Reachable G w r → Reachable G r w := by
  intro w hPw hwr
  have hstep : ∀ u v : Fin n, Reachable G u v → v = r → P u → disc r ≤ disc u := by
    intro u v huv
    induction huv with
    | refl _ => intro hvr _; subst hvr; exact le_rfl
    | @step a b c e ht hh hbc ih =>
      intro hcr hPa
      subst hcr
      have hPb : P b := by
        rw [← hh]; exact hP_closed e (by rw [ht]; exact hPa) (by rw [hh]; exact hbc)
      have hdb : disc c ≤ disc b := ih rfl hPb
      have hfa : fin a ≤ fin c := hP_fin a hPa
      have hfb : fin b ≤ fin c := hP_fin b hPb
      by_contra hlt_ge
      have hlt : disc a < disc c := Nat.lt_of_not_ge hlt_ge
      have hfa_lt_dr : fin a < disc c := by
        rcases hnest a c with h | h | ⟨_, h2⟩ | ⟨h1, _⟩
        · exact h
        · have := hdf c; omega
        · have heq : a = c := hfin_inj (le_antisymm hfa h2)
          subst heq; omega
        · omega
      have hfb_gt : fin a < fin b := by have := hdf b; omega
      have he := hedge e
      rw [ht, hh] at he
      rcases he with hle | ⟨hdba, hfab⟩
      · omega
      · omega
  have hdw := hstep w r hwr rfl hPw
  exact hreach r w hdw (hP_fin w hPw)

/-- Specification of Kosaraju Pass 2 (`numComps, comp`). -/
structure Kos2Spec {n m : ℕ} (G : Digraph n m) (numComps : ℕ) (comp : List ℕ) : Prop where
  comp_len : comp.length = n
  numComps_le : numComps ≤ n
  comp_lt : ∀ v : Fin n, comp.getD v.val 0 < numComps
  comp_nonempty : ∀ c < numComps, ∃ v : Fin n, comp.getD v.val 0 = c
  topo : ∀ e : Fin m, comp.getD (G.tail e).val 0 ≤ comp.getD (G.head e).val 0
  equiv_iff : ∀ u v : Fin n,
    comp.getD u.val 0 = comp.getD v.val 0 ↔ Reachable G u v ∧ Reachable G v u

theorem kosarajuPass2_spec {n m : ℕ} (G : Digraph n m)
    (bwdOff bwdAdj tails order : List ℕ)
    (hcsr : CSRSpec G.head bwdOff bwdAdj)
    (htail : ∀ e : Fin m, tails.getD e.val 0 = (G.tail e).val)
    (hdfs : Dfs1Spec G order) :
    let res := kosarajuPass2 ((n, m), (bwdOff, bwdAdj, tails, order))
    Kos2Spec G res.1 res.2 := by
  obtain ⟨disc, fin, hdf, hford, hnest, hreach, hedge⟩ := hdfs.exists_times
  have hord_surj : ∀ v : Fin n, ∃ k < n, order.getD k 0 = v.val := by
    have hsurj : Function.Surjective
        (fun i : Fin n => (⟨order.getD i.val 0, hdfs.order_lt i.val i.isLt⟩ : Fin n)) :=
      Finite.injective_iff_surjective.mp
        (fun a b h => Fin.ext (hdfs.order_inj a.val b.val a.isLt b.isLt (congrArg Fin.val h)))
    intro v; obtain ⟨i, hi⟩ := hsurj v; exact ⟨i.val, i.isLt, congrArg Fin.val hi⟩
  -- Helper: CSR degree sum over distinct queue elements is `≤ m`
  have hdeg_sum_le : ∀ (q : List ℕ) (qh : ℕ),
      (∀ j < qh, q.getD j 0 < n) →
      (∀ j1 j2, j1 < qh → j2 < qh → q.getD j1 0 = q.getD j2 0 → j1 = j2) →
      ((List.range qh).map fun j =>
        bwdOff.getD (q.getD j 0 + 1) 0 - bwdOff.getD (q.getD j 0) 0).sum ≤ m := by
    intro q qh hqlt hqinj
    have hsum_fin : ∀ (k : ℕ) (f : ℕ → ℕ),
        ((List.range k).map f).sum = ∑ j : Fin k, f j.val := by
      intro k f
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton, ih, Fin.sum_univ_castSucc]
        rfl
    rw [hsum_fin qh (fun j => bwdOff.getD (q.getD j 0 + 1) 0 - bwdOff.getD (q.getD j 0) 0)]
    let f : Fin qh → Fin n := fun j => ⟨q.getD j.val 0, hqlt j.val j.isLt⟩
    let S : Finset (Fin n) := Finset.univ.image f
    have hinj_f : Function.Injective f :=
      fun a b h => Fin.ext (hqinj a.val b.val a.isLt b.isLt (congrArg Fin.val h))
    have hsum_img : ∑ j : Fin qh, (bwdOff.getD (q.getD j.val 0 + 1) 0 - bwdOff.getD (q.getD j.val 0) 0) =
        ∑ u ∈ S, (bwdOff.getD (u.val + 1) 0 - bwdOff.getD u.val 0) :=
      (Finset.sum_image (f := fun u : Fin n => bwdOff.getD (u.val + 1) 0 - bwdOff.getD u.val 0)
        (fun a _ b _ h => hinj_f h)).symm
    rw [hsum_img]
    refine (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans ?_
    have h3 : ∑ u : Fin n, (bwdOff.getD (u.val + 1) 0 - bwdOff.getD u.val 0) =
        ∑ u : Fin n, (Finset.univ.filter fun e : Fin m => G.head e = u).card :=
      Finset.sum_congr rfl fun u _ => hcsr.off_deg u
    rw [h3, ← Finset.card_biUnion]
    · exact (Finset.card_le_card (Finset.subset_univ _)).trans (by simp)
    · intro u1 _ u2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.symm.trans h2)
  -- Main induction on `rem`
  have hinv : ∀ (rem idx qh qt ce nc : ℕ) (ass comp q : List ℕ) (seedOf : ℕ → Fin n),
      ass.length = n → comp.length = n → q.length = n →
      idx ≤ n → qh ≤ qt → qt ≤ n → nc ≤ qt →
      (∀ v : Fin n, ass.getD v.val 0 = 0 ∨ ass.getD v.val 0 = 1) →
      (∀ j < qt, q.getD j 0 < n) →
      (∀ j1 j2, j1 < qt → j2 < qt → q.getD j1 0 = q.getD j2 0 → j1 = j2) →
      (∀ v : Fin n, ass.getD v.val 0 = 1 ↔ ∃ j < qt, q.getD j 0 = v.val) →
      (∀ k, idx ≤ k → k < n → ass.getD (order.getD k 0) 0 = 1) →
      (∀ c < nc, ass.getD (seedOf c).val 0 = 1 ∧ comp.getD (seedOf c).val 0 = c) →
      (∀ v : Fin n, ass.getD v.val 0 = 1 →
        let c := comp.getD v.val 0
        c < nc ∧ Reachable G v (seedOf c) ∧ fin v ≤ fin (seedOf c)) →
      (qh < qt →
        0 < nc ∧
        bwdOff.getD (q.getD qh 0) 0 ≤ ce ∧ ce ≤ bwdOff.getD (q.getD qh 0 + 1) 0 ∧
        (∀ j, qh ≤ j → j < qt → comp.getD (q.getD j 0) 0 = nc - 1) ∧
        (∀ v : Fin n, ass.getD v.val 0 = 0 → fin v ≤ fin (seedOf (nc - 1)))) →
      (∀ j < qh, ∀ p, bwdOff.getD (q.getD j 0) 0 ≤ p → p < bwdOff.getD (q.getD j 0 + 1) 0 →
        let w := tails.getD (bwdAdj.getD p 0) 0
        ass.getD w 0 = 1 ∧ comp.getD w 0 ≤ comp.getD (q.getD j 0) 0) →
      (qh < qt → ∀ p, bwdOff.getD (q.getD qh 0) 0 ≤ p → p < ce →
        let w := tails.getD (bwdAdj.getD p 0) 0
        ass.getD w 0 = 1 ∧ comp.getD w 0 ≤ comp.getD (q.getD qh 0) 0) →
      let doneEdges := ((List.range qh).map fun j =>
        bwdOff.getD (q.getD j 0 + 1) 0 - bwdOff.getD (q.getD j 0) 0).sum +
        (if qh < qt then ce - bwdOff.getD (q.getD qh 0) 0 else 0)
      2 * n + m ≤ (n - idx) + qh + doneEdges + rem →
      let finSt := Countdown.run kos2Flag kos2Step rem
        ((rem, idx, qh, qt, ce, nc), (bwdOff, bwdAdj, tails, order, ass, comp, q))
      Kos2Spec G finSt.1.2.2.2.2.2 finSt.2.2.2.2.2.2.1 := by
    -- Helper closing the theorem once `idx = 0` and `qh = qt`
    have hfinish : ∀ (qt nc : ℕ) (ass comp q : List ℕ) (seedOf : ℕ → Fin n),
        comp.length = n → qt ≤ n → nc ≤ qt →
        (∀ v : Fin n, ass.getD v.val 0 = 1 ↔ ∃ j < qt, q.getD j 0 = v.val) →
        (∀ k < n, ass.getD (order.getD k 0) 0 = 1) →
        (∀ c < nc, ass.getD (seedOf c).val 0 = 1 ∧ comp.getD (seedOf c).val 0 = c) →
        (∀ v : Fin n, ass.getD v.val 0 = 1 →
          let c := comp.getD v.val 0
          c < nc ∧ Reachable G v (seedOf c) ∧ fin v ≤ fin (seedOf c)) →
        (∀ j < qt, ∀ p, bwdOff.getD (q.getD j 0) 0 ≤ p → p < bwdOff.getD (q.getD j 0 + 1) 0 →
          let w := tails.getD (bwdAdj.getD p 0) 0
          ass.getD w 0 = 1 ∧ comp.getD w 0 ≤ comp.getD (q.getD j 0) 0) →
        Kos2Spec G nc comp := by
      intro qt nc ass comp q seedOf hcl hqn hncqt hass hall hseed hcomp hclosed
      have hass_all : ∀ v : Fin n, ass.getD v.val 0 = 1 := fun v => by
        obtain ⟨k, hk, hok⟩ := hord_surj v; rw [← hok]; exact hall k hk
      have htopo : ∀ e : Fin m, comp.getD (G.tail e).val 0 ≤ comp.getD (G.head e).val 0 := by
        intro e
        obtain ⟨j, hj, hqj⟩ := (hass (G.head e)).mp (hass_all (G.head e))
        obtain ⟨p, hp1, hp2, hpe⟩ := hcsr.adj_surj e
        rw [← hqj] at hp1 hp2
        have h := (hclosed j hj p hp1 hp2).2
        rw [hpe, htail e, hqj] at h; exact h
      have hreach_mono : ∀ u v : Fin n, Reachable G u v →
          comp.getD u.val 0 ≤ comp.getD v.val 0 := by
        intro u v huv
        induction huv with
        | refl _ => exact le_rfl
        | step e ht hh _ ih =>
          have := htopo e; rw [ht, hh] at this; exact le_trans this ih
      refine ⟨hcl, hncqt.trans hqn, fun v => (hcomp v (hass_all v)).1,
        fun c hc => ⟨seedOf c, (hseed c hc).2⟩, htopo, fun u v => ⟨?_, ?_⟩⟩
      · intro hceq
        set c := comp.getD u.val 0
        have hu := hcomp u (hass_all u)
        have hv := hcomp v (hass_all v)
        have hback : ∀ w : Fin n, comp.getD w.val 0 = c → Reachable G (seedOf c) w := by
          intro w hcw
          have hfin_inj : Function.Injective fin := fun u v heq => by
            obtain ⟨i1, h1, hu⟩ := hord_surj u
            obtain ⟨i2, h2, hv⟩ := hord_surj v
            have hu' : (⟨order.getD i1 0, hdfs.order_lt i1 h1⟩ : Fin n) = u := Fin.ext hu
            have hv' : (⟨order.getD i2 0, hdfs.order_lt i2 h2⟩ : Fin n) = v := Fin.ext hv
            have hi : i1 = i2 := by
              by_contra hne
              rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
              · have := hford i1 i2 h1 h2 hlt; rw [hu', hv'] at this; omega
              · have := hford i2 i1 h2 h1 hgt; rw [hu', hv'] at this; omega
            subst hi; exact Fin.ext (hu.symm.trans hv)
          refine reachable_back_of_dfs_times G disc fin hdf hfin_inj hnest hreach hedge
            (fun x => comp.getD x.val 0 = c)
            (fun x hcx => by have := (hcomp x (hass_all x)).2.2; rw [hcx] at this; exact this)
            (fun e hte hhr => by
              have h1 : c ≤ comp.getD (G.head e).val 0 := hte ▸ htopo e
              have h2 : comp.getD (G.head e).val 0 ≤ c := by
                have := hreach_mono (G.head e) (seedOf c) hhr
                rwa [(hseed c hu.1).2] at this
              omega)
            w hcw (by have := (hcomp w (hass_all w)).2.1; rwa [hcw] at this)
        have hru : Reachable G (seedOf c) u := hback u rfl
        have hrv : Reachable G (seedOf c) v := hback v hceq.symm
        have hur : Reachable G u (seedOf c) := hu.2.1
        have hvr : Reachable G v (seedOf c) := by have := hv.2.1; rwa [← hceq] at this
        exact ⟨hur.trans hrv, hvr.trans hru⟩
      · rintro ⟨huv, hvu⟩
        exact le_antisymm (hreach_mono u v huv) (hreach_mono v u hvu)
    intro rem
    induction rem with
    | zero =>
      intro idx qh qt ce nc ass comp q seedOf hal hcl hql hidx hqht hqn hncqt h01 hqlt hqinj
        hass hord_ass hseed hcomp hactive hclosed_done hclosed_cur doneEdges hpot
      have hdone_le : doneEdges ≤ m := by
        dsimp only [doneEdges]
        by_cases hlt : qh < qt
        · rw [if_pos hlt]
          have h1 := hdeg_sum_le q (qh + 1) (fun j hj => hqlt j (by omega))
            (fun j1 j2 h1 h2 => hqinj j1 j2 (by omega) (by omega))
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton] at h1
          have hact := hactive hlt; omega
        · rw [if_neg hlt, Nat.add_zero]
          exact hdeg_sum_le q qh (fun j hj => hqlt j (by omega))
            (fun j1 j2 h1 h2 => hqinj j1 j2 (by omega) (by omega))
      have hidx0 : idx = 0 := by omega
      have hqh_eq : qh = qt := by omega
      subst idx; subst qh
      simp only [Countdown.run]
      exact hfinish qt nc ass comp q seedOf hcl hqn hncqt hass (fun k hk => hord_ass k (Nat.zero_le _) hk)
        hseed hcomp hclosed_done
    | succ rem ih =>
      intro idx qh qt ce nc ass comp q seedOf hal hcl hql hidx hqht hqn hncqt h01 hqlt hqinj
        hass hord_ass hseed hcomp hactive hclosed_done hclosed_cur doneEdges hpot
      rw [Countdown.run]
      by_cases hdone : idx = 0 ∧ qh = qt
      · have hfl : kos2Flag ((rem + 1, idx, qh, qt, ce, nc),
            (bwdOff, bwdAdj, tails, order, ass, comp, q)) ≠ 0 := by
          unfold kos2Flag; dsimp only; rw [if_pos hdone]; decide
        rw [if_neg hfl]
        rcases hdone with ⟨hidx0, hqheq⟩
        subst idx; subst qh
        exact hfinish qt nc ass comp q seedOf hcl hqn hncqt hass (fun k hk => hord_ass k (Nat.zero_le _) hk)
          hseed hcomp hclosed_done
      · have hfl : kos2Flag ((rem + 1, idx, qh, qt, ce, nc),
            (bwdOff, bwdAdj, tails, order, ass, comp, q)) = 0 := by
          unfold kos2Flag; dsimp only; rw [if_neg hdone]
        rw [if_pos hfl]
        unfold kos2Step; dsimp only
        by_cases hlt : qh < qt
        · -- Active reverse BFS step
          rw [if_pos hlt]
          have hact := hactive hlt
          set u : Fin n := ⟨q.getD qh 0, hqlt qh hlt⟩
          have hu_val : u.val = q.getD qh 0 := rfl
          have hu_comp : comp.getD u.val 0 = nc - 1 := hact.2.2.2.1 qh le_rfl hlt
          have hu_ass : ass.getD u.val 0 = 1 := (hass u).mpr ⟨qh, hlt, rfl⟩
          by_cases hcp : ce < bwdOff.getD (u.val + 1) 0
          · rw [if_pos hcp]
            have hcp' : ce < bwdOff.getD (q.getD qh 0 + 1) 0 := by rw [← hu_val]; exact hcp
            obtain ⟨he_lt, he_head⟩ := hcsr.adj_src u ce hact.2.1 hcp
            set e : Fin m := ⟨bwdAdj.getD ce 0, he_lt⟩
            set w : Fin n := G.tail e
            have hw_eq : tails.getD e.val 0 = w.val := htail e
            by_cases haw : ass.getD w.val 0 = 0
            · -- Discover unassigned reverse-neighbor `w` into component `nc - 1`
              have haw' : ass.getD (tails.getD e.val 0) 0 = 0 := by rw [hw_eq]; exact haw
              rw [if_pos haw']
              have hqt_lt_n : qt < n := by
                by_contra hge
                have hqt_eq : qt = n := by omega
                have hsurj : Function.Surjective
                    (fun j : Fin n => (⟨q.getD j.val 0, hqlt j.val (by omega)⟩ : Fin n)) :=
                  Finite.injective_iff_surjective.mp
                    (fun a b h => Fin.ext (hqinj a.val b.val (by omega) (by omega) (congrArg Fin.val h)))
                obtain ⟨j, hj⟩ := hsurj w
                have := (hass w).mpr ⟨j.val, by omega, congrArg Fin.val hj⟩; omega
              have hw_not_in : ∀ j < qt, q.getD j 0 ≠ w.val := fun j hj hEq => by
                have := (hass w).mpr ⟨j, hj, hEq⟩; omega
              have hq_set : ∀ j < qt, (q.set qt (tails.getD e.val 0)).getD j 0 = q.getD j 0 :=
                fun j hj => by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                    ← List.getD_eq_getElem?_getD]
              have hw_reach : Reachable G w (seedOf (nc - 1)) := by
                have hur := (hcomp u hu_ass).2.1
                rw [hu_comp] at hur
                exact Reachable.step e rfl he_head hur
              have hw_fin : fin w ≤ fin (seedOf (nc - 1)) := hact.2.2.2.2 w haw
              refine ih idx qh (qt + 1) (ce + 1) nc _ _ _ seedOf
                (by simp [hal]) (by simp [hcl]) (by simp [hql])
                hidx (by omega) (by omega) (by omega)
                (fun v => by
                  by_cases hv : v = w
                  · subst hv; rw [← hw_eq, getD_set_self _ _ _ _ (by rw [hal, hw_eq]; exact w.isLt)]
                    right; rfl
                  · rw [getD_set_ne _ _ _ _ _ (by rw [hw_eq]; exact fun h => hv (Fin.ext h.symm))]
                    exact h01 v)
                (fun j hj => by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
                  · rw [hq_set j hj']; exact hqlt j hj'
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hql]; exact hqt_lt_n),
                      Option.getD_some, hw_eq]; exact w.isLt)
                (fun j1 j2 h1 h2 hEq => by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1' | rfl
                  · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2' | rfl
                    · rw [hq_set j1 h1', hq_set j2 h2'] at hEq; exact hqinj j1 j2 h1' h2' hEq
                    · rw [hq_set j1 h1', getD_set_self _ _ _ _ (by rw [hql]; exact hqt_lt_n),
                        hw_eq] at hEq
                      exact absurd hEq (hw_not_in j1 h1')
                  · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2' | rfl
                    · rw [hq_set j2 h2', getD_set_self _ _ _ _ (by rw [hql]; exact hqt_lt_n),
                        hw_eq] at hEq
                      exact absurd hEq.symm (hw_not_in j2 h2')
                    · rfl)
                (fun v => by
                  by_cases hv : v = w
                  · subst hv; rw [← hw_eq, getD_set_self _ _ _ _ (by rw [hal, hw_eq]; exact w.isLt)]
                    exact ⟨fun _ => ⟨qt, Nat.lt_succ_self qt, by
                      rw [getD_set_self _ _ _ _ (by rw [hql]; exact hqt_lt_n)]⟩, fun _ => rfl⟩
                  · have hne : tails.getD e.val 0 ≠ v.val := by
                      rw [hw_eq]; exact fun h => hv (Fin.ext h.symm)
                    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
                      ← List.getD_eq_getElem?_getD, hass v]
                    constructor
                    · rintro ⟨j, hj, hqj⟩; exact ⟨j, Nat.lt_succ_of_lt hj, by rw [hq_set j hj]; exact hqj⟩
                    · rintro ⟨j, hj, hqj⟩
                      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
                      · exact ⟨j, hj', by rw [← hq_set j hj']; exact hqj⟩
                      · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hql]; exact hqt_lt_n),
                          Option.getD_some] at hqj
                        exact absurd hqj hne)
                (fun k hk1 hk2 => by
                  have h := hord_ass k hk1 hk2
                  by_cases heq : tails.getD e.val 0 = order.getD k 0
                  · rw [← heq, List.getD_eq_getElem?_getD,
                      List.getElem?_set_self (by rw [hal, hw_eq]; exact w.isLt), Option.getD_some]
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne heq,
                      ← List.getD_eq_getElem?_getD]; exact h)
                (fun c hc => by
                  have hsc := hseed c hc
                  have hne : tails.getD e.val 0 ≠ (seedOf c).val := by
                    rw [hw_eq]; intro h; have : w = seedOf c := Fin.ext h; rw [this] at haw; omega
                  rw [getD_set_ne _ _ _ _ _ hne, getD_set_ne _ _ _ _ _ hne]; exact hsc)
                (fun v hv => by
                  by_cases hvw' : v = w
                  · subst hvw'; dsimp only
                    rw [← hw_eq, getD_set_self _ _ _ _ (by rw [hcl, hw_eq]; exact w.isLt)]
                    exact ⟨by omega, hw_reach, hw_fin⟩
                  · have hne : tails.getD e.val 0 ≠ v.val := by
                      rw [hw_eq]; exact fun h => hvw' (Fin.ext h.symm)
                    rw [getD_set_ne _ _ _ _ _ hne] at hv
                    dsimp only
                    rw [getD_set_ne _ _ _ _ _ hne]
                    exact hcomp v hv)
                (fun _ => by
                  rw [hq_set qh hlt]
                  refine ⟨hact.1, by omega, by omega, fun j hj1 hj2 => ?_, fun v hv0 => ?_⟩
                  · rcases Nat.lt_succ_iff_lt_or_eq.mp hj2 with hj' | rfl
                    · rw [hq_set j hj']
                      have hne : tails.getD e.val 0 ≠ q.getD j 0 := by
                        rw [hw_eq]; exact (hw_not_in j hj').symm
                      rw [getD_set_ne _ _ _ _ _ hne]
                      exact hact.2.2.2.1 j hj1 hj'
                    · rw [getD_set_self _ _ _ _ (by rw [hql]; exact hqt_lt_n),
                        getD_set_self _ _ _ _ (by rw [hcl, hw_eq]; exact w.isLt)]
                  · by_cases hvw' : v = w
                    · subst hvw'
                      rw [← hw_eq, getD_set_self _ _ _ _ (by rw [hal, hw_eq]; exact w.isLt)] at hv0
                      omega
                    · have hne : tails.getD e.val 0 ≠ v.val := by
                        rw [hw_eq]; exact fun h => hvw' (Fin.ext h.symm)
                      rw [getD_set_ne _ _ _ _ _ hne] at hv0
                      exact hact.2.2.2.2 v hv0)
                (fun j hj p hp1 hp2 => by
                  rw [hq_set j (lt_trans hj hlt)] at hp1 hp2 ⊢
                  have h := hclosed_done j hj p hp1 hp2
                  have hne1 : tails.getD e.val 0 ≠ tails.getD (bwdAdj.getD p 0) 0 := by
                    rw [hw_eq]; intro hEq; rw [hEq] at haw; omega
                  have hne2 : tails.getD e.val 0 ≠ q.getD j 0 := by
                    rw [hw_eq]; exact (hw_not_in j (lt_trans hj hlt)).symm
                  dsimp only
                  rw [getD_set_ne _ _ _ _ _ hne1, getD_set_ne _ _ _ _ _ hne1,
                    getD_set_ne _ _ _ _ _ hne2]
                  exact h)
                (fun _ p hp1 hp2 => by
                  rw [hq_set qh hlt] at hp1 ⊢
                  have hne2 : tails.getD e.val 0 ≠ q.getD qh 0 := by
                    rw [hw_eq]; exact (hw_not_in qh hlt).symm
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hp2 with hp2' | rfl
                  · have h := hclosed_cur hlt p hp1 hp2'
                    have hne1 : tails.getD e.val 0 ≠ tails.getD (bwdAdj.getD p 0) 0 := by
                      rw [hw_eq]; intro hEq; rw [hEq] at haw; omega
                    dsimp only
                    rw [getD_set_ne _ _ _ _ _ hne1, getD_set_ne _ _ _ _ _ hne1,
                      getD_set_ne _ _ _ _ _ hne2]
                    exact h
                  · dsimp only
                    rw [getD_set_self _ _ _ _ (by rw [hal, hw_eq]; exact w.isLt),
                      getD_set_self _ _ _ _ (by rw [hcl, hw_eq]; exact w.isLt),
                      getD_set_ne _ _ _ _ _ hne2]
                    exact ⟨rfl, by rw [hu_comp]⟩)
                (by
                  dsimp only [doneEdges] at hpot ⊢
                  rw [if_pos hlt] at hpot
                  rw [if_pos (Nat.lt_succ_of_lt hlt), hq_set qh hlt]
                  have hmap : ((List.range qh).map fun j =>
                      bwdOff.getD ((q.set qt (tails.getD e.val 0)).getD j 0 + 1) 0 -
                      bwdOff.getD ((q.set qt (tails.getD e.val 0)).getD j 0) 0) =
                      ((List.range qh).map fun j =>
                        bwdOff.getD (q.getD j 0 + 1) 0 - bwdOff.getD (q.getD j 0) 0) :=
                    List.map_congr_left fun j hj => by
                      have hj' : j < qh := List.mem_range.mp hj
                      rw [hq_set j (lt_trans hj' hlt)]
                  rw [hmap]; omega)
            · -- Already assigned reverse neighbor `w`: its component is `< nc`, hence `≤ nc - 1 = comp[u]`!
              have haw' : ¬ ass.getD (tails.getD e.val 0) 0 = 0 := by rw [hw_eq]; exact haw
              rw [if_neg haw']
              have haw1 : ass.getD w.val 0 = 1 := by rcases h01 w with h | h <;> omega
              have hwc_le : comp.getD w.val 0 ≤ comp.getD u.val 0 := by
                have := (hcomp w haw1).1; rw [hu_comp]; omega
              refine ih idx qh qt (ce + 1) nc ass comp q seedOf
                hal hcl hql hidx hqht hqn hncqt h01 hqlt hqinj hass hord_ass hseed hcomp
                (fun _ => ⟨hact.1, by omega, by omega, hact.2.2.2.1, hact.2.2.2.2⟩)
                hclosed_done
                (fun _ p hp1 hp2 => by
                  rcases Nat.lt_succ_iff_lt_or_eq.mp hp2 with hp2' | rfl
                  · exact hclosed_cur hlt p hp1 hp2'
                  · dsimp only; rw [hw_eq]; exact ⟨haw1, hwc_le⟩)
                (by dsimp only [doneEdges] at hpot ⊢; rw [if_pos hlt] at hpot ⊢; omega)
          · -- Done scanning `u`: advance `qHead`
            rw [if_neg hcp]
            have hcp' : ¬ ce < bwdOff.getD (q.getD qh 0 + 1) 0 := by rw [← hu_val]; exact hcp
            have hce_eq : ce = bwdOff.getD (q.getD qh 0 + 1) 0 := by omega
            refine ih idx (qh + 1) qt
              (if qh + 1 < qt then bwdOff.getD (q.getD (qh + 1) 0) 0 else 0)
              nc ass comp q seedOf hal hcl hql hidx (by omega) hqn hncqt h01 hqlt hqinj hass
              hord_ass hseed hcomp
              (fun hlt' => by
                rw [if_pos hlt']
                exact ⟨hact.1, le_rfl, hcsr.off_mono ⟨q.getD (qh + 1) 0, hqlt _ hlt'⟩,
                  fun j hj1 hj2 => hact.2.2.2.1 j (by omega) hj2, hact.2.2.2.2⟩)
              (fun j hj p hp1 hp2 => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
                · exact hclosed_done j hj' p hp1 hp2
                · exact hclosed_cur hlt p hp1 (by rw [hce_eq]; exact hp2))
              (fun hlt' _ _ hp2 => by rw [if_pos hlt'] at hp2; omega)
              (by
                dsimp only [doneEdges] at hpot ⊢
                rw [if_pos hlt, hce_eq] at hpot
                rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
                  List.sum_singleton]
                split_ifs with hlt'
                · rw [Nat.sub_self, Nat.add_zero]; omega
                · rw [Nat.add_zero]; omega)
        · -- `qHead = qTail`: pop next `idx' = idx - 1` from `order`
          rw [if_neg hlt]
          have hqh_eq : qh = qt := by omega
          have hidx_pos : 0 < idx := by omega
          rw [if_pos hidx_pos]
          set v : Fin n := ⟨order.getD (idx - 1) 0, hdfs.order_lt (idx - 1) (by omega)⟩
          have hv_eq : order.getD (idx - 1) 0 = v.val := rfl
          by_cases hav : ass.getD v.val 0 = 0
          · -- Start new SCC `nc` seeded at `v`!
            rw [if_pos hav]
            have hqt_lt_n : qt < n := by
              by_contra hge
              have hqt_eq : qt = n := by omega
              have hsurj : Function.Surjective
                  (fun j : Fin n => (⟨q.getD j.val 0, hqlt j.val (by omega)⟩ : Fin n)) :=
                Finite.injective_iff_surjective.mp
                  (fun a b h => Fin.ext (hqinj a.val b.val (by omega) (by omega) (congrArg Fin.val h)))
              obtain ⟨j, hj⟩ := hsurj v
              have := (hass v).mpr ⟨j.val, by omega, congrArg Fin.val hj⟩; omega
            have hv_not_in : ∀ j < qt, q.getD j 0 ≠ v.val := fun j hj hEq => by
              have := (hass v).mpr ⟨j, hj, hEq⟩; omega
            have hq_set : ∀ j < qt, (q.set qt v.val).getD j 0 = q.getD j 0 := fun j hj => by
              rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega),
                ← List.getD_eq_getElem?_getD]
            let seedOf' : ℕ → Fin n := fun c => if c = nc then v else seedOf c
            refine ih (idx - 1) qh (qt + 1) (bwdOff.getD v.val 0) (nc + 1)
              (ass.set v.val 1) (comp.set v.val nc) (q.set qt v.val) seedOf'
              (by simp [hal]) (by simp [hcl]) (by simp [hql])
              (by omega) (by omega) (by omega) (by omega)
              (fun u => by
                by_cases hu : u = v
                · subst hu; rw [getD_set_self _ _ _ _ (by rw [hal]; exact v.isLt)]; right; rfl
                · rw [getD_set_ne _ _ _ _ _ (fun h => hu (Fin.ext h.symm))]; exact h01 u)
              (fun j hj => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
                · rw [hq_set j hj']; exact hqlt j hj'
                · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hql]; exact hqt_lt_n),
                    Option.getD_some]; exact v.isLt)
              (fun j1 j2 h1 h2 hEq => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with h1' | h1e
                · rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2' | h2e
                  · rw [hq_set j1 h1', hq_set j2 h2'] at hEq; exact hqinj j1 j2 h1' h2' hEq
                  · subst j2
                    rw [hq_set j1 h1', getD_set_self _ _ _ _ (by rw [hql]; exact hqt_lt_n)] at hEq
                    exact absurd hEq (hv_not_in j1 h1')
                · subst j1
                  rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h2' | h2e
                  · rw [hq_set j2 h2', getD_set_self _ _ _ _ (by rw [hql]; exact hqt_lt_n)] at hEq
                    exact absurd hEq.symm (hv_not_in j2 h2')
                  · exact h2e.symm)
              (fun u => by
                by_cases hu : u = v
                · subst hu; rw [getD_set_self _ _ _ _ (by rw [hal]; exact v.isLt)]
                  exact ⟨fun _ => ⟨qt, Nat.lt_succ_self qt, by
                    rw [getD_set_self _ _ _ _ (by rw [hql]; exact hqt_lt_n)]⟩, fun _ => rfl⟩
                · have hne : v.val ≠ u.val := fun h => hu (Fin.ext h.symm)
                  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne hne,
                    ← List.getD_eq_getElem?_getD, hass u]
                  constructor
                  · rintro ⟨j, hj, hqj⟩; exact ⟨j, Nat.lt_succ_of_lt hj, by rw [hq_set j hj]; exact hqj⟩
                  · rintro ⟨j, hj, hqj⟩
                    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | rfl
                    · exact ⟨j, hj', by rw [← hq_set j hj']; exact hqj⟩
                    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by rw [hql]; exact hqt_lt_n),
                        Option.getD_some] at hqj
                      exact absurd hqj hne)
              (fun k hk1 hk2 => by
                by_cases hk : k = idx - 1
                · subst hk; rw [hv_eq, List.getD_eq_getElem?_getD,
                    List.getElem?_set_self (by rw [hal]; exact v.isLt), Option.getD_some]
                · have h := hord_ass k (by omega) hk2
                  by_cases heq : v.val = order.getD k 0
                  · rw [← heq, List.getD_eq_getElem?_getD,
                      List.getElem?_set_self (by rw [hal]; exact v.isLt), Option.getD_some]
                  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne heq,
                      ← List.getD_eq_getElem?_getD]; exact h)
              (fun c hc => by
                rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc' | rfl
                · have hsc := hseed c hc'
                  have hne : v.val ≠ (seedOf c).val := fun h => by
                    have : v = seedOf c := Fin.ext h; rw [this] at hav; omega
                  dsimp only [seedOf']; rw [if_neg (by omega)]
                  rw [getD_set_ne _ _ _ _ _ hne, getD_set_ne _ _ _ _ _ hne]
                  exact hsc
                · dsimp only [seedOf']; rw [if_pos rfl]
                  rw [getD_set_self _ _ _ _ (by rw [hal]; exact v.isLt),
                    getD_set_self _ _ _ _ (by rw [hcl]; exact v.isLt)]
                  exact ⟨rfl, rfl⟩)
              (fun u hu => by
                by_cases huv : u = v
                · subst huv; dsimp only
                  rw [getD_set_self _ _ _ _ (by rw [hcl]; exact v.isLt)]
                  dsimp only [seedOf']; rw [if_pos rfl]
                  exact ⟨Nat.lt_succ_self nc, Reachable.refl v, le_rfl⟩
                · have hne : v.val ≠ u.val := fun h => huv (Fin.ext h.symm)
                  rw [getD_set_ne _ _ _ _ _ hne] at hu
                  have hcu := hcomp u hu
                  dsimp only
                  rw [getD_set_ne _ _ _ _ _ hne]
                  dsimp only [seedOf']; rw [if_neg (by omega)]
                  exact ⟨Nat.lt_succ_of_lt hcu.1, hcu.2.1, hcu.2.2⟩)
              (fun _ => by
                have hqq : (q.set qt v.val).getD qh 0 = v.val := by
                  rw [hqh_eq, getD_set_self _ _ _ _ (by rw [hql]; exact hqt_lt_n)]
                rw [hqq]
                refine ⟨Nat.succ_pos nc, le_rfl, hcsr.off_mono v, fun j hj1 hj2 => ?_, fun u hu0 => ?_⟩
                · have hjeq : j = qt := by omega
                  subst hjeq
                  rw [getD_set_self _ _ _ _ (by rw [hql]; exact hqt_lt_n),
                    getD_set_self _ _ _ _ (by rw [hcl]; exact v.isLt)]; omega
                · have hne : u ≠ v := fun h => by
                    subst h; rw [getD_set_self _ _ _ _ (by rw [hal]; exact v.isLt)] at hu0
                    omega
                  rw [getD_set_ne _ _ _ _ _ (fun h => hne (Fin.ext h.symm))] at hu0
                  obtain ⟨k, hk, hok⟩ := hord_surj u
                  have hk_lt : k < idx - 1 := by
                    by_contra hge
                    by_cases hkeq : k = idx - 1
                    · subst hkeq; exact hne (Fin.ext hok.symm)
                    · have := hord_ass k (by omega) hk; rw [hok] at this; omega
                  have hlt_fin := hford k (idx - 1) hk (by omega) hk_lt
                  have hu_eq : (⟨order.getD k 0, hdfs.order_lt k hk⟩ : Fin n) = u := Fin.ext hok
                  rw [hu_eq] at hlt_fin
                  change fin u ≤ fin (seedOf' nc)
                  dsimp only [seedOf']; rw [if_pos rfl]
                  exact hlt_fin.le)
              (fun j hj p hp1 hp2 => by
                rw [hq_set j (by omega)] at hp1 hp2 ⊢
                have h := hclosed_done j hj p hp1 hp2
                have hne1 : v.val ≠ tails.getD (bwdAdj.getD p 0) 0 := fun hEq => by
                  rw [hEq] at hav; omega
                have hne2 : v.val ≠ q.getD j 0 := (hv_not_in j (by omega)).symm
                dsimp only
                rw [getD_set_ne _ _ _ _ _ hne1, getD_set_ne _ _ _ _ _ hne1,
                  getD_set_ne _ _ _ _ _ hne2]
                exact h)
              (fun _ _ hp1 hp2 => by
                have hqq : (q.set qt v.val).getD qh 0 = v.val := by
                  rw [hqh_eq, List.getD_eq_getElem?_getD,
                    List.getElem?_set_self (by rw [hql]; exact hqt_lt_n), Option.getD_some]
                rw [hqq] at hp1; omega)
              (by
                dsimp only [doneEdges] at hpot ⊢
                rw [if_neg hlt] at hpot
                rw [if_pos (by omega)]
                have hqq : (q.set qt v.val).getD qh 0 = v.val := by
                  rw [hqh_eq, List.getD_eq_getElem?_getD,
                    List.getElem?_set_self (by rw [hql]; exact hqt_lt_n), Option.getD_some]
                rw [hqq, Nat.sub_self, Nat.add_zero]
                have hmap : ((List.range qh).map fun j =>
                    bwdOff.getD ((q.set qt v.val).getD j 0 + 1) 0 -
                    bwdOff.getD ((q.set qt v.val).getD j 0) 0) =
                    ((List.range qh).map fun j =>
                      bwdOff.getD (q.getD j 0 + 1) 0 - bwdOff.getD (q.getD j 0) 0) :=
                  List.map_congr_left fun j hj => by
                    have hj' : j < qh := List.mem_range.mp hj
                    rw [hq_set j (by omega)]
                rw [hmap]; omega)
          · -- Already assigned `order[idx - 1]`: just decrement `idx`
            rw [if_neg hav]
            have hav1 : ass.getD v.val 0 = 1 := by rcases h01 v with h | h <;> omega
            refine ih (idx - 1) qh qt ce nc ass comp q seedOf
              hal hcl hql (by omega) hqht hqn hncqt h01 hqlt hqinj hass
              (fun k hk1 hk2 => by
                by_cases hk : k = idx - 1
                · subst hk; exact hav1
                · exact hord_ass k (by omega) hk2)
              hseed hcomp (fun h => by omega) hclosed_done (fun h => by omega)
              (by dsimp only [doneEdges] at hpot ⊢; rw [if_neg hlt] at hpot ⊢; omega)
  unfold kosarajuPass2; dsimp only [Countdown.output, kos2Rem]
  by_cases hn0 : n = 0
  · subst hn0
    simp only [List.replicate_zero]
    have h0 : Countdown.run kos2Flag kos2Step (2 * 0 + m)
        ((2 * 0 + m, 0, 0, 0, 0, 0), (bwdOff, bwdAdj, tails, order, [], [], [])) =
        ((2 * 0 + m, 0, 0, 0, 0, 0), (bwdOff, bwdAdj, tails, order, [], [], [])) := by
      cases m <;> simp [Countdown.run, kos2Flag]
    rw [h0]
    exact ⟨rfl, le_rfl, fun v => Fin.elim0 v, fun _ h => by dsimp only at h; omega,
      fun e => Fin.elim0 (G.tail e), fun u => Fin.elim0 u⟩
  · have hfin0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
    exact hinv (2 * n + m) n 0 0 0 0
      (List.replicate n 0) (List.replicate n 0) (List.replicate n 0) (fun _ => hfin0)
      List.length_replicate List.length_replicate List.length_replicate
      le_rfl le_rfl (Nat.zero_le _) le_rfl
      (fun v => by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact v.isLt),
          List.getElem_replicate]; left; rfl)
      (fun _ h => by omega) (fun _ _ h => by omega)
      (fun v => by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact v.isLt),
          List.getElem_replicate]; simp)
      (fun _ h1 h2 => by omega)
      (fun _ h => by omega)
      (fun v hv => by
        rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact v.isLt),
          List.getElem_replicate] at hv; omega)
      (fun h => by omega) (fun _ h => by omega) (fun h => by omega) (by simp)

/-! ## 3. Full Kosaraju SCC + Topological Order + Intra-SCC Mask (`sccTopo`, `sccTopoRegion`) -/

private def intraMaskEntry (z : ℕ × (List ℕ × List ℕ × List ℕ)) (e : ℕ) : ℕ :=
  if z.2.2.2.getD (z.2.1.getD e 0) 0 = z.2.2.2.getD (z.2.2.1.getD e 0) 0 then 1 else 0

private def intraMaskKeepFn (z : (ℕ × (List ℕ × List ℕ × List ℕ)) × ℕ) :
    ((ℕ × (List ℕ × List ℕ × List ℕ)) × ℕ) × ℕ :=
  (z, intraMaskEntry z.1 z.2)

private noncomputable def intraMaskKeepRegion :
    VerifiedRegion (fun z : (ℕ × (List ℕ × List ℕ × List ℕ)) × ℕ => (z, intraMaskEntry z.1 z.2)) :=
  (verified_action(intraMaskKeepFn)).congr (fun _ => rfl)

private noncomputable def intraMaskKeepTree :
    InvariantProgram intraMaskKeepRegion.plan.kernel := .infer _

private noncomputable def intraMaskKeepBound :
    OutputBound (fun z : (ℕ × (List ℕ × List ℕ × List ℕ)) × ℕ => (z, intraMaskEntry z.1 z.2)) :=
  Classical.choice
    (intraMaskKeepRegion.code.outputBound (ht := intraMaskKeepRegion.growth)
      intraMaskKeepRegion.plan.correct)

private noncomputable def intraMaskPlan :
    Algorithm (fun z : ℕ × (List ℕ × List ℕ × List ℕ) =>
      (z, (List.range z.1).map (intraMaskEntry z))) :=
  OwnedTabulate.plan intraMaskEntry intraMaskKeepRegion.plan Prod.fst

private instance : Growth intraMaskPlan.cost := by
  letI := intraMaskKeepRegion.growth
  change Growth (fun z : ℕ × (List ℕ × List ℕ × List ℕ) =>
    z.1 + 1 + OwnedTabulate.traverseWork intraMaskEntry intraMaskKeepRegion.plan Prod.fst z)
  unfold OwnedTabulate.traverseWork; infer_instance

private noncomputable def intraMaskTree : InvariantProgram intraMaskPlan.kernel :=
  OwnedTabulate.tree intraMaskEntry intraMaskKeepRegion.plan Prod.fst
    intraMaskKeepRegion.code intraMaskKeepTree intraMaskKeepBound

private noncomputable def intraMaskTabRegion :
    VerifiedRegion (fun z : ℕ × (List ℕ × List ℕ × List ℕ) =>
      (z, (List.range z.1).map (intraMaskEntry z))) :=
  VerifiedRegion.ofPlan intraMaskPlan (compile_invariant_region(intraMaskTree))

/-- Build `intraMask[e] = if comp[tails[e]] = comp[heads[e]] then 1 else 0` (`length = m`),
retaining `comp`. -/
def buildIntraMaskKeep (z : ℕ × (List ℕ × List ℕ × List ℕ)) : List ℕ × List ℕ :=
  (z.2.2.2, (List.range z.1).map (intraMaskEntry z))

private noncomputable def buildIntraMaskKeepRegion : VerifiedRegion buildIntraMaskKeep :=
  (intraMaskTabRegion.thenDo
    (verified_moving_action (fun z : (ℕ × (List ℕ × List ℕ × List ℕ)) × List ℕ =>
      (z.1.2.2.2, z.2)))).congr (fun _ => rfl)

private theorem buildIntraMaskKeepRegion_cost (z : ℕ × (List ℕ × List ℕ × List ℕ)) :
    buildIntraMaskKeepRegion.plan.cost z = 6 * z.1 + 5 := by
  have hc : intraMaskTabRegion.plan.cost z = 6 * z.1 + 4 := by
    change (OwnedTabulate.plan intraMaskEntry intraMaskKeepRegion.plan Prod.fst).cost z = _
    rw [OwnedTabulate.plan_cost]
    unfold OwnedTabulate.traverseWork
    have hkeep : ∀ w, intraMaskKeepRegion.plan.cost w = 1 := fun _ => rfl
    simp only [hkeep, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]
    omega
  change intraMaskTabRegion.plan.cost z + 1 = 6 * z.1 + 5
  omega

/-- Output of `sccTopo`: `(numComps, (comp, intraMask))`. -/
abbrev SccTopoOut := ℕ × (List ℕ × List ℕ)

/-- Full Kosaraju SCC + topological order + intra-SCC arc mask on a `FlatGraph`. -/
def sccTopo (g : FlatGraph) : SccTopoOut :=
  let n := g.1.1
  let m := g.1.2
  let tails := g.2.1
  let heads := g.2.2
  let fwd := buildFlatCSR ((n, m), tails)
  let bwd := buildFlatCSR ((n, m), heads)
  let order := dfsPass1 ((n, m), (fwd.1, fwd.2, heads))
  let k2 := kosarajuPass2 ((n, m), (bwd.1, bwd.2, tails, order))
  let im := (List.range m).map (intraMaskEntry (m, (tails, heads, k2.2)))
  (k2.1, (k2.2, im))


private noncomputable def topoClone3Region :
    VerifiedRegion (fun xs : List ℕ => (xs, (xs, xs))) :=
  ((copyNatListRegion.thenDo (copyNatListRegion.first (List ℕ))).thenDo
    (verified_moving_action (fun z : (List ℕ × List ℕ) × List ℕ => (z.1.1, (z.1.2, z.2))))).congr
    (fun _ => rfl)

private theorem topoClone3Region_cost (xs : List ℕ) :
    topoClone3Region.plan.cost xs = 14 * xs.length + 9 := by
  dsimp only [topoClone3Region]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, copyNatListRegion_cost]
  omega

private abbrev TopoStage0Out :=
  ((ℕ × ℕ) × List ℕ) × (((ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)))

private def topoStage0Fn (g : FlatGraph) : TopoStage0Out :=
  ((g.1, g.2.1), ((g.1, g.2.2), (g.1, (g.2.1, g.2.1, g.2.2, g.2.2))))

private noncomputable def topoStage0Region : VerifiedRegion topoStage0Fn :=
  (((((verified_moving_action (fun g : FlatGraph => (g.2.1, (g.1, g.2.2))))
      |>.thenDo (topoClone3Region.first ((ℕ × ℕ) × List ℕ)))
      |>.thenDo (verified_moving_action
        (fun z : (List ℕ × (List ℕ × List ℕ)) × ((ℕ × ℕ) × List ℕ) =>
          (z.2.2, (z.2.1, z.1)))))
      |>.thenDo (topoClone3Region.first ((ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ)))))
      |>.thenDo (verified_moving_action
        (fun z : (List ℕ × (List ℕ × List ℕ)) × ((ℕ × ℕ) × (List ℕ × (List ℕ × List ℕ))) =>
          (((z.2.1, z.2.2.1), ((z.2.1, z.1.1),
            (z.2.1, (z.2.2.2.1, z.2.2.2.2, z.1.2.1, z.1.2.2)))) : TopoStage0Out))))
      |>.congr (fun _ => rfl)

private theorem topoStage0Region_cost (g : FlatGraph) :
    topoStage0Region.plan.cost g = 14 * g.2.1.length + 14 * g.2.2.length + 21 := by
  dsimp only [topoStage0Region]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, topoClone3Region_cost]
  omega

private abbrev TopoStage2Out :=
  (List ℕ × List ℕ) × ((List ℕ × List ℕ) × ((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)))

private def topoStage2Fn (x : TopoStage0Out) : TopoStage2Out :=
  (buildFlatCSR x.2.1, (buildFlatCSR x.1, x.2.2))

private noncomputable def topoStage2Region : VerifiedRegion topoStage2Fn :=
  ((buildFlatCSRRegion.first
      (((ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ))))
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) ×
          (((ℕ × ℕ) × List ℕ) × ((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ))) =>
        (z.2.1, (z.1, z.2.2))))
    |>.thenDo (buildFlatCSRRegion.first
      ((List ℕ × List ℕ) × ((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ)))))
    |>.congr (fun _ => rfl)

private theorem topoStage2Region_cost (x : TopoStage0Out) :
    topoStage2Region.plan.cost x =
      buildFlatCSRRegion.plan.cost x.1 + 1 + buildFlatCSRRegion.plan.cost x.2.1 := by
  dsimp only [topoStage2Region]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]

private abbrev TopoStage3Out :=
  List ℕ × ((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))

private def topoStage3Fn (z : TopoStage2Out) : TopoStage3Out :=
  (dfsPass1 (z.2.2.1, (z.2.1.1, z.2.1.2, z.2.2.2.2.2.1)),
   (z.2.2.1, (z.1.1, z.1.2, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.2)))

private noncomputable def topoStage3Region : VerifiedRegion topoStage3Fn :=
  ((verified_moving_action
      (fun z : TopoStage2Out =>
        (((z.2.2.1, (z.2.1.1, z.2.1.2, z.2.2.2.2.2.1)) : Dfs1In),
          (z.2.2.1, (z.1.1, z.1.2, z.2.2.2.1, z.2.2.2.2.1, z.2.2.2.2.2.2)))))
    |>.thenDo (dfsPass1Region.first
      ((ℕ × ℕ) × (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ))))
    |>.congr (fun _ => rfl)

private theorem topoStage3Region_cost (z : TopoStage2Out) :
    topoStage3Region.plan.cost z =
      1 + dfsPass1Region.plan.cost (z.2.2.1, (z.2.1.1, z.2.1.2, z.2.2.2.2.2.1)) := by
  dsimp only [topoStage3Region]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost]

private def topoStage4Fn (z : TopoStage3Out) : SccTopoOut :=
  let k2 := kosarajuPass2 (z.2.1, (z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.1))
  let im := (List.range z.2.1.2).map
    (intraMaskEntry (z.2.1.2, (z.2.2.2.2.2.1, z.2.2.2.2.2.2, k2.2)))
  (k2.1, (k2.2, im))

private noncomputable def topoStage4Region : VerifiedRegion topoStage4Fn :=
  ((verified_moving_action
      (fun z : TopoStage3Out =>
        (((z.2.1, (z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.1)) : Kos2In),
          (z.2.1.2, (z.2.2.2.2.2.1, z.2.2.2.2.2.2)))))
    |>.thenDo (kosarajuPass2Region.first (ℕ × (List ℕ × List ℕ)))
    |>.thenDo (verified_moving_action
      (fun z : (ℕ × List ℕ) × (ℕ × (List ℕ × List ℕ)) =>
        ((z.2.1, (z.2.2.1, z.2.2.2, z.1.2)), z.1.1)))
    |>.thenDo (buildIntraMaskKeepRegion.first ℕ)
    |>.thenDo (verified_moving_action
      (fun z : (List ℕ × List ℕ) × ℕ => (z.2, z.1))))
    |>.congr (fun _ => rfl)

private theorem topoStage4Region_cost (z : TopoStage3Out) :
    topoStage4Region.plan.cost z ≤
      kosarajuPass2Region.plan.cost (z.2.1, (z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, z.1)) +
        6 * z.2.1.2 + 15 := by
  dsimp only [topoStage4Region]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost, VerifiedRegion.first_cost,
    VerifiedRegion.action_cost, buildIntraMaskKeepRegion_cost]
  omega

/-- Compiled `O(n + m + 1)` region computing `sccTopo`. -/
noncomputable def sccTopoRegion : VerifiedRegion sccTopo :=
  (topoStage0Region
    |>.thenDo topoStage2Region
    |>.thenDo topoStage3Region
    |>.thenDo topoStage4Region).congr (fun _ => rfl)

theorem sccTopoRegion_cost (g : FlatGraph) :
    sccTopoRegion.plan.cost g ≤
      120 * g.1.1 + 50 * g.1.2 + 15 * g.2.1.length + 15 * g.2.2.length + 200 := by
  dsimp only [sccTopoRegion]
  simp only [VerifiedRegion.congr_cost, VerifiedRegion.thenDo_cost,
    topoStage0Region_cost, topoStage2Region_cost, topoStage3Region_cost]
  have h4 := topoStage4Region_cost (topoStage3Fn (topoStage2Fn (topoStage0Fn g)))
  dsimp only [topoStage0Fn, topoStage2Fn, topoStage3Fn] at h4 ⊢
  have hf := buildFlatCSRRegion_cost (g.1, g.2.1)
  have hb := buildFlatCSRRegion_cost (g.1, g.2.2)
  have hd := dfsPass1Region_cost
    (g.1, ((buildFlatCSR (g.1, g.2.1)).1, (buildFlatCSR (g.1, g.2.1)).2, g.2.2))
  have hk := kosarajuPass2Region_cost
    (g.1, ((buildFlatCSR (g.1, g.2.2)).1, (buildFlatCSR (g.1, g.2.2)).2,
      g.2.1, dfsPass1 (g.1, ((buildFlatCSR (g.1, g.2.1)).1, (buildFlatCSR (g.1, g.2.1)).2, g.2.2))))
  have hflen : (buildFlatCSR (g.1, g.2.1)).1.length = g.1.1 + 1 :=
    buildFlatCSR_off_len (g.1, g.2.1)
  rw [hflen] at hd
  dsimp only at hf hb hd hk h4 ⊢
  omega

theorem sccTopo_numComps_le (g : FlatGraph) : (sccTopo g).1 ≤ g.1.1 := by
  unfold sccTopo kosarajuPass2; dsimp only [Countdown.output, kos2Rem]
  have hle : ∀ (k : ℕ) (s : Kos2State),
      (Countdown.run kos2Flag kos2Step k s).1.2.2.2.2.2 ≤ s.1.2.2.2.2.2 + s.1.2.1 := by
    intro k; induction k with
    | zero => intro s; simp only [Countdown.run]; omega
    | succ k ih =>
      intro s; rw [Countdown.run]
      by_cases hd : s.1.2.1 = 0 ∧ s.1.2.2.1 = s.1.2.2.2.1
      · have hfl : kos2Flag s ≠ 0 := by unfold kos2Flag; rw [if_pos hd]; decide
        rw [if_neg hfl]; omega
      · have hfl : kos2Flag s = 0 := by unfold kos2Flag; rw [if_neg hd]
        rw [if_pos hfl]
        have hstep : (kos2Step s).1.2.2.2.2.2 + (kos2Step s).1.2.1 ≤
            s.1.2.2.2.2.2 + s.1.2.1 := by
          unfold kos2Step; dsimp only; split_ifs <;> dsimp only <;> omega
        exact (ih (kos2Step s)).trans hstep
  have h := hle (2 * g.1.1 + g.1.2)
    ((2 * g.1.1 + g.1.2, g.1.1, 0, 0, 0, 0),
     ((buildFlatCSR ((g.1.1, g.1.2), g.2.2)).1, (buildFlatCSR ((g.1.1, g.1.2), g.2.2)).2, g.2.1,
      dfsPass1 ((g.1.1, g.1.2),
        ((buildFlatCSR ((g.1.1, g.1.2), g.2.1)).1, (buildFlatCSR ((g.1.1, g.1.2), g.2.1)).2, g.2.2)),
      List.replicate g.1.1 0, List.replicate g.1.1 0, List.replicate g.1.1 0))
  dsimp only at h; omega

theorem sccTopo_intra_len (g : FlatGraph) : (sccTopo g).2.2.length = g.1.2 := by
  unfold sccTopo; simp

/-- Complete specification of `sccTopo`. -/
structure SccTopoSpec {n m : ℕ} (G : Digraph n m) (out : SccTopoOut) : Prop where
  numComps_le : out.1 ≤ n
  comp_len : out.2.1.length = n
  intra_len : out.2.2.length = m
  comp_lt : ∀ v : Fin n, out.2.1.getD v.val 0 < out.1
  comp_nonempty : ∀ c < out.1, ∃ v : Fin n, out.2.1.getD v.val 0 = c
  topo : ∀ e : Fin m, out.2.1.getD (G.tail e).val 0 ≤ out.2.1.getD (G.head e).val 0
  equiv_iff : ∀ u v : Fin n,
    out.2.1.getD u.val 0 = out.2.1.getD v.val 0 ↔ Reachable G u v ∧ Reachable G v u
  intra_iff : ∀ e : Fin m,
    out.2.2.getD e.val 0 = 1 ↔ out.2.1.getD (G.tail e).val 0 = out.2.1.getD (G.head e).val 0
  intra_01 : ∀ e : Fin m, out.2.2.getD e.val 0 = 0 ∨ out.2.2.getD e.val 0 = 1

theorem sccTopo_spec {n m : ℕ} (G : Digraph n m) (g : FlatGraph) (hg : FlatGraphSpec G g) :
    SccTopoSpec G (sccTopo g) := by
  unfold sccTopo; dsimp only
  rw [hg.n_eq, hg.m_eq]
  have hfwd := buildFlatCSR_spec g.2.1 G.tail hg.tail_eq
  have hbwd := buildFlatCSR_spec g.2.2 G.head hg.head_eq
  have hdfs := dfsPass1_spec G _ _ g.2.2 hfwd hg.head_eq
  have hk2 := kosarajuPass2_spec G _ _ g.2.1 _ hbwd hg.tail_eq hdfs
  refine ⟨hk2.numComps_le, hk2.comp_len, by simp, hk2.comp_lt, hk2.comp_nonempty,
    hk2.topo, hk2.equiv_iff, ?_, ?_⟩
  · intro e
    rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_map, List.getElem_range]
    unfold intraMaskEntry; dsimp only
    rw [hg.tail_eq e, hg.head_eq e]
    split_ifs with h
    · exact ⟨fun _ => h, fun _ => rfl⟩
    · exact ⟨fun h0 => absurd h0 (by decide), fun heq => absurd heq h⟩
  · intro e
    rw [List.getD_eq_getElem _ _ (by simp [e.isLt]), List.getElem_map, List.getElem_range]
    unfold intraMaskEntry; dsimp only
    split_ifs <;> simp

theorem scc_topological_order {n m : ℕ} (G : Digraph n m) (g : FlatGraph) (hg : FlatGraphSpec G g)
    (e : Fin m) :
    (sccTopo g).2.1.getD (G.tail e).val 0 ≤ (sccTopo g).2.1.getD (G.head e).val 0 :=
  (sccTopo_spec G g hg).topo e

theorem scc_mutually_reachable_iff {n m : ℕ} (G : Digraph n m) (g : FlatGraph)
    (hg : FlatGraphSpec G g) (u v : Fin n) :
    (sccTopo g).2.1.getD u.val 0 = (sccTopo g).2.1.getD v.val 0 ↔
      Reachable G u v ∧ Reachable G v u :=
  (sccTopo_spec G g hg).equiv_iff u v

end BlockFlow.Word.DirectedSpectral
