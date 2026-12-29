import Formalgo.Algorithms.Flow.LLMUnchecked.MaxFlow.Codec
import BlockFlow.MaxFlow.Public.Allocation
import BlockFlow.MaxFlow.Public.Trials
import MachineKit.VerifiedWord

set_option linter.all false

/-! # Unchecked proof bridge for `Formalgo.Algorithms.MaxFlow`

LLM-generated; not checked by a human.

Connects `BlockFlow.MaxFlow.Public.Setup.allocation` (via `s.region.code.certificate`,
`Certificate.prependList`, and `MachineKit.ChannelWord.solvableZeroError_of_certificate`) to the
public `SolvableZeroError` theorem in `Formalgo.Algorithms.MaxFlow.Statement`.
-/

set_option linter.style.longLine false

namespace Formalgo.Algorithms.Flow.LLMUnchecked.MaxFlow

open Formalgo Formalgo.Lib.IR Formalgo.Lib.IR.ChannelCompile
open MachineKit.Portable MachineKit.ChannelWord
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.Flow.LLMUnchecked.MaxFlow.Codec
open BlockFlow.MaxFlow.Public

/-- Local copy of `MaxFlow.netIn` (avoids circular import with `Statement.lean`). -/
noncomputable def netIn' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) (f : Fin m → ℕ)
    (v : Fin n) : ℤ :=
  open Classical in
  ∑ e : G.edgeSet, ((if (G.endpoints e).2 = v then (f e.1 : ℤ) else 0) -
    (if (G.endpoints e).1 = v then (f e.1 : ℤ) else 0))

/-- Local copy of `MaxFlow.Feasible`. -/
def Feasible' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) (cap : G.edgeSet → ℕ)
    (s t : Fin n) (f : Fin m → ℕ) : Prop :=
  (∀ e : G.edgeSet, f e.1 ≤ cap e) ∧ ∀ v, v ≠ s → v ≠ t → netIn' G f v = 0

/-- Local copy of `MaxFlow.cutCapacity`. -/
noncomputable def cutCapacity' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cap : G.edgeSet → ℕ) (S : Set (Fin n)) : ℕ :=
  open Classical in
  ∑ e : G.edgeSet, if (G.endpoints e).1 ∈ S ∧ (G.endpoints e).2 ∉ S then cap e else 0

/-- Local copy of `MaxFlow.maximumFlow.valid`. -/
def validSpec : PubInput → PubOutput → Prop
  | ⟨n, m, G, cap, s, t⟩, output =>
    G.vertexSet = Set.univ → G.edgeSet = Set.univ →
    ∀ (hs : s < n) (ht : t < n), s ≠ t →
      ∃ f : Fin m → ℕ, output = ⟨m, f⟩ ∧
        Feasible' G cap ⟨s, hs⟩ ⟨t, ht⟩ f ∧
        ∀ g, Feasible' G cap ⟨s, hs⟩ ⟨t, ht⟩ g → netIn' G g ⟨t, ht⟩ ≤ netIn' G f ⟨t, ht⟩

/-- Construct the internal `Network` from a valid `PubInput`. -/
private def mkNetwork {n m : ℕ} {G : MultiDigraph (Fin n) (Fin m)} (cap : G.edgeSet → ℕ)
    {s t : ℕ} (hE : G.edgeSet = Set.univ) (hs : s < n) (ht : t < n) (hne : s ≠ t) :
    Formalgo.Algorithms.MaxFlow.Network where
  n := n
  m := m
  tail i := (G.endpoints ⟨i, hE ▸ Set.mem_univ i⟩).1
  head i := (G.endpoints ⟨i, hE ▸ Set.mem_univ i⟩).2
  capacity i := cap ⟨i, hE ▸ Set.mem_univ i⟩
  source := ⟨s, hs⟩
  sink := ⟨t, ht⟩
  distinct := fun h => hne (congrArg Fin.val h)

private theorem capMax_eq_sup {n m : ℕ} {G : MultiDigraph (Fin n) (Fin m)} (cap : G.edgeSet → ℕ)
    {s t : ℕ} (hE : G.edgeSet = Set.univ) :
    capMaxOf ⟨n, m, G, cap, s, t⟩ =
      Finset.univ.sup (fun i : Fin m => cap ⟨i, hE ▸ Set.mem_univ i⟩) := by
  classical
  unfold capMaxOf
  rw [dif_pos hE]
  have hfold : ∀ (l : List ℕ) (acc : ℕ), l.foldl max acc = max acc (l.foldr max 0) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons a rest ih =>
      intro acc
      simp only [List.foldl_cons, List.foldr_cons, ih]
      omega
  rw [hfold, Nat.zero_max]
  apply le_antisymm
  · suffices ∀ (l : List ℕ) (B : ℕ), (∀ v ∈ l, v ≤ B) → l.foldr max 0 ≤ B from
      this _ _ fun v hv => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
        exact Finset.le_sup (f := fun j : Fin m => cap ⟨j, hE ▸ Set.mem_univ j⟩) (Finset.mem_univ i)
    intro l B hl
    induction l with
    | nil => exact Nat.zero_le B
    | cons a rest ih =>
      simp only [List.foldr_cons]
      exact max_le (hl a List.mem_cons_self) (ih fun v hv => hl v (List.mem_cons_of_mem _ hv))
  · refine Finset.sup_le fun i _ => ?_
    suffices ∀ (l : List ℕ) (v : ℕ), v ∈ l → v ≤ l.foldr max 0 from
      this _ _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    intro l v hv
    induction l with
    | nil => cases hv
    | cons a rest ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact le_max_left _ _
      · exact (ih hv').trans (le_max_right _ _)

private theorem capMax_eq_univ_sup {n m : ℕ} {G : MultiDigraph (Fin n) (Fin m)} (cap : G.edgeSet → ℕ)
    {s t : ℕ} (hE : G.edgeSet = Set.univ) :
    capMaxOf ⟨n, m, G, cap, s, t⟩ = sSup (Set.range cap) := by
  classical
  rw [capMax_eq_sup cap hE]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hemp : Set.range cap = ∅ := Set.range_eq_empty_iff.mpr ⟨fun e => Fin.elim0 e.1⟩
    rw [hemp, csSup_empty]
    simp
  · apply le_antisymm
    · exact Finset.sup_le fun i _ =>
        le_csSup (Set.finite_range cap).bddAbove ⟨⟨i, hE ▸ Set.mem_univ i⟩, rfl⟩
    · let mkE : Fin m → G.edgeSet := fun i => ⟨i, hE ▸ Set.mem_univ i⟩
      let e0 : G.edgeSet := mkE ⟨0, hm⟩
      refine csSup_le ⟨cap e0, e0, rfl⟩ ?_
      rintro _ ⟨e, rfl⟩
      have he : e = mkE e.1 := Subtype.ext rfl
      rw [he]
      exact Finset.le_sup (f := fun i : Fin m => cap (mkE i)) (Finset.mem_univ e.1)

private theorem labelBits_eq_pack {n m : ℕ} {G : MultiDigraph (Fin n) (Fin m)} (cap : G.edgeSet → ℕ)
    {s t : ℕ} (hE : G.edgeSet = Set.univ) (hs : s < n) (ht : t < n) (hne : s ≠ t) :
    labelBitsOf ⟨n, m, G, cap, s, t⟩ =
      BlockFlow.MaxFlow.Pack.labelBits (instanceOf (mkNetwork cap hE hs ht hne)) := by
  classical
  unfold labelBitsOf BlockFlow.MaxFlow.Pack.labelBits BlockFlow.MaxFlow.Input.inputBits
    BlockFlow.MaxFlow.Input.capMax
  rw [capMax_eq_sup cap hE]
  simp only [instanceOf, mkNetwork, Nat.log2_eq_log_two]; rfl

private theorem tapeLen_eq_setup {A b n m : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (cap : G.edgeSet → ℕ) {s t : ℕ}
    (hV : G.vertexSet = Set.univ) (hE : G.edgeSet = Set.univ)
    (hs : s < n) (ht : t < n) (hne : s ≠ t) (hm : m ≠ 0) :
    tapeLenOf A b ⟨n, m, G, cap, s, t⟩ =
      Setup.length A b (instanceOf (mkNetwork cap hE hs ht hne)) := by
  have hv : isValidInput ⟨n, m, G, cap, s, t⟩ = true := by
    simp [isValidInput, hV, hE, hs, ht, hne]
  unfold tapeLenOf Setup.length
  rw [if_pos hv, if_neg hm, labelBits_eq_pack cap hE hs ht hne]
  rfl

private theorem netIn_eq_network {n m : ℕ} {G : MultiDigraph (Fin n) (Fin m)} (cap : G.edgeSet → ℕ)
    {s t : ℕ} (hE : G.edgeSet = Set.univ) (hs : s < n) (ht : t < n) (hne : s ≠ t)
    (f : Fin m → ℕ) (v : Fin n) :
    netIn' G f v = (mkNetwork cap hE hs ht hne).netIn f v := by
  classical
  unfold netIn' Formalgo.Algorithms.MaxFlow.Network.netIn
  let eEquiv : Fin m ≃ G.edgeSet :=
    { toFun := fun i => ⟨i, hE ▸ Set.mem_univ i⟩
      invFun := fun e => e.1
      left_inv := fun _ => rfl
      right_inv := fun e => Subtype.ext rfl }
  exact (Fintype.sum_equiv eEquiv _ _ fun _ => rfl).symm

private theorem feasible_iff_network {n m : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (cap : G.edgeSet → ℕ) {s t : ℕ} (hE : G.edgeSet = Set.univ) (hs : s < n) (ht : t < n)
    (hne : s ≠ t) (f : Fin m → ℕ) :
    Feasible' G cap ⟨s, hs⟩ ⟨t, ht⟩ f ↔ (mkNetwork cap hE hs ht hne).feasible f := by
  unfold Feasible' Formalgo.Algorithms.MaxFlow.Network.feasible
  constructor
  · rintro ⟨hcap, hcons⟩
    refine ⟨fun i => hcap ⟨i, hE ▸ Set.mem_univ i⟩, fun v hvs hvt => ?_⟩
    rw [← netIn_eq_network cap hE hs ht hne f v]
    exact hcons v hvs hvt
  · rintro ⟨hcap, hcons⟩
    refine ⟨fun e => ?_, fun v hvs hvt => ?_⟩
    · have he : (⟨e.1, by simp [hE]⟩ : G.edgeSet) = e := Subtype.ext rfl
      have hcap_eq : (mkNetwork cap hE hs ht hne).capacity e.1 = cap e := congrArg cap he
      rw [← hcap_eq]; exact hcap e.1
    · rw [netIn_eq_network cap hE hs ht hne f v]
      exact hcons v hvs hvt

private theorem cutCapacity_eq_network {n m : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (cap : G.edgeSet → ℕ) {s t : ℕ} (hE : G.edgeSet = Set.univ) (hs : s < n) (ht : t < n)
    (hne : s ≠ t) (S : Set (Fin n)) (Sf : Finset (Fin n)) (hSf : ∀ v, v ∈ Sf ↔ v ∈ S) :
    cutCapacity' G cap S = (mkNetwork cap hE hs ht hne).cutCapacity Sf := by
  classical
  unfold cutCapacity' Formalgo.Algorithms.MaxFlow.Network.cutCapacity
  let eEquiv : Fin m ≃ G.edgeSet :=
    { toFun := fun i => ⟨i, hE ▸ Set.mem_univ i⟩
      invFun := fun e => e.1
      left_inv := fun _ => rfl
      right_inv := fun e => Subtype.ext rfl }
  refine (Fintype.sum_equiv eEquiv _ _ fun i => ?_).symm
  change (if (G.endpoints ⟨i, hE ▸ Set.mem_univ i⟩).1 ∈ Sf ∧ (G.endpoints ⟨i, hE ▸ Set.mem_univ i⟩).2 ∉ Sf then
      cap ⟨i, hE ▸ Set.mem_univ i⟩ else 0) = _
  simp only [hSf, eEquiv, Equiv.coe_fn_mk]

set_option maxHeartbeats 600000 in
-- End-to-end max flow channel-machine bridge proof.
/-- Core near-linear zero-error maximum flow theorem parameterized over `spec` so `Statement.lean`
remains a 1-line wrapper with no circular imports. -/
theorem maxFlowInNearLinearTime
    (spec : IOSpec PubInput PubOutput)
    (hspec : ∀ x y, validSpec x y → spec.valid x y) :
    ∃ c k : ℕ, TDWordRAM.withDivision.randomized.SolvableLasVegasWithin spec
      (fun ⟨n, m, _, cap, _⟩ =>
        let U := sSup (Set.range cap)
        (c * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ k : ℕ)) := by
  classical
  let a : ℕ := 1
  obtain ⟨s, A, b, hs_a, hcov⟩ := Setup.allocation (2 * a)
  letI := s.region.growth
  let solCert : Certificate s.region.code.program
      ⟨fun z y => y = s.run z⟩ (MachineKit.Control.total s.region.plan.cost) :=
    s.region.code.certificate s.region.plan.correct
  let wrappedCert := Certificate.prependList solCert
  have hPrePoly0 : ∃ C d : ℕ, ∀ x : PubInput, WPre A b x + tapeLenOf A b x ≤ C * (inputMetric x + 2) ^ d :=
    WPre_poly A b
  obtain ⟨WPost, Cw, dw, hWPost1, hWPostPoly, hWPostBound⟩ :=
    Certificate.output_poly_bound
      (pre := preProg A b) (r := tapeLenOf A b)
      (innerIn := fun x => (metaOf x, innerGraphOf x))
      (WPre := WPre A b)
      (TPre := fun x => (40 + 10 * b) * ((Code.encode (Value := ℕ) x).length +
        (if tapeLenOf A b x = 0 then 0 else TDMachine.logInputSize x) + 1))
      (cPre := 40 + 10 * b)
      (fun _ => le_rfl)
      (preProg_exec A b)
      hPrePoly0
      wrappedCert
  have hPrePostPoly : ∃ C d : ℕ, ∀ x : PubInput,
      WPre A b x + WPost x + tapeLenOf A b x ≤ C * (inputMetric x + 2) ^ d := by
    obtain ⟨C1, d1, h1⟩ := hPrePoly0
    refine ⟨C1 + Cw, max d1 dw, fun x => ?_⟩
    have ha := (h1 x).trans (Nat.mul_le_mul_left C1
      (Nat.pow_le_pow_right (by omega) (le_max_left d1 dw)))
    have hb := (hWPostPoly x).trans (Nat.mul_le_mul_left Cw
      (Nat.pow_le_pow_right (by omega) (le_max_right d1 dw)))
    have hdist : (C1 + Cw) * (inputMetric x + 2) ^ max d1 dw =
        C1 * (inputMetric x + 2) ^ max d1 dw + Cw * (inputMetric x + 2) ^ max d1 dw := by ring
    omega
  obtain ⟨C0, d0, hBnd⟩ := s.bound_full A b hcov 1
  let Kinv := MachineKit.Control.total s.region.plan.cost ((2, 0, 1, []), []) + 100
  let logU : PubInput → ℕ := fun ⟨n, m, _, cap, _⟩ =>
    let U := sSup (Set.range cap)
    Nat.log 2 (n + m + U + 2) + 1
  let budget : PubInput → ℕ := fun x =>
    (x.1 + x.2.1 + 1) * (logU x) ^ (max d0 1)
  have hSolTimeBound : ∃ M : ℕ, ∀ x : PubInput,
      (∀ (bits : Fin (tapeLenOf A b x) → Fin 2),
        MachineKit.Control.total s.region.plan.cost (innerGraphOf x, List.ofFn fun i => (bits i).val) +
          4 * (metaOf x).length + 7 ≤ M * budget x) ∧
      (Code.encode (Value := ℕ) x).length + tapeLenOf A b x +
        (if tapeLenOf A b x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤ M * budget x := by
    refine ⟨(C0 + 1) * 25 ^ d0 + Kinv + 50, fun x => ?_⟩
    rcases x with ⟨n, m, G, cap, sv, tv⟩
    set x : PubInput := ⟨n, m, G, cap, sv, tv⟩
    have hlen_x : (Code.encode (Value := ℕ) x).length ≤ n + 4 * m + 8 := by
      rw [code_pubInput]
      dsimp only [x]
      have hv_le : G.vertexSet.toFinite.toFinset.card ≤ n := by
        have := Finset.card_le_univ G.vertexSet.toFinite.toFinset
        simpa [Fintype.card_fin] using this
      have he_le : G.edgeSet.toFinite.toFinset.card ≤ m := by
        have := Finset.card_le_univ G.edgeSet.toFinite.toFinset
        simpa [Fintype.card_fin] using this
      have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length =
          G.edgeSet.toFinite.toFinset.card := by
        rw [Finset.length_sort]
        refine Finset.card_bij (fun e _ => e.1) (fun e _ => (Set.Finite.mem_toFinset _).mpr e.2)
          (fun _ _ _ _ h => Subtype.ext h) (fun e he => ⟨⟨e, (Set.Finite.mem_toFinset _).mp he⟩, by simp, rfl⟩)
      have hep_len : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
          let p := G.endpoints e; [p.1.val, p.2.val]).flatten.length =
          2 * G.edgeSet.toFinite.toFinset.card := by
        rw [List.length_flatten, List.map_map]
        have hconst : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
            (List.length ∘ fun e => let p := G.endpoints e; [p.1.val, p.2.val])) =
            List.replicate G.edgeSet.toFinite.toFinset.card 2 := by
          apply List.ext_getElem (by rw [List.length_map, List.length_replicate, hcardSub])
          intro i hi _; simp
        rw [hconst, List.sum_replicate, smul_eq_mul]; omega
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        Finset.length_sort, hep_len, hcardSub]; omega
    have hlog1 : 1 ≤ logU x := Nat.succ_pos _
    have hpow_ge1 : 1 ≤ (logU x) ^ max d0 1 := Nat.pow_pos hlog1
    have hpow_lin : logU x ≤ (logU x) ^ max d0 1 := by
      have := Nat.pow_le_pow_right hlog1 (le_max_right d0 1)
      simpa only [pow_one] using this
    have hb_ge_nm : n + m + 1 ≤ budget x := by
      dsimp only [budget]
      exact Nat.le_mul_of_pos_right _ hpow_ge1
    have hb_ge_log : logU x ≤ budget x := by
      dsimp only [budget]
      calc logU x ≤ (logU x) ^ max d0 1 := hpow_lin
        _ ≤ (n + m + 1) * (logU x) ^ max d0 1 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    by_cases hval : isValidInput x = true ∧ m ≠ 0
    · obtain ⟨hvalT, hm0⟩ := hval
      obtain ⟨hV, hE, hs_lt, ht_lt, hst_ne⟩ :
          G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ ∧ sv < n ∧ tv < n ∧ sv ≠ tv := by
        simpa [isValidInput, x] using hvalT
      let net := mkNetwork cap hE hs_lt ht_lt hst_ne
      let P := instanceOf net
      have hU_eq : capMaxOf x = sSup (Set.range cap) := capMax_eq_univ_sup cap hE
      have hlbl_le : BlockFlow.MaxFlow.Pack.labelBits P + 1 ≤ 25 * logU x := by
        rw [← labelBits_eq_pack cap hE hs_lt ht_lt hst_ne]
        unfold labelBitsOf
        dsimp only [x]
        rw [hU_eq]
        set U := sSup (Set.range cap)
        have hlgN : Nat.log 2 n ≤ Nat.log 2 (n + m + U + 2) := Nat.log_mono_right (by omega)
        have hcl_le : ∀ a : ℕ, Nat.clog 2 a ≤ Nat.log 2 a + 1 := fun a =>
          (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (Nat.lt_pow_succ_log_self (by decide) a).le
        have h3m : Nat.log 2 (3 * m + 4) ≤ Nat.log 2 (n + m + U + 2) + 2 := by
          have h1 : 3 * m + 4 ≤ 4 * (n + m + U + 2) := by omega
          have h2 : Nat.log 2 (3 * m + 4) ≤ Nat.log 2 (4 * (n + m + U + 2)) := Nat.log_mono_right h1
          have h3 : 4 * (n + m + U + 2) < 2 ^ (Nat.log 2 (n + m + U + 2) + 3) := by
            have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + m + U + 2)
            rw [show Nat.log 2 (n + m + U + 2) + 3 = (Nat.log 2 (n + m + U + 2) + 1) + 2 by omega,
              pow_add]; omega
          have h4 := Nat.log_lt_of_lt_pow (by omega : 4 * (n + m + U + 2) ≠ 0) h3
          omega
        have hU3 : Nat.log 2 (U + 3) ≤ Nat.log 2 (n + m + U + 2) + 1 := by
          have h1 : U + 3 ≤ 2 * (n + m + U + 2) := by omega
          have h2 : Nat.log 2 (U + 3) ≤ Nat.log 2 (2 * (n + m + U + 2)) := Nat.log_mono_right h1
          have h3 : 2 * (n + m + U + 2) < 2 ^ (Nat.log 2 (n + m + U + 2) + 2) := by
            have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + m + U + 2)
            rw [show Nat.log 2 (n + m + U + 2) + 2 = (Nat.log 2 (n + m + U + 2) + 1) + 1 by omega,
              pow_add]; omega
          have h4 := Nat.log_lt_of_lt_pow (by omega : 2 * (n + m + U + 2) ≠ 0) h3
          omega
        have hclM := hcl_le (3 * m + 4)
        have hclU := hcl_le (U + 3)
        change max (Nat.log 2 n + 1) (4 + 3 * Nat.clog 2 (3 * m + 4) + Nat.clog 2 (U + 3)) + 1 ≤
          25 * (Nat.log 2 (n + m + U + 2) + 1)
        omega
      have hmainB : (m + 1) * (C0 * (BlockFlow.MaxFlow.Pack.labelBits P + 1) ^ d0) ≤
          C0 * 25 ^ d0 * budget x := by
        have hpow : (BlockFlow.MaxFlow.Pack.labelBits P + 1) ^ d0 ≤
            25 ^ d0 * (logU x) ^ max d0 1 := by
          calc (BlockFlow.MaxFlow.Pack.labelBits P + 1) ^ d0
              ≤ (25 * logU x) ^ d0 := Nat.pow_le_pow_left hlbl_le d0
            _ = 25 ^ d0 * (logU x) ^ d0 := Nat.mul_pow _ _ _
            _ ≤ 25 ^ d0 * (logU x) ^ max d0 1 :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (le_max_left d0 1))
        calc (m + 1) * (C0 * (BlockFlow.MaxFlow.Pack.labelBits P + 1) ^ d0)
            ≤ (n + m + 1) * (C0 * (25 ^ d0 * (logU x) ^ max d0 1)) :=
              Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left C0 hpow)
          _ = C0 * 25 ^ d0 * budget x := by dsimp only [budget]; ring
      have hlogIn : TDMachine.logInputSize x ≤ 4 * logU x := by
        change Nat.log 2 (inputMetric x) + 1 ≤ 4 * (Nat.log 2 (n + m + sSup (Set.range cap) + 2) + 1)
        have hmet : inputMetric x ≤ 4 * (n + m + sSup (Set.range cap) + 2) := by
          refine inputMetric_le_of_bounds x (by omega) ?_
          intro v hv
          rw [code_pubInput] at hv
          dsimp only [x] at hv
          simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_flatten] at hv
          rcases hv with (((((rfl | rfl | hv) | (rfl | ⟨u, _, rfl⟩)) | (rfl | ⟨e, _, rfl⟩)) |
              (rfl | ⟨l, ⟨e, _, rfl⟩, hl⟩)) | (rfl | ⟨e, _, rfl⟩)) | (rfl | rfl | hv)
          · omega
          · omega
          · cases hv
          · have : (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length ≤ n := by
              rw [List.length_map, Finset.length_sort]
              have := Finset.card_le_univ G.vertexSet.toFinite.toFinset
              simpa [Fintype.card_fin] using this
            omega
          · have := u.isLt; omega
          · have : (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length ≤ m := by
              rw [List.length_map, Finset.length_sort]
              have := Finset.card_le_univ G.edgeSet.toFinite.toFinset
              simpa [Fintype.card_fin] using this
            omega
          · have := e.isLt; omega
          · have : G.edgeSet.toFinite.toFinset.card ≤ m := by
              have := Finset.card_le_univ G.edgeSet.toFinite.toFinset
              simpa [Fintype.card_fin] using this
            omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · have := (G.endpoints e).1.isLt; omega
            · have := (G.endpoints e).2.isLt; omega
          · have : G.edgeSet.toFinite.toFinset.card ≤ m := by
              have := Finset.card_le_univ G.edgeSet.toFinite.toFinset
              simpa [Fintype.card_fin] using this
            omega
          · have := le_csSup (Set.finite_range cap).bddAbove ⟨e, rfl⟩; omega
          · omega
          · omega
          · cases hv
        have h1 : Nat.log 2 (inputMetric x) ≤ Nat.log 2 (4 * (n + m + sSup (Set.range cap) + 2)) :=
          Nat.log_mono_right hmet
        have h2 : 4 * (n + m + sSup (Set.range cap) + 2) <
            2 ^ (Nat.log 2 (n + m + sSup (Set.range cap) + 2) + 3) := by
          have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + m + sSup (Set.range cap) + 2)
          rw [show Nat.log 2 (n + m + sSup (Set.range cap) + 2) + 3 =
            (Nat.log 2 (n + m + sSup (Set.range cap) + 2) + 1) + 2 by omega, pow_add]; omega
        have h3 := Nat.log_lt_of_lt_pow (by omega : 4 * (n + m + sSup (Set.range cap) + 2) ≠ 0) h2
        omega
      have hlen_m : (metaOf x).length = n + 3 := by
        unfold metaOf; rw [if_pos hvalT, if_neg hm0]; simp [x]
      have hteq : tapeLenOf A b x = Setup.length A b P :=
        tapeLen_eq_setup cap hV hE hs_lt ht_lt hst_ne hm0
      have hBndP := hBnd P
      have hdist : ((C0 + 1) * 25 ^ d0 + Kinv + 50) * budget x =
          C0 * 25 ^ d0 * budget x + 25 ^ d0 * budget x + Kinv * budget x + 50 * budget x := by ring
      constructor
      · intro bits
        have hraw : (innerGraphOf x, List.ofFn fun i : Fin (tapeLenOf A b x) => (bits i).val) =
            BlockFlow.MaxFlow.Public.raw P (List.ofFn bits) := by
          unfold innerGraphOf BlockFlow.MaxFlow.Public.raw
          dsimp only [x, P, instanceOf, mkNetwork]
          rw [dif_pos ⟨hV, hE, hs_lt, ht_lt, hst_ne, hm0⟩]
          congr 1
          simp [List.map_ofFn, Function.comp_def]
        rw [hraw]
        have hcost := hBndP.2 (List.ofFn bits) (by rw [List.length_ofFn, hteq])
        rw [one_mul] at hcost
        have hcostB := hcost.trans hmainB
        omega
      · have htapeB : tapeLenOf A b x ≤ C0 * 25 ^ d0 * budget x :=
          hteq ▸ hBndP.1.trans hmainB
        have hif : (if tapeLenOf A b x = 0 then 0 else TDMachine.logInputSize x) ≤ 4 * budget x := by
          split_ifs <;> omega
        omega
    · -- Invalid input or `m = 0`: `tapeLenOf A b x = 0`, `(metaOf x).length = 3`, `innerGraphOf x = (2, 0, 1, [])`
      have ht0 : tapeLenOf A b x = 0 := by
        unfold tapeLenOf; dsimp only [x]
        split_ifs with h1 h2
        · rfl
        · exfalso; exact hval ⟨h1, h2⟩
        · rfl
      have hm0_len : (metaOf x).length = 3 := by
        unfold metaOf; dsimp only [x]
        split_ifs with h1 h2
        · simp
        · exfalso; exact hval ⟨h1, h2⟩
        · simp
      have hg0 : innerGraphOf x = (2, 0, 1, []) := by
        unfold innerGraphOf; dsimp only [x]
        rw [dif_neg]; intro h; apply hval
        exact ⟨by simp [isValidInput, x, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1], h.2.2.2.2.2⟩
      have hdist : ((C0 + 1) * 25 ^ d0 + Kinv + 50) * budget x =
          C0 * 25 ^ d0 * budget x + 25 ^ d0 * budget x + Kinv * budget x + 50 * budget x := by ring
      have hb1 : 1 ≤ budget x := by omega
      have hKinv_b : Kinv ≤ Kinv * budget x := Nat.le_mul_of_pos_right Kinv hb1
      constructor
      · intro bits
        have hbits0 : (List.ofFn fun i : Fin (tapeLenOf A b x) => (bits i).val) = [] := by
          apply List.eq_nil_of_length_eq_zero; simp [ht0]
        rw [hg0, hbits0, hm0_len]
        have h1 : MachineKit.Control.total s.region.plan.cost ((2, 0, 1, []), []) + 4 * 3 + 7 ≤ Kinv := by
          dsimp only [Kinv]; omega
        omega
      · rw [ht0, if_pos rfl]
        omega
  obtain ⟨M, hM⟩ := hSolTimeBound
  let bad : ∀ x : PubInput, (Fin (tapeLenOf A b x) → Fin 2) → Prop := fun x bits =>
    postOut (metaOf x, s.run (innerGraphOf x, List.ofFn fun i => (bits i).val)) = none
  obtain ⟨C, hLV⟩ := solvableLasVegas_of_certificate
    (preProg A b) postProg (preProg_wf A b) postProg_wf
    (tapeLenOf A b) (fun x => (metaOf x, innerGraphOf x))
    (fun z => (z.1.1, s.run (z.1.2, z.2))) postOut
    (WPre A b)
    (fun x => (40 + 10 * b) * ((Code.encode (Value := ℕ) x).length +
      (if tapeLenOf A b x = 0 then 0 else TDMachine.logInputSize x) + 1))
    (40 + 10 * b)
    (fun x => le_trans (by omega : 1 ≤ 4 * inputMetric x + 4 * (labelBitsOf x + 1) ^ b + 4 * A + 32)
      (le_max_right _ _))
    (fun _ => le_rfl)
    (preProg_exec A b)
    wrappedCert
    WPost 25 hWPost1
    (fun x bits => postProg_exec x _ (hWPostBound x bits))
    hPrePostPoly
    (fun x => M * budget x)
    (fun x bits => (hM x).1 bits)
    (fun x => (2 * M) * budget x)
    (fun x => by
      have h2 := (hM x).2
      have hdist : 2 * M * budget x = M * budget x + M * budget x := by ring
      omega)
    spec
    (fun x => 1 / ((x.2.1 : ℚ) + 2) ^ a)
    bad
    (fun _ _ h => h)
    (fun x bits y hy => by
      apply hspec
      rcases x with ⟨n, m, G, cap, sv, tv⟩
      intro hV hE hs ht hne
      have hval : isValidInput ⟨n, m, G, cap, sv, tv⟩ = true := by
        simp [isValidInput, hV, hE, hs, ht, hne]
      by_cases hm0 : m = 0
      · subst hm0
        have hm_eq : metaOf ⟨n, 0, G, cap, sv, tv⟩ = [2, n, sv] := by
          unfold metaOf; rw [if_pos hval, if_pos rfl]
        rw [hm_eq] at hy
        simp only [postOut] at hy
        injection hy with hy_eq
        subst hy_eq
        have hnet0 : ∀ (f : Fin 0 → ℕ) (v : Fin n), netIn' G f v = 0 := fun f v => by
          unfold netIn'
          exact Finset.sum_eq_zero fun e _ => Fin.elim0 e.1
        refine ⟨Fin.elim0, rfl,
          ⟨fun e => Fin.elim0 e.1, fun v _ _ => hnet0 Fin.elim0 v⟩,
          fun g _ => by rw [hnet0 g, hnet0 Fin.elim0]⟩
      have hm_eq : metaOf ⟨n, m, G, cap, sv, tv⟩ = [1, n, m] ++ List.replicate n 0 := by
        unfold metaOf; rw [if_pos hval, if_neg hm0]
      let net := mkNetwork cap hE hs ht hne
      let P := instanceOf net
      have hteq : tapeLenOf A b ⟨n, m, G, cap, sv, tv⟩ = Setup.digits A b net := by
        rw [tapeLen_eq_setup cap hV hE hs ht hne hm0]
        unfold Setup.length Setup.digits Formalgo.Algorithms.MaxFlow.Network.time
          Formalgo.Algorithms.MaxFlow.Network.bits BlockFlow.MaxFlow.Pack.labelBits
          BlockFlow.MaxFlow.Input.inputBits BlockFlow.MaxFlow.Input.capMax
        simp [instanceOf, Nat.log2_eq_log_two]; rfl
      let trial : Formalgo.Algorithms.MaxFlow.Trial (Setup.digits A b) :=
        ⟨net, fun i => bits (i.cast hteq.symm)⟩
      have hdata : trial.data = (innerGraphOf ⟨n, m, G, cap, sv, tv⟩,
          List.ofFn fun i : Fin (tapeLenOf A b ⟨n, m, G, cap, sv, tv⟩) => (bits i).val) := by
        unfold Formalgo.Algorithms.MaxFlow.Trial.data Formalgo.Algorithms.MaxFlow.Network.edges
          innerGraphOf
        rw [dif_pos ⟨hV, hE, hs, ht, hne, hm0⟩]
        refine Prod.ext rfl ?_
        apply List.ext_getElem (by simp [trial, hteq])
        intro i hi1 hi2
        simp only [trial, List.getElem_map, List.getElem_ofFn, Fin.cast_mk]
      have hcorr := s.correct A b hcov trial
      rw [hdata] at hcorr
      rcases hres : s.run (innerGraphOf ⟨n, m, G, cap, sv, tv⟩,
          List.ofFn fun i : Fin (tapeLenOf A b ⟨n, m, G, cap, sv, tv⟩) => (bits i).val) with
        ⟨flag, val, flows, labels⟩
      rw [hres] at hcorr hy
      rw [hm_eq] at hy
      simp only [List.cons_append, postOut] at hy
      split_ifs at hy with hok
      · injection hy with hy_eq
        subst hy_eq
        rcases hcorr with ⟨_, hopt⟩ | ⟨hfl0, _⟩
        · obtain ⟨_, hMax, _, _, _⟩ := hopt
          let f : Fin m → ℕ := fun i => flows.getD i.val 0
          refine ⟨f, rfl, (feasible_iff_network cap hE hs ht hne f).mpr hMax.1, ?_⟩
          intro g hg
          rw [netIn_eq_network cap hE hs ht hne g ⟨tv, ht⟩,
            netIn_eq_network cap hE hs ht hne f ⟨tv, ht⟩]
          exact hMax.2 g ((feasible_iff_network cap hE hs ht hne g).mp hg)
        · omega)
    (fun x => by
      rcases x with ⟨n, m, G, cap, sv, tv⟩
      set x : PubInput := ⟨n, m, G, cap, sv, tv⟩
      by_cases hval : isValidInput x = true
      · by_cases hm0 : m = 0
        · have hempty : Finset.univ.filter (fun bits : Fin (tapeLenOf A b x) → Fin 2 => bad x bits) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro bits _
            dsimp only [bad]
            have hm_eq : metaOf x = [2, n, sv] := by unfold metaOf; rw [if_pos hval, if_pos hm0]
            rw [hm_eq]; simp [postOut]
          rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
          positivity
        obtain ⟨hV, hE, hs, ht, hne⟩ :
            G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ ∧ sv < n ∧ tv < n ∧ sv ≠ tv := by
          simpa [isValidInput, x] using hval
        have hm_eq : metaOf x = [1, n, m] ++ List.replicate n 0 := by
          unfold metaOf; rw [if_pos hval, if_neg hm0]
        let net := mkNetwork cap hE hs ht hne
        have hteq : tapeLenOf A b x = Setup.digits A b net := by
          rw [tapeLen_eq_setup cap hV hE hs ht hne hm0]
          unfold Setup.length Setup.digits Formalgo.Algorithms.MaxFlow.Network.time
            Formalgo.Algorithms.MaxFlow.Network.bits BlockFlow.MaxFlow.Pack.labelBits
            BlockFlow.MaxFlow.Input.inputBits BlockFlow.MaxFlow.Input.capMax
          simp [instanceOf, Nat.log2_eq_log_two]; rfl
        have hrare := s.rare A b hcov net
        unfold Formalgo.Algorithms.MaxFlow.failureProbability at hrare
        have hprob_le : (1 : ℚ) / ((m : ℚ) + 1) ^ s.a ≤ 1 / ((m : ℚ) + 2) ^ a := by
          rw [hs_a, pow_mul]
          have hm1 : (1 : ℚ) ≤ (m : ℚ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
          have hsq : (m : ℚ) + 2 ≤ ((m : ℚ) + 1) ^ 2 := by nlinarith
          exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hsq a)
        refine le_trans ?_ (le_trans hrare hprob_le)
        refine div_le_div₀ (by positivity) ?_ (by positivity) (by rw [hteq])
        have hcard : (Finset.univ.filter (fun bits : Fin (tapeLenOf A b x) → Fin 2 => bad x bits)).card ≤
            (Finset.univ.filter (fun bits : Fin (Setup.digits A b net) → Fin 2 =>
              s.bad A b ⟨net, bits⟩)).card := by
          refine Finset.card_le_card_of_injOn (fun bits i => bits (i.cast hteq.symm)) ?_ ?_
          · intro bits hbits
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hbits ⊢
            let trial : Formalgo.Algorithms.MaxFlow.Trial (Setup.digits A b) :=
              ⟨net, fun i => bits (i.cast hteq.symm)⟩
            have hdata : trial.data = (innerGraphOf x,
                List.ofFn fun i : Fin (tapeLenOf A b x) => (bits i).val) := by
              unfold Formalgo.Algorithms.MaxFlow.Trial.data Formalgo.Algorithms.MaxFlow.Network.edges
                innerGraphOf
              dsimp only [x]
              rw [dif_pos ⟨hV, hE, hs, ht, hne, hm0⟩]
              refine Prod.ext rfl ?_
              apply List.ext_getElem (by simp [trial, ← hteq, x])
              intro i hi1 hi2
              simp only [trial, List.getElem_map, List.getElem_ofFn, Fin.cast_mk]
            have hcorr := s.correct A b hcov trial
            rw [hdata] at hcorr
            rcases hres : s.run (innerGraphOf x, List.ofFn fun i => (bits i).val) with
              ⟨flag, val, flows, labels⟩
            rw [hres] at hcorr
            rcases hcorr with ⟨hfl1, hopt⟩ | ⟨_, hbad⟩
            · exfalso
              dsimp only [bad] at hbits
              rw [hm_eq, hres] at hbits
              simp only [List.cons_append, postOut] at hbits
              rw [if_pos ⟨hfl1, hopt.1⟩] at hbits
              cases hbits
            · exact hbad
          · intro b1 _ b2 _ heq
            funext i
            have := congrFun heq (i.cast hteq)
            simpa using this
        exact_mod_cast hcard
      · have hempty : Finset.univ.filter (fun bits : Fin (tapeLenOf A b x) → Fin 2 => bad x bits) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro bits _
          dsimp only [bad]
          have hm0 : metaOf x = [0, 0, 0] := by unfold metaOf; rw [if_neg hval]
          rw [hm0]; simp [postOut]
        rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
        positivity)
    (fun ⟨_, m, _⟩ => by
      have hm : (2 : ℚ) ≤ (m : ℚ) + 2 := by norm_cast; omega
      simpa [a] using one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) hm)
  refine ⟨C * (2 * M), max d0 1, ?_⟩
  have htime : (fun x : PubInput =>
      let U := sSup (Set.range x.2.2.2.1)
      ((C * (2 * M) * (x.1 + x.2.1 + 1) * (Nat.log 2 (x.1 + x.2.1 + U + 2) + 1) ^ max d0 1 : ℕ) : ℝ)) =
      (fun x => ((C * (2 * M * budget x) : ℕ) : ℝ)) := by
    funext ⟨n, m, G, cap, sv, tv⟩
    congr 1; dsimp only [budget, logU]; ring
  rw [htime]
  exact hLV

end Formalgo.Algorithms.Flow.LLMUnchecked.MaxFlow
