import Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost.PreCodec
import MachineKit.VerifiedWord

set_option linter.all false

/-! # Unchecked proof bridge for exact integral minimum-cost flow (`ExactMinCost`)

LLM-generated; not checked by a human.

Connects `exactMinCostSolver` (boosting over `MaxFlow` + `tMinCostDual` + deterministic Eulerian
binary rounding + exact duality-gap check), `preProg`, and `postProg` via
`Certificate.prependList` and `MachineKit.ChannelWord.solvableZeroError_of_certificate` to the
public `SolvableZeroError` theorem `minCostFlowInNearLinearTime` in
`Formalgo.Algorithms.Flow.Statement`.
-/

set_option linter.style.longLine false
set_option synthInstance.maxSize 512

namespace Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost

open Formalgo Formalgo.Lib.IR Formalgo.Lib.IR.ChannelCompile
open MachineKit.Portable MachineKit.ChannelWord
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost.Codec
open Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost.PreCodec
open Formalgo.Algorithms.BlockConvexFlow
open Formalgo.Algorithms.BlockConvexFlow.Word

/-! ## 1. Local copies of `Flow.Statement` definitions (definitionally identical) -/

noncomputable def netIn' {n m : ℕ} {R : Type*} [AddCommGroup R]
    (G : MultiDigraph (Fin n) (Fin m)) (f : Fin m → R) (v : Fin n) : R :=
  open Classical in
  ∑ e : G.edgeSet, ((if (G.endpoints e).2 = v then f e.1 else 0) -
    (if (G.endpoints e).1 = v then f e.1 else 0))

noncomputable def flowCost' {n m : ℕ} {R : Type*} [CommSemiring R]
    (G : MultiDigraph (Fin n) (Fin m)) (cost : G.edgeSet → R) (f : Fin m → R) : R :=
  open Classical in
  ∑ e : G.edgeSet, cost e * f e.1

def ExactFeasible' {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cap : G.edgeSet → ℕ) (dem : Fin n → ℤ) (f : Fin m → ℕ) : Prop :=
  (∀ e : G.edgeSet, f e.1 ≤ cap e) ∧
  ∀ v : Fin n, netIn' G (fun e => (f e : ℤ)) v = dem v

def validSpec : PubInput → PubOutput → Prop
  | ⟨_, m, G, cap, cost, dem⟩, output =>
    G.vertexSet = Set.univ → G.edgeSet = Set.univ →
      (output = none ∧ ¬ ∃ f : Fin m → ℕ, ExactFeasible' G cap dem f) ∨
      (∃ f : Fin m → ℕ, output = some ⟨m, f⟩ ∧
        ExactFeasible' G cap dem f ∧
        ∀ g : Fin m → ℕ, ExactFeasible' G cap dem g →
          flowCost' G cost (fun e => (f e : ℤ)) ≤ flowCost' G cost (fun e => (g e : ℤ)))

/-! ## 2. `WordCodeCompat ℤ` comes from `Formalgo.Lib.IR.CodeCompatBase` -/

/-! ## 3. Bridge lemmas between `PubInput` and `ExactMCData` -/

private theorem netIn_eq_data {n m : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (cap : G.edgeSet → ℕ) (cost : G.edgeSet → ℤ) (dem : Fin n → ℤ)
    (hE : G.edgeSet = Set.univ) (f : Fin m → ℤ) (v : Fin n) :
    netIn' G f v = (mkExactMCData G cap cost dem hE).netIn f v := by
  classical
  unfold netIn' ExactMCData.netIn mkExactMCData
  let eEquiv : Fin m ≃ G.edgeSet :=
    { toFun := fun i => ⟨i, hE ▸ Set.mem_univ i⟩
      invFun := fun e => e.1
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  exact (Fintype.sum_equiv eEquiv _ _ fun _ => rfl).symm

private theorem flowCost_eq_data {n m : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (cap : G.edgeSet → ℕ) (cost : G.edgeSet → ℤ) (dem : Fin n → ℤ)
    (hE : G.edgeSet = Set.univ) (f : Fin m → ℤ) :
    flowCost' G cost f = (mkExactMCData G cap cost dem hE).flowCost f := by
  classical
  unfold flowCost' ExactMCData.flowCost mkExactMCData
  let eEquiv : Fin m ≃ G.edgeSet :=
    { toFun := fun i => ⟨i, hE ▸ Set.mem_univ i⟩
      invFun := fun e => e.1
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  exact (Fintype.sum_equiv eEquiv _ _ fun _ => rfl).symm

private theorem exactFeasible_iff_data {n m : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (cap : G.edgeSet → ℕ) (cost : G.edgeSet → ℤ) (dem : Fin n → ℤ)
    (hE : G.edgeSet = Set.univ) (f : Fin m → ℕ) :
    ExactFeasible' G cap dem f ↔ (mkExactMCData G cap cost dem hE).Feasible f := by
  unfold ExactFeasible' ExactMCData.Feasible
  constructor
  · rintro ⟨hcap, hbal⟩
    refine ⟨fun i => hcap ⟨i, hE ▸ Set.mem_univ i⟩, fun v => ?_⟩
    rw [← netIn_eq_data cap cost dem hE _ v]; exact hbal v
  · rintro ⟨hcap, hbal⟩
    refine ⟨fun e => ?_, fun v => ?_⟩
    · have he : (⟨e.1, by simp [hE]⟩ : G.edgeSet) = e := Subtype.ext rfl
      have hc : (mkExactMCData G cap cost dem hE).cap e.1 = cap e := congrArg cap he
      rw [← hc]; exact hcap e.1
    · rw [netIn_eq_data cap cost dem hE _ v]; exact hbal v

private theorem finset_sup_le_sSup {α : Type*} [Fintype α] (f : α → ℕ) :
    Finset.univ.sup f ≤ sSup (Set.range f) := by
  refine Finset.sup_le fun i _ => ?_
  exact le_csSup (Set.finite_range f).bddAbove ⟨i, rfl⟩

private theorem d_U_le_pub {n m : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (cap : G.edgeSet → ℕ) (cost : G.edgeSet → ℤ) (dem : Fin n → ℤ)
    (hE : G.edgeSet = Set.univ) :
    (mkExactMCData G cap cost dem hE).U ≤
      max 1 (max (sSup (Set.range cap))
        (max (sSup (Set.range fun e => (cost e).natAbs))
             (sSup (Set.range fun v => (dem v).natAbs)))) := by
  unfold ExactMCData.U
  have h1 : Finset.univ.sup (mkExactMCData G cap cost dem hE).cap ≤ sSup (Set.range cap) := by
    refine Finset.sup_le fun i _ =>
      le_csSup (Set.finite_range cap).bddAbove ⟨⟨i, hE ▸ Set.mem_univ i⟩, rfl⟩
  have h2 : Finset.univ.sup (fun e => ((mkExactMCData G cap cost dem hE).cost e).natAbs) ≤
      sSup (Set.range fun e => (cost e).natAbs) := by
    refine Finset.sup_le fun i _ =>
      le_csSup (Set.finite_range fun e => (cost e).natAbs).bddAbove ⟨⟨i, hE ▸ Set.mem_univ i⟩, rfl⟩
  have h3 : Finset.univ.sup (fun v => ((mkExactMCData G cap cost dem hE).dem v).natAbs) ≤
      sSup (Set.range fun v => (dem v).natAbs) :=
    finset_sup_le_sSup (fun v => (dem v).natAbs)
  omega

private theorem tapeLen_pos_of_valid {A b C_tape d_tape : ℕ} (hC : 1 ≤ C_tape)
    (x : PubInput) (hval : isValidInput x = true) :
    1 ≤ tapeLenOf A b C_tape d_tape x := by
  rcases x with ⟨n, m, G, cap, cost, dem⟩
  obtain ⟨hV, hE⟩ : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ := by
    simpa [isValidInput] using hval
  unfold tapeLenOf
  rw [dif_pos ⟨hV, hE⟩]
  unfold totalTapeFor subTapeFor
  rw [subSizeBound_eq]
  have hb : 1 ≤ (mkExactMCData G cap cost dem hE).boostRounds := by
    unfold ExactMCData.boostRounds; omega
  have hsz : 1 ≤ 27 * n + 12 * m + 6 := by omega
  have hpow : 1 ≤ (Nat.clog 2 (subRBound n m (mkExactMCData G cap cost dem hE).U) + 1) ^ d_tape :=
    Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hsub : 1 ≤ C_tape * (27 * n + 12 * m + 6) *
      (Nat.clog 2 (subRBound n m (mkExactMCData G cap cost dem hE).U) + 1) ^ d_tape :=
    Nat.mul_pos (Nat.mul_pos hC hsz) hpow
  have hprod : 1 ≤ (mkExactMCData G cap cost dem hE).boostRounds *
      (C_tape * (27 * n + 12 * m + 6) *
        (Nat.clog 2 (subRBound n m (mkExactMCData G cap cost dem hE).U) + 1) ^ d_tape) :=
    Nat.mul_pos hb hsub
  exact le_trans hprod (Nat.le_add_left _ _)

private theorem if_tapeLen_eq_if_valid {A b C_tape d_tape : ℕ} (hC : 1 ≤ C_tape) (x : PubInput) :
    (if tapeLenOf A b C_tape d_tape x = 0 then 0 else TDMachine.logInputSize x) =
      (if isValidInput x then TDMachine.logInputSize x else 0) := by
  by_cases hval : isValidInput x = true
  · have hpos := tapeLen_pos_of_valid (A := A) (b := b) (d_tape := d_tape) hC x hval
    rw [if_neg (by omega), if_pos hval]
  · rcases x with ⟨n, m, G, cap, cost, dem⟩
    have hnot : ¬ (G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ) := by
      intro h; apply hval; simp [isValidInput, h]
    have h0 : tapeLenOf A b C_tape d_tape ⟨n, m, G, cap, cost, dem⟩ = 0 := by
      unfold tapeLenOf; rw [dif_neg hnot]
    rw [if_pos h0, if_neg (by simpa using hval)]

private theorem code_exactData_length_le (d : ExactMCData) (mfT subT : ℕ) :
    (Code.encode (Value := ℕ) (exactDataOf d mfT subT)).length ≤ 5 * d.m + 2 * d.n + 12 := by
  rw [code_exactData]
  simp only [exactDataOf, edN, edM, edEdges, edDems, List.length_append, List.length_cons,
    List.length_nil, List.length_ofFn, List.length_flatMap]
  have h1 : ((List.ofFn fun _ : Fin d.m => 5).sum) = 5 * d.m := by
    have : (List.ofFn fun _ : Fin d.m => 5) = List.replicate d.m 5 := by
      apply List.ext_getElem (by simp); intro i hi _; simp
    rw [this, List.sum_replicate, smul_eq_mul]; omega
  have h2 : ((List.ofFn fun _ : Fin d.n => 2).sum) = 2 * d.n := by
    have : (List.ofFn fun _ : Fin d.n => 2) = List.replicate d.n 2 := by
      apply List.ext_getElem (by simp); intro i hi _; simp
    rw [this, List.sum_replicate, smul_eq_mul]; omega
  have hm1 : (List.map (fun e : (ℕ × ℕ) × ℕ × ℕ × ℕ => (0 + 1 + 1 + 1 + 1 + 1 : ℕ))
      (List.ofFn fun e : Fin d.m =>
        (((d.tail e).val, (d.head e).val), (d.cap e, (Engine.FixedGrid.integerParts (d.cost e)).1,
          (Engine.FixedGrid.integerParts (d.cost e)).2)))) = List.ofFn fun _ : Fin d.m => 5 := by
    apply List.ext_getElem (by simp); intro i hi _; simp
  have hm2 : (List.map (fun p : ℕ × ℕ => (0 + 1 + 1 : ℕ))
      (List.ofFn fun v : Fin d.n => Engine.FixedGrid.integerParts (d.dem v))) =
      List.ofFn fun _ : Fin d.n => 2 := by
    apply List.ext_getElem (by simp); intro i hi _; simp
  rw [hm1, hm2, h1, h2]; omega

/-! ## 4. Main zero-error theorem: `minCostFlowInNearLinearTime` -/

set_option maxHeartbeats 800000 in
/-- Core near-linear zero-error exact integral minimum-cost flow theorem (via boosting),
parameterized over `spec` so `Flow/Statement.lean` remains a 1-line wrapper. -/
theorem minCostFlowInNearLinearTime
    (spec : IOSpec PubInput PubOutput)
    (hspec : ∀ x y, validSpec x y → spec.valid x y) :
    ∃ c k : ℕ, TDWordRAM.withDivision.randomized.SolvableLasVegasWithin spec
      (fun ⟨n, m, _, cap, cost, dem⟩ =>
        let U := max (sSup (Set.range cap))
          (max (sSup (Set.range fun e => (cost e).natAbs))
               (sSup (Set.range fun v => (dem v).natAbs)))
        (c * (n + m + 1) * (Nat.log 2 (n + m + U + 2) + 1) ^ k : ℕ)) := by
  classical
  let a : ℕ := 1
  obtain ⟨run, R_reg, A, b, C_tape, d_tape, C_cost, d_cost, hC_pos, hTotTape, hSolver⟩ :=
    exactMinCostSolver a
  letI := R_reg.growth
  let solCert : Certificate R_reg.code.program
      ⟨fun z y => y = run z⟩ (MachineKit.Control.total R_reg.plan.cost) :=
    R_reg.code.certificate R_reg.plan.correct
  let wrappedCert := Certificate.prependList solCert
  have hPrePoly0 : ∃ C d : ℕ, ∀ x : PubInput,
      WPre A b C_tape d_tape x + tapeLenOf A b C_tape d_tape x ≤ C * (inputMetric x + 2) ^ d :=
    WPre_poly A b C_tape d_tape
  have hPreExec' : ∀ x : PubInput, ∃ st k,
      Exec (preProg A b C_tape d_tape).procs (WPre A b C_tape d_tape x)
        (preProg A b C_tape d_tape).main ⟨Env.empty, [], Code.encode (Value := ℕ) x, []⟩ st k ∧
      k ≤ (600 + 4 * b + 4 * d_tape) * ((Code.encode (Value := ℕ) x).length +
        (if tapeLenOf A b C_tape d_tape x = 0 then 0 else TDMachine.logInputSize x) + 1) ∧
      st.inStream = [] ∧
      st.outStream = Code.encode (Value := ℕ)
        (tapeLenOf A b C_tape d_tape x, (metaOf x, innerDataOf A b C_tape d_tape x)) := by
    intro x
    rw [if_tapeLen_eq_if_valid hC_pos x]
    exact preProg_exec A b C_tape d_tape x le_rfl
  obtain ⟨WPost, Cw, dw, hWPost1, hWPostPoly, hWPostBound⟩ :=
    Certificate.output_poly_bound
      (pre := preProg A b C_tape d_tape) (r := tapeLenOf A b C_tape d_tape)
      (innerIn := fun x => (metaOf x, innerDataOf A b C_tape d_tape x))
      (WPre := WPre A b C_tape d_tape)
      (TPre := fun x => (600 + 4 * b + 4 * d_tape) * ((Code.encode (Value := ℕ) x).length +
        (if tapeLenOf A b C_tape d_tape x = 0 then 0 else TDMachine.logInputSize x) + 1))
      (cPre := 600 + 4 * b + 4 * d_tape)
      (fun _ => le_rfl)
      hPreExec'
      hPrePoly0
      wrappedCert
  have hPrePostPoly : ∃ C d : ℕ, ∀ x : PubInput,
      WPre A b C_tape d_tape x + WPost x + tapeLenOf A b C_tape d_tape x ≤
        C * (inputMetric x + 2) ^ d := by
    obtain ⟨C1, d1, h1⟩ := hPrePoly0
    refine ⟨C1 + Cw, max d1 dw, fun x => ?_⟩
    have ha := (h1 x).trans (Nat.mul_le_mul_left C1
      (Nat.pow_le_pow_right (by omega) (le_max_left d1 dw)))
    have hb := (hWPostPoly x).trans (Nat.mul_le_mul_left Cw
      (Nat.pow_le_pow_right (by omega) (le_max_right d1 dw)))
    have hdist : (C1 + Cw) * (inputMetric x + 2) ^ max d1 dw =
        C1 * (inputMetric x + 2) ^ max d1 dw + Cw * (inputMetric x + 2) ^ max d1 dw := by ring
    omega
  let Kinv := MachineKit.Control.total R_reg.plan.cost (dummyExactData, []) + 100
  let logU : PubInput → ℕ := fun ⟨n, m, _, cap, cost, dem⟩ =>
    let U := max (sSup (Set.range cap))
      (max (sSup (Set.range fun e => (cost e).natAbs))
           (sSup (Set.range fun v => (dem v).natAbs)))
    Nat.log 2 (n + m + U + 2) + 1
  let budget : PubInput → ℕ := fun x =>
    (x.1 + x.2.1 + 1) * (logU x) ^ (max d_cost 1)
  have hSolTimeBound : ∃ M : ℕ, ∀ x : PubInput,
      (∀ (bits : Fin (tapeLenOf A b C_tape d_tape x) → Fin 2),
        MachineKit.Control.total R_reg.plan.cost
            (innerDataOf A b C_tape d_tape x, List.ofFn fun i => (bits i).val) +
          4 * (metaOf x).length + 7 ≤ M * budget x) ∧
      (Code.encode (Value := ℕ) x).length + tapeLenOf A b C_tape d_tape x +
        (if tapeLenOf A b C_tape d_tape x = 0 then 0 else TDMachine.logInputSize x) + 1 ≤
          M * budget x := by
    refine ⟨(2 * C_cost + 2) * 2 ^ d_cost + Kinv + 60, fun x => ?_⟩
    rcases x with ⟨n, m, G, cap, cost, dem⟩
    set x : PubInput := ⟨n, m, G, cap, cost, dem⟩
    have hlen_x : (Code.encode (Value := ℕ) x).length ≤ 3 * n + 6 * m + 10 := by
      have hcode := code_pubInput x
      dsimp only [x] at hcode
      rw [hcode]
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
      have hcost_len : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
          [if cost e < 0 then 1 else 0, (cost e).natAbs]).flatten.length =
          2 * G.edgeSet.toFinite.toFinset.card := by
        rw [List.length_flatten, List.map_map]
        have hconst : ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map
            (List.length ∘ fun e => [if cost e < 0 then 1 else 0, (cost e).natAbs])) =
            List.replicate G.edgeSet.toFinite.toFinset.card 2 := by
          apply List.ext_getElem (by rw [List.length_map, List.length_replicate, hcardSub])
          intro i hi _; simp
        rw [hconst, List.sum_replicate, smul_eq_mul]; omega
      have hdem_len : (List.ofFn fun v : Fin n =>
          [if dem v < 0 then 1 else 0, (dem v).natAbs]).flatten.length = 2 * n := by
        rw [List.length_flatten]
        have hconst : ((List.ofFn fun v : Fin n =>
            [if dem v < 0 then 1 else 0, (dem v).natAbs]).map List.length) =
            List.replicate n 2 := by
          apply List.ext_getElem (by simp); intro i hi _; simp
        rw [hconst, List.sum_replicate, smul_eq_mul]; omega
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        Finset.length_sort, hep_len, hcost_len, hdem_len, hcardSub]; omega
    have hlog1 : 1 ≤ logU x := Nat.succ_pos _
    have hpow_ge1 : 1 ≤ (logU x) ^ max d_cost 1 := Nat.pow_pos hlog1
    have hpow_lin : logU x ≤ (logU x) ^ max d_cost 1 := by
      have := Nat.pow_le_pow_right hlog1 (le_max_right d_cost 1)
      simpa only [pow_one] using this
    have hb_ge_nm : n + m + 1 ≤ budget x := by
      dsimp only [budget]; exact Nat.le_mul_of_pos_right _ hpow_ge1
    have hb_ge_log : logU x ≤ budget x := by
      dsimp only [budget]
      calc logU x ≤ (logU x) ^ max d_cost 1 := hpow_lin
        _ ≤ (n + m + 1) * (logU x) ^ max d_cost 1 := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hdist : ((2 * C_cost + 2) * 2 ^ d_cost + Kinv + 60) * budget x =
        2 * C_cost * 2 ^ d_cost * budget x + 2 * 2 ^ d_cost * budget x +
        Kinv * budget x + 60 * budget x := by ring
    by_cases hval : isValidInput x = true
    · obtain ⟨hV, hE⟩ : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ := by
        simpa [isValidInput, x] using hval
      let d := mkExactMCData G cap cost dem hE
      set Upub := max (sSup (Set.range cap))
        (max (sSup (Set.range fun e => (cost e).natAbs))
             (sSup (Set.range fun v => (dem v).natAbs)))
      have hU_le : d.U ≤ max 1 Upub := d_U_le_pub cap cost dem hE
      have hLd_le : Nat.log 2 (d.n + d.m + d.U + 2) + 1 ≤ 2 * logU x := by
        change Nat.log 2 (n + m + d.U + 2) + 1 ≤ 2 * (Nat.log 2 (n + m + Upub + 2) + 1)
        have h1 : n + m + d.U + 2 ≤ 2 * (n + m + Upub + 2) := by omega
        have h2 : Nat.log 2 (n + m + d.U + 2) ≤ Nat.log 2 (2 * (n + m + Upub + 2)) :=
          Nat.log_mono_right h1
        have h3 : Nat.log 2 (2 * (n + m + Upub + 2)) = Nat.log 2 (n + m + Upub + 2) + 1 := by
          rw [mul_comm, Nat.log_mul_base (by decide : 1 < 2) (by omega)]
        omega
      have hmainB : C_cost * (d.n + d.m + 1) * (Nat.log 2 (d.n + d.m + d.U + 2) + 1) ^ d_cost ≤
          C_cost * 2 ^ d_cost * budget x := by
        have hpow : (Nat.log 2 (d.n + d.m + d.U + 2) + 1) ^ d_cost ≤
            2 ^ d_cost * (logU x) ^ max d_cost 1 := by
          calc (Nat.log 2 (d.n + d.m + d.U + 2) + 1) ^ d_cost
              ≤ (2 * logU x) ^ d_cost := Nat.pow_le_pow_left hLd_le d_cost
            _ = 2 ^ d_cost * (logU x) ^ d_cost := Nat.mul_pow _ _ _
            _ ≤ 2 ^ d_cost * (logU x) ^ max d_cost 1 :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hlog1 (le_max_left d_cost 1))
        calc C_cost * (d.n + d.m + 1) * (Nat.log 2 (d.n + d.m + d.U + 2) + 1) ^ d_cost
            ≤ C_cost * (n + m + 1) * (2 ^ d_cost * (logU x) ^ max d_cost 1) :=
              Nat.mul_le_mul_left _ hpow
          _ = C_cost * 2 ^ d_cost * budget x := by dsimp only [budget]; ring
      have hlogIn : TDMachine.logInputSize x ≤ 4 * logU x := by
        change Nat.log 2 (inputMetric x) + 1 ≤ 4 * (Nat.log 2 (n + m + Upub + 2) + 1)
        have hmet : inputMetric x ≤ 8 * (n + m + Upub + 2) := by
          refine inputMetric_le_of_bounds x (by omega) ?_
          intro v hv
          have hcode := code_pubInput x
          dsimp only [x] at hcode
          rw [hcode] at hv
          simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_flatten,
            List.mem_ofFn, List.not_mem_nil, or_false] at hv
          rcases hv with ((((((rfl | rfl) | (rfl | ⟨u, _, rfl⟩)) | (rfl | ⟨e, _, rfl⟩)) |
              (rfl | ⟨l, ⟨e, _, rfl⟩, hl⟩)) | (rfl | ⟨e, _, rfl⟩)) |
              (rfl | ⟨l, ⟨e, _, rfl⟩, hl⟩)) | (rfl | ⟨l, ⟨u, rfl⟩, hl⟩)
          · omega
          · omega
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
          · have : cap e ≤ sSup (Set.range cap) := le_csSup (Set.finite_range cap).bddAbove ⟨e, rfl⟩
            omega
          · have : G.edgeSet.toFinite.toFinset.card ≤ m := by
              have := Finset.card_le_univ G.edgeSet.toFinite.toFinset
              simpa [Fintype.card_fin] using this
            omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · split_ifs <;> omega
            · have : (cost e).natAbs ≤ sSup (Set.range fun e => (cost e).natAbs) :=
                le_csSup (Set.finite_range fun e => (cost e).natAbs).bddAbove ⟨e, rfl⟩
              omega
          · omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
            rcases hl with rfl | rfl
            · split_ifs <;> omega
            · have : (dem u).natAbs ≤ sSup (Set.range fun v => (dem v).natAbs) :=
                le_csSup (Set.finite_range fun v => (dem v).natAbs).bddAbove ⟨u, rfl⟩
              omega
        have h1 : Nat.log 2 (inputMetric x) ≤ Nat.log 2 (8 * (n + m + Upub + 2)) :=
          Nat.log_mono_right hmet
        have h2 : 8 * (n + m + Upub + 2) < 2 ^ (Nat.log 2 (n + m + Upub + 2) + 4) := by
          have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + m + Upub + 2)
          rw [show Nat.log 2 (n + m + Upub + 2) + 4 = (Nat.log 2 (n + m + Upub + 2) + 1) + 3 by omega,
            pow_add]; omega
        have h3 := Nat.log_lt_of_lt_pow (by omega : 8 * (n + m + Upub + 2) ≠ 0) h2
        omega
      have ht_eq : tapeLenOf A b C_tape d_tape x = totalTapeFor A b C_tape d_tape d := by
        unfold tapeLenOf; dsimp only [x]; rw [dif_pos ⟨hV, hE⟩]
      have hi_eq : innerDataOf A b C_tape d_tape x =
          exactDataOf d (mfTapeFor A b d) (subTapeFor C_tape d_tape d.n d.m d.U) := by
        unfold innerDataOf; dsimp only [x]; rw [dif_pos ⟨hV, hE⟩]
      have hm_len : (metaOf x).length = 2 := by unfold metaOf; rw [if_pos hval]; rfl
      have htapeB : tapeLenOf A b C_tape d_tape x ≤ C_cost * 2 ^ d_cost * budget x :=
        ht_eq ▸ (hTotTape d).trans hmainB
      constructor
      · intro bits
        have hsol_c := (hSolver d).2.2 (List.ofFn bits) (by rw [List.length_ofFn, ht_eq])
        have hbits_map : (List.ofFn bits).map Fin.val = List.ofFn fun i => (bits i).val := by
          simp [List.map_ofFn, Function.comp_def]
        rw [hbits_map] at hsol_c
        have hcostB : R_reg.plan.cost (innerDataOf A b C_tape d_tape x,
            List.ofFn fun i => (bits i).val) ≤ C_cost * 2 ^ d_cost * budget x :=
          hi_eq ▸ hsol_c.trans hmainB
        have hwords_len : (MachineKit.Control.words (innerDataOf A b C_tape d_tape x,
            List.ofFn fun i => (bits i).val)).length ≤
            5 * m + 2 * n + 12 + tapeLenOf A b C_tape d_tape x + 1 := by
          change (Code.encode (Value := ℕ) (innerDataOf A b C_tape d_tape x) ++
            Code.encode (Value := ℕ) (List.ofFn fun i : Fin (tapeLenOf A b C_tape d_tape x) => (bits i).val)).length ≤ _
          rw [List.length_append, hi_eq, code_list_nat]
          have h1 : (Code.encode (Value := ℕ) (exactDataOf d (mfTapeFor A b d)
              (subTapeFor C_tape d_tape d.n d.m d.U))).length ≤ 5 * m + 2 * n + 12 :=
            code_exactData_length_le d (mfTapeFor A b d) (subTapeFor C_tape d_tape d.n d.m d.U)
          simp only [List.length_cons, List.length_ofFn]
          omega
        have h2C : 2 * C_cost * 2 ^ d_cost * budget x =
            C_cost * 2 ^ d_cost * budget x + C_cost * 2 ^ d_cost * budget x := by ring
        unfold MachineKit.Control.total
        rw [hm_len]
        omega
      · have hif : (if tapeLenOf A b C_tape d_tape x = 0 then 0 else TDMachine.logInputSize x) ≤
            4 * budget x := by split_ifs <;> omega
        have h2C : 2 * C_cost * 2 ^ d_cost * budget x =
            C_cost * 2 ^ d_cost * budget x + C_cost * 2 ^ d_cost * budget x := by ring
        omega
    · have hnot : ¬ (G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ) := by
        intro h; apply hval; simp [isValidInput, x, h]
      have ht0 : tapeLenOf A b C_tape d_tape x = 0 := by unfold tapeLenOf; dsimp only [x]; rw [dif_neg hnot]
      have hm0 : (metaOf x).length = 2 := by unfold metaOf; rw [if_neg hval]; rfl
      have hi0 : innerDataOf A b C_tape d_tape x = dummyExactData := by
        unfold innerDataOf; dsimp only [x]; rw [dif_neg hnot]
      have hb1 : 1 ≤ budget x := by omega
      have hKinv_b : Kinv ≤ Kinv * budget x := Nat.le_mul_of_pos_right Kinv hb1
      constructor
      · intro bits
        have hbits0 : (List.ofFn fun i : Fin (tapeLenOf A b C_tape d_tape x) => (bits i).val) = [] := by
          apply List.eq_nil_of_length_eq_zero; simp [ht0]
        rw [hi0, hbits0, hm0]
        have h1 : MachineKit.Control.total R_reg.plan.cost (dummyExactData, []) + 4 * 2 + 7 ≤ Kinv := by
          dsimp only [Kinv]; omega
        omega
      · rw [ht0, if_pos rfl]; omega
  obtain ⟨M, hM⟩ := hSolTimeBound
  let bad : ∀ x : PubInput, (Fin (tapeLenOf A b C_tape d_tape x) → Fin 2) → Prop := fun x bits =>
    postOut (metaOf x, run (innerDataOf A b C_tape d_tape x, List.ofFn fun i => (bits i).val)) = none
  obtain ⟨C, hLV⟩ := solvableLasVegas_of_certificate
    (preProg A b C_tape d_tape) postProg (preProg_wf A b C_tape d_tape) postProg_wf
    (tapeLenOf A b C_tape d_tape) (fun x => (metaOf x, innerDataOf A b C_tape d_tape x))
    (fun z => (z.1.1, run (z.1.2, z.2))) postOut
    (WPre A b C_tape d_tape)
    (fun x => (600 + 4 * b + 4 * d_tape) * ((Code.encode (Value := ℕ) x).length +
      (if tapeLenOf A b C_tape d_tape x = 0 then 0 else TDMachine.logInputSize x) + 1))
    (600 + 4 * b + 4 * d_tape)
    (fun x => by
      unfold WPre
      have h1 : 1 ≤ (inputMetric x + 2) ^ max 14 (max b d_tape + 6) := Nat.pow_pos (by omega)
      have h2 : 1 ≤ 1000 * (1000000 + (A + 1) * 20 ^ b + (C_tape + 1) * 50 ^ d_tape) := by omega
      exact Nat.mul_pos h2 h1)
    (fun _ => le_rfl)
    hPreExec'
    wrappedCert
    WPost 25 hWPost1
    (fun x bits => postProg_exec x _ (hWPostBound x bits) (by
      intro hfl hfe hval
      rcases x with ⟨n, m, G, cap, cost, dem⟩
      obtain ⟨hV, hE⟩ : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ := by
        simpa [isValidInput] using hval
      let d := mkExactMCData G cap cost dem hE
      have ht_eq : tapeLenOf A b C_tape d_tape ⟨n, m, G, cap, cost, dem⟩ =
          totalTapeFor A b C_tape d_tape d := by
        unfold tapeLenOf; rw [dif_pos ⟨hV, hE⟩]
      have hi_eq : innerDataOf A b C_tape d_tape ⟨n, m, G, cap, cost, dem⟩ =
          exactDataOf d (mfTapeFor A b d) (subTapeFor C_tape d_tape d.n d.m d.U) := by
        unfold innerDataOf; rw [dif_pos ⟨hV, hE⟩]
      have hsound := (hSolver d).1 (List.ofFn bits) (by rw [List.length_ofFn, ht_eq])
      have hbits_map : (List.ofFn bits).map Fin.val = List.ofFn fun i => (bits i).val := by
        simp [List.map_ofFn, Function.comp_def]
      rw [hbits_map] at hsound
      dsimp only at hfl hfe ⊢
      rw [hi_eq] at hfl hfe ⊢
      have hf1 : (run (exactDataOf d (mfTapeFor A b d) (subTapeFor C_tape d_tape d.n d.m d.U),
          List.ofFn fun i => (bits i).val)).1 = 1 := by
        rcases hsound.1 with h | h; exact absurd h hfl; exact h
      have hlen_eq := (hsound.2.2 hf1 hfe).1
      exact le_of_eq hlen_eq.symm))
    hPrePostPoly
    (fun x => M * budget x)
    (fun x bits => (hM x).1 bits)
    (fun x => (2 * M) * budget x)
    (fun x => by
      have h2 := (hM x).2
      have hdist : 2 * M * budget x = M * budget x + M * budget x := by ring
      omega)
    spec
    (fun ⟨n, m, _⟩ => 1 / ((n + m + 2 : ℚ)) ^ a)
    bad
    (fun _ _ h => h)
    (fun x bits y hy => by
      apply hspec
      rcases x with ⟨n, m, G, cap, cost, dem⟩
      intro hV hE
      have hval : isValidInput ⟨n, m, G, cap, cost, dem⟩ = true := by simp [isValidInput, hV, hE]
      have hm_eq : metaOf ⟨n, m, G, cap, cost, dem⟩ = [1, m] := by unfold metaOf; rw [if_pos hval]
      let d := mkExactMCData G cap cost dem hE
      have ht_eq : tapeLenOf A b C_tape d_tape ⟨n, m, G, cap, cost, dem⟩ = totalTapeFor A b C_tape d_tape d := by
        unfold tapeLenOf; rw [dif_pos ⟨hV, hE⟩]
      have hi_eq : innerDataOf A b C_tape d_tape ⟨n, m, G, cap, cost, dem⟩ =
          exactDataOf d (mfTapeFor A b d) (subTapeFor C_tape d_tape d.n d.m d.U) := by
        unfold innerDataOf; rw [dif_pos ⟨hV, hE⟩]
      have hsound := (hSolver d).1 (List.ofFn bits) (by rw [List.length_ofFn, ht_eq])
      have hbits_map : (List.ofFn bits).map Fin.val = List.ofFn fun i => (bits i).val := by
        simp [List.map_ofFn, Function.comp_def]
      rw [hbits_map] at hsound
      dsimp only at hy
      rw [hi_eq, hm_eq] at hy
      rcases hres : run (exactDataOf d (mfTapeFor A b d) (subTapeFor C_tape d_tape d.n d.m d.U),
          List.ofFn fun i => (bits i).val) with ⟨flag, feas, flows⟩
      rw [hres] at hsound hy
      simp only [postOut] at hy
      by_cases hf0 : flag = 0
      · rw [if_pos hf0] at hy; cases hy
      · rw [if_neg hf0] at hy
        have hf1 : flag = 1 := by rcases hsound.1 with h | h; exact absurd h hf0; exact h
        by_cases hfe0 : feas = 0
        · rw [if_pos hfe0] at hy
          injection hy with hy_eq; subst hy_eq
          left
          refine ⟨rfl, fun ⟨f, hf⟩ => hsound.2.1 hf1 hfe0 ⟨f, (exactFeasible_iff_data cap cost dem hE f).mp hf⟩⟩
        · rw [if_neg hfe0] at hy
          injection hy with hy_eq; subst hy_eq
          right
          obtain ⟨_, hfeasD, hoptD⟩ := hsound.2.2 hf1 hfe0
          let f : Fin m → ℕ := fun e => flows.getD e.val 0
          refine ⟨f, rfl, (exactFeasible_iff_data cap cost dem hE f).mpr hfeasD, fun g hg => ?_⟩
          rw [flowCost_eq_data cap cost dem hE (fun e => (f e : ℤ)),
              flowCost_eq_data cap cost dem hE (fun e => (g e : ℤ))]
          exact hoptD g ((exactFeasible_iff_data cap cost dem hE g).mp hg))
    (fun x => by
      rcases x with ⟨n, m, G, cap, cost, dem⟩
      set x : PubInput := ⟨n, m, G, cap, cost, dem⟩
      by_cases hval : isValidInput x = true
      · obtain ⟨hV, hE⟩ : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ := by
          simpa [isValidInput, x] using hval
        have hm_eq : metaOf x = [1, m] := by unfold metaOf; rw [if_pos hval]
        let d := mkExactMCData G cap cost dem hE
        have ht_eq : tapeLenOf A b C_tape d_tape x = totalTapeFor A b C_tape d_tape d := by
          unfold tapeLenOf; dsimp only [x]; rw [dif_pos ⟨hV, hE⟩]
        have hi_eq : innerDataOf A b C_tape d_tape x =
            exactDataOf d (mfTapeFor A b d) (subTapeFor C_tape d_tape d.n d.m d.U) := by
          unfold innerDataOf; dsimp only [x]; rw [dif_pos ⟨hV, hE⟩]
        obtain ⟨badB, hfrac, hgood⟩ := (hSolver d).2.1
        have hfracQ : tapeFraction (totalTapeFor A b C_tape d_tape d) badB ≤
            1 / ((n + m + 2 : ℚ)) ^ a := by
          have : (tapeFraction (totalTapeFor A b C_tape d_tape d) badB : ℝ) ≤
              ((1 / ((n + m + 2 : ℚ)) ^ a : ℚ) : ℝ) := by
            simpa [d, mkExactMCData] using hfrac
          exact_mod_cast this
        refine le_trans ?_ hfracQ
        unfold tapeFraction
        refine div_le_div₀ (by positivity) ?_ (by positivity) (by rw [ht_eq])
        have hcard : (Finset.univ.filter (fun bits : Fin (tapeLenOf A b C_tape d_tape x) → Fin 2 =>
            bad x bits)).card ≤
            (Finset.univ.filter (fun bits : Fin (totalTapeFor A b C_tape d_tape d) → Fin 2 =>
              badB ((List.ofFn bits).map finTwoEquiv))).card := by
          refine Finset.card_le_card_of_injOn (fun bits i => bits (i.cast ht_eq.symm)) ?_ ?_
          · intro bits hbits
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hbits ⊢
            by_contra hnbad
            have hfl1 := hgood ((List.ofFn fun i : Fin (totalTapeFor A b C_tape d_tape d) =>
                bits (i.cast ht_eq.symm)).map finTwoEquiv) (by simp) hnbad
            have hmap_eq : (((List.ofFn fun i : Fin (totalTapeFor A b C_tape d_tape d) =>
                bits (i.cast ht_eq.symm)).map finTwoEquiv).map fun b => if b then 1 else 0) =
                List.ofFn fun i : Fin (tapeLenOf A b C_tape d_tape x) => (bits i).val := by
              apply List.ext_getElem (by simp [ht_eq])
              intro i hi1 hi2
              simp only [List.getElem_map, List.getElem_ofFn, Fin.cast_mk]
              have hi' : i < tapeLenOf A b C_tape d_tape x := by simpa using hi2
              generalize bits ⟨i, hi'⟩ = bit
              fin_cases bit <;> rfl
            rw [hmap_eq] at hfl1
            dsimp only [bad] at hbits
            rw [hm_eq, hi_eq] at hbits
            rcases hres : run (exactDataOf d (mfTapeFor A b d) (subTapeFor C_tape d_tape d.n d.m d.U),
                List.ofFn fun i => (bits i).val) with ⟨flag, feas, flows⟩
            rw [hres] at hfl1 hbits
            dsimp only at hfl1
            simp [postOut, hfl1] at hbits
            split_ifs at hbits <;> cases hbits
          · intro b1 _ b2 _ heq
            funext i
            have := congrFun heq (i.cast ht_eq)
            simpa using this
        exact_mod_cast hcard
      · have hempty : Finset.univ.filter (fun bits : Fin (tapeLenOf A b C_tape d_tape x) → Fin 2 =>
            bad x bits) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro bits _
          dsimp only [bad]
          have hm0 : metaOf x = [0, 0] := by unfold metaOf; rw [if_neg hval]
          rw [hm0]; simp [postOut]
        rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
        positivity)
    (fun ⟨n, m, _⟩ => by
      have hm : (2 : ℚ) ≤ (n + m + 2 : ℚ) := by norm_cast; omega
      simpa [a] using one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 2) hm)
  refine ⟨C * (2 * M), max d_cost 1, ?_⟩
  have htime : (fun x : PubInput =>
      let U := max (sSup (Set.range x.2.2.2.1))
        (max (sSup (Set.range fun e => (x.2.2.2.2.1 e).natAbs))
             (sSup (Set.range fun v => (x.2.2.2.2.2 v).natAbs)))
      ((C * (2 * M) * (x.1 + x.2.1 + 1) * (Nat.log 2 (x.1 + x.2.1 + U + 2) + 1) ^ max d_cost 1 : ℕ) : ℝ)) =
      (fun x => ((C * (2 * M * budget x) : ℕ) : ℝ)) := by
    funext ⟨n, m, G, cap, cost, dem⟩
    congr 1; dsimp only [budget, logU]; ring
  rw [htime]
  exact hLV

end Formalgo.Algorithms.Flow.LLMUnchecked.ExactMinCost
