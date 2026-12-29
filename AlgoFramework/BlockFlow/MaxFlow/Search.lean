import BlockFlow.MaxFlow.Reduction

/-!
# Binary search for the maximum flow value (task F2)

A decision procedure `dec : ℕ → Bool` is *sound* if `dec F = true` comes with an integral flow
of value `F` and `dec F = false` rules out every *real* flow of value `F`. The solver provides
exactly this: rounding certifies `true`, and the optimality certificate shows `OPT > 0`, hence
no real flow (`OPT_eq_zero_real`). Real feasibility is downward closed (scaling), so a sound
`dec` is monotone, and binary search over `[0, Σ u]` returns the maximum flow value. No
max-flow/min-cut theorem and no flow decomposition are needed.

Frozen (manager-written, PLAN D10).
-/

namespace BlockFlow.MaxFlow.Input

open BlockFlow Finset

variable {P : Input}

/-- A real flow of value exactly `F`. -/
def RealFeasible (P : Input) (F : ℝ) : Prop :=
  ∃ f : Fin P.m → ℝ, (∀ e, 0 ≤ f e ∧ f e ≤ P.cap e) ∧
    (∀ v, v ≠ P.s → v ≠ P.t → P.G.inflow f v = 0) ∧ P.G.inflow f P.t = F

-- Sketch: scale g by F/V (V = value g ≥ F ≥ 0; if V = 0 then F = 0 and use g·0): bounds scale
-- down, conservation and the value are linear (`Digraph.inflow_smul`), push casts ℤ → ℝ.
/-- Integral flows can be scaled down to any smaller real value. -/
theorem realFeasible_of_le {g : Fin P.m → ℕ} (hg : P.IsFlow g) {F : ℝ} (hF0 : 0 ≤ F)
    (hF : F ≤ P.value g) : P.RealFeasible F := by
  let V : ℝ := (P.value g : ℝ)
  let a : ℝ := F / V
  have hV0 : 0 ≤ V := le_trans hF0 hF
  have ha0 : 0 ≤ a := div_nonneg hF0 hV0
  have ha1 : a ≤ 1 := by
    by_cases hV : V = 0
    · have hVeq : (P.value g : ℝ) = 0 := by simpa [V] using hV
      have hFz : F = 0 := le_antisymm (by rw [hVeq] at hF; exact hF) hF0
      simp [a, hFz, hV]
    · have hVpos : 0 < V := lt_of_le_of_ne hV0 (Ne.symm hV)
      rw [div_le_one hVpos]
      exact hF
  refine ⟨fun e => a * (g e : ℝ), ?_, ?_, ?_⟩
  · intro e
    have hg0 : (0 : ℝ) ≤ (g e : ℝ) := by positivity
    have hgc : (g e : ℝ) ≤ (P.cap e : ℝ) := by exact_mod_cast hg.1 e
    constructor
    · exact mul_nonneg ha0 hg0
    · nlinarith
  · intro v hvs hvt
    have hf : (fun e => a * (g e : ℝ)) = a • (fun e => (g e : ℝ)) := by
      funext e
      simp [Pi.smul_apply, smul_eq_mul]
    rw [hf, P.G.inflow_smul, inflow_natCast, hg.2 v hvs hvt]
    simp
  · have hf : (fun e => a * (g e : ℝ)) = a • (fun e => (g e : ℝ)) := by
      funext e
      simp [Pi.smul_apply, smul_eq_mul]
    have hmul : a * V = F := by
      by_cases hV : V = 0
      · have hVeq : (P.value g : ℝ) = 0 := by simpa [V] using hV
        have hFz : F = 0 := le_antisymm (by rw [hVeq] at hF; exact hF) hF0
        simp [a, hFz, hV]
      · exact div_mul_cancel₀ F hV
    rw [hf, P.G.inflow_smul, inflow_natCast]
    change a * (P.value g : ℝ) = F
    simpa [V] using hmul

-- Sketch: as `OPT_eq_zero` (F1) but starting from a real flow: extend by zeros on auxiliary edges
-- to a feasible point of objective 0 (`objective_eq`); OPT ≥ 0 (`objective_nonneg`) and
-- OPT ≤ 0 (`OPT_le`).
/-- A real flow of value `F` gives `OPT = 0` for the reduced instance. -/
theorem OPT_eq_zero_real (F : ℕ) (hcap : ∀ e, 0 < P.cap e) (h : P.RealFeasible F) :
    (P.reduced F hcap).OPT = 0 := by
  rcases h with ⟨f, hf_bounds, hf_cons, hf_val⟩
  let g : Fin (P.m + (2 * P.n + 2)) → ℝ :=
    Fin.addCases f (fun _ : Fin (2 * P.n + 2) => (0 : ℝ))
  have hg_left : ∀ e : Fin P.m, g (Fin.castAdd (2 * P.n + 2) e) = f e := by
    intro e; simp [g]
  have hg_right : ∀ k : Fin (2 * P.n + 2), g (Fin.natAdd P.m k) = 0 := by
    intro k; simp [g]
  have hred_inflow : ∀ v : Fin P.n, P.redGraph.inflow g v = P.G.inflow f v := by
    intro v
    exact redGraph_inflow_ext P f v
  have hfeas : (P.reduced F hcap).Feasible g := by
    constructor
    · intro e
      refine Fin.addCases (motive := fun e =>
        (0 : ℝ) ≤ g e ∧ g e ≤ (P.reduced F hcap).upper e) ?_ ?_ e
      · intro i
        rw [hg_left i]
        simp only [reduced, Fin.addCases_left]
        exact ⟨(hf_bounds i).1, (hf_bounds i).2⟩
      · intro k
        rw [hg_right k]
        simp only [reduced, Fin.addCases_right]
        constructor
        · norm_num
        · have hpos : 0 < P.Ubig F := by
            unfold Ubig
            positivity
          exact_mod_cast (le_of_lt hpos)
    · intro v
      change P.redGraph.inflow g v = P.demandOf F v
      by_cases hvs : v = P.s
      · subst v
        rw [hred_inflow, demandOf_s P F]
        have hrest : (∑ w with w ≠ P.s, P.G.inflow f w) = (F : ℝ) := by
          have hcongr : (∑ w with w ≠ P.s, P.G.inflow f w) =
              ∑ w with w ≠ P.s, P.demandOf F w := by
            apply Finset.sum_congr rfl
            intro w hw
            have hws : w ≠ P.s := (Finset.mem_filter.mp hw).2
            by_cases hwt : w = P.t
            · subst w
              rw [hf_val, demandOf_t P F]
            · rw [hf_cons w hws hwt, demandOf_other P F w hws hwt]
          rw [hcongr]
          have hdem := sum_demandOf P F
          rw [sum_ne_s P (P.demandOf F), demandOf_s P F] at hdem
          linarith
        have htot := P.G.sum_inflow f
        rw [sum_ne_s P (fun w => P.G.inflow f w)] at htot
        rw [hrest] at htot
        linarith
      · by_cases hvt : v = P.t
        · subst v
          rw [hred_inflow, demandOf_t P F, hf_val]
        · rw [hred_inflow, demandOf_other P F v hvs hvt, hf_cons v hvs hvt]
  have hobj : (P.reduced F hcap).objective g = 0 := by
    rw [objective_eq (P := P) F hcap g]
    apply Finset.sum_eq_zero
    intro k _
    exact hg_right k
  have hOPTle : (P.reduced F hcap).OPT ≤ 0 := by
    have hle := (P.reduced F hcap).OPT_le hfeas
    rw [hobj] at hle
    exact hle
  obtain ⟨x, hx, hxopt⟩ := (P.reduced F hcap).exists_optimal ⟨g, hfeas⟩
  have hxnn := (P.reduced F hcap).objective_nonneg (fun e => (hx.1 e).1)
  rw [hxopt] at hxnn
  linarith

-- Sketch: value g = inflow at t = Σ_{e into t} g e − Σ_{e out of t} g e ≤ Σ_e cap e = capSum.
/-- Flow values are at most the total capacity. -/
theorem value_le_capSum {g : Fin P.m → ℕ} (hg : P.IsFlow g) : P.value g ≤ P.capSum := by
  calc P.value g = ∑ e : Fin P.m,
      ((if P.G.head e = P.t then (g e : ℤ) else 0) -
        (if P.G.tail e = P.t then (g e : ℤ) else 0)) := rfl
    _ ≤ ∑ e : Fin P.m, (P.cap e : ℤ) := by
        apply Finset.sum_le_sum
        intro e _
        have hle : (g e : ℤ) ≤ (P.cap e : ℤ) := by exact_mod_cast hg.1 e
        have hnn : (0 : ℤ) ≤ (g e : ℤ) := by exact_mod_cast Nat.zero_le (g e)
        have hcapnn : (0 : ℤ) ≤ (P.cap e : ℤ) := by
          exact_mod_cast Nat.zero_le (P.cap e)
        split_ifs with hh ht
        · simp only [sub_self]
          exact hcapnn
        · simpa using hle
        · simp only [zero_sub]
          linarith
        · simp only [sub_zero]
          exact hcapnn
    _ = (P.capSum : ℤ) := by
        unfold Input.capSum
        push_cast
        rfl

/-- Largest `F ∈ [0, B]` with `dec F` (binary search; `dec 0` is assumed true). -/
def searchMax (dec : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
      if hi ≤ lo then lo
      else
        let mid := (lo + hi + 1) / 2
        if dec mid then searchMax dec fuel mid hi else searchMax dec fuel lo (mid - 1)

/-- A sound decision procedure for the flow value. -/
structure SoundDec (P : Input) (dec : ℕ → Bool) : Prop where
  yes : ∀ F, dec F = true → P.Feasible F
  no : ∀ F, dec F = false → ¬ P.RealFeasible F

-- Sketch: (monotone) if dec F = true and F' ≤ F then dec F' = true: otherwise ¬RealFeasible F',
-- but Feasible F gives an integral flow of value F ≥ F', so RealFeasible F' (`realFeasible_of_le`).
-- (search) invariant dec lo = true ∧ (∀ F, hi < F → F ≤ B → dec F = false) … standard: with fuel
-- ≥ B + 1 the result F* satisfies dec F* = true and dec (F*+1) = false or F* = B. (optimality) any
-- flow g has value ≤ capSum = B (`value_le_capSum`); if value g > F* then F* < B and
-- RealFeasible (F* + 1) (`realFeasible_of_le`), contradicting dec (F*+1) = false via `no`.
private lemma searchMax_aux {dec : ℕ → Bool}
    (hmono : ∀ F F', F' ≤ F → dec F = true → dec F' = true)
    (B : ℕ) :
    ∀ (fuel lo hi : ℕ), lo ≤ hi → hi - lo ≤ fuel →
      dec lo = true →
      (∀ F, hi < F → F ≤ B → dec F = false) →
      lo ≤ searchMax dec fuel lo hi ∧
        searchMax dec fuel lo hi ≤ hi ∧
        dec (searchMax dec fuel lo hi) = true ∧
        (∀ F, searchMax dec fuel lo hi < F → F ≤ B → dec F = false) := by
  intro fuel
  induction fuel with
  | zero =>
      intro lo hi hlo hdist hdec hup
      have hhi : hi = lo := by omega
      subst hi
      simp only [searchMax]
      exact ⟨le_rfl, le_rfl, hdec, hup⟩
  | succ fuel ih =>
      intro lo hi hlo hdist hdec hup
      by_cases hle : hi ≤ lo
      · have hstep : searchMax dec (fuel + 1) lo hi = lo := by
          simp only [searchMax]
          rw [if_pos hle]
        rw [hstep]
        refine ⟨le_rfl, hlo, hdec, ?_⟩
        intro F hF hFB
        exact hup F (lt_of_le_of_lt hle hF) hFB
      · set mid := (lo + hi + 1) / 2 with hmiddef
        have hmid_gt : lo < mid := by omega
        have hmid_le : mid ≤ hi := by omega
        have hstep : searchMax dec (fuel + 1) lo hi =
            if dec mid = true then searchMax dec fuel mid hi
            else searchMax dec fuel lo (mid - 1) := by
          simp only [searchMax]
          rw [if_neg hle]
        rw [hstep]
        by_cases hdm : dec mid = true
        · rw [if_pos hdm]
          have hres := ih mid hi hmid_le (by omega) hdm hup
          rcases hres with ⟨hlo', hhi', hdec', hup'⟩
          exact ⟨le_trans (le_of_lt hmid_gt) hlo', hhi', hdec', hup'⟩
        · have hdmf : dec mid = false := by
            cases h : dec mid <;> simp_all
          rw [if_neg hdm]
          have hup_new : ∀ F, mid - 1 < F → F ≤ B → dec F = false := by
            intro F hF hFB
            have hmid_le_F : mid ≤ F := by omega
            cases hFd : dec F with
            | false => rfl
            | true =>
                exfalso
                have hmidtrue : dec mid = true := hmono F mid hmid_le_F hFd
                rw [hdmf] at hmidtrue
                exact Bool.noConfusion hmidtrue
          have hlo' : lo ≤ mid - 1 := by omega
          have hres := ih lo (mid - 1) hlo' (by omega) hdec hup_new
          rcases hres with ⟨hlo_r, hhi_r, hdec_r, hup_r⟩
          exact ⟨hlo_r, le_trans hhi_r (by omega), hdec_r, hup_r⟩

/-- **Binary search finds the maximum flow value.** -/
theorem searchMax_spec {dec : ℕ → Bool} (hdec : SoundDec P dec) (h0 : dec 0 = true) :
    let F := searchMax dec (P.capSum + 1) 0 P.capSum
    P.Feasible F ∧ ∀ g, P.IsFlow g → P.value g ≤ F := by
  have hmono : ∀ F F', F' ≤ F → dec F = true → dec F' = true := by
    intro F F' hle hdecF
    cases hdecF' : dec F' with
    | true => rfl
    | false =>
        exfalso
        apply hdec.no F' hdecF'
        rcases hdec.yes F hdecF with ⟨g, hg, hval⟩
        have hvalR : (P.value g : ℝ) = (F : ℝ) := by
          rw [hval]
          simp
        have hbound : (F' : ℝ) ≤ (P.value g : ℝ) := by
          rw [hvalR]
          exact_mod_cast hle
        exact realFeasible_of_le hg (by positivity) hbound
  have hres := searchMax_aux hmono P.capSum (P.capSum + 1) 0 P.capSum
    (Nat.zero_le _) (by omega) h0 (by intro F hF hFB; omega)
  rcases hres with ⟨hlo, hhi, hdecF, hup⟩
  let F := searchMax dec (P.capSum + 1) 0 P.capSum
  change P.Feasible F ∧ ∀ g, P.IsFlow g → P.value g ≤ F
  have hF_le_B : F ≤ P.capSum := hhi
  have hF_dec : dec F = true := hdecF
  constructor
  · exact hdec.yes F hF_dec
  · intro g hg
    by_contra hnot
    have hgt : (F : ℤ) < P.value g := by omega
    have hsucc_val : ((F + 1 : ℕ) : ℤ) ≤ P.value g := by omega
    have hvB := value_le_capSum hg
    have hFB : F + 1 ≤ P.capSum := by
      have hZ : ((F + 1 : ℕ) : ℤ) ≤ (P.capSum : ℤ) := le_trans hsucc_val hvB
      exact_mod_cast hZ
    have hfalse : dec (F + 1) = false := hup (F + 1) (by omega) hFB
    have hbound : ((F + 1 : ℕ) : ℝ) ≤ (P.value g : ℝ) := by
      exact_mod_cast hsucc_val
    exact (hdec.no (F + 1) hfalse) (realFeasible_of_le hg (by positivity) hbound)

end BlockFlow.MaxFlow.Input
