import Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.Proof

set_option linter.all false

/-! # Edge-indexed statement bridge for multicommodity flow problems

LLM-generated; not checked by a human.

Adapts `LLMUnchecked.Multicommodity.{kCommodityPairFlow, kCommodityFlow, kMultiflow}` from
`Fin k → Fin m → ℝ` flows to cleaner `Fin k → G.edgeSet → ℝ` flows with native `ℤ`/`ℚ`
inputs/outputs and no artificial `U` or `D` parameters, so `Formalgo/Algorithms/Flow/Statement.lean`
can invoke them in one line each with zero circular imports.
-/

set_option synthInstance.maxSize 512

namespace Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity

open Formalgo Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.Codec

noncomputable def netInE {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) (f : G.edgeSet → ℝ)
    (v : Fin n) : ℝ :=
  open Classical in
  ∑ e : G.edgeSet, ((if (G.endpoints e).2 = v then f e else 0) -
    (if (G.endpoints e).1 = v then f e else 0))

noncomputable def congestionE {n m k : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cap : G.edgeSet → ℝ) (f : Fin k → G.edgeSet → ℝ) : ℝ :=
  open Classical in
  if h : Nonempty G.edgeSet then
    Finset.univ.sup' ⟨h.some, Finset.mem_univ _⟩ fun e : G.edgeSet => (∑ i, f i e) / cap e
  else 0

def PairFeasibleE {n m k : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (src sink : Fin k → Fin n) (dem : Fin k → ℝ) (f : Fin k → G.edgeSet → ℝ) : Prop :=
  (∀ i e, 0 ≤ f i e) ∧
  ∀ i v, netInE G (f i) v = if v = sink i then dem i else if v = src i then -dem i else 0

def CommFeasibleE {n m k : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (dem : Fin k → Fin n → ℝ) (f : Fin k → G.edgeSet → ℝ) : Prop :=
  (∀ i e, 0 ≤ f i e) ∧ ∀ i v, netInE G (f i) v = dem i v

def MultiflowFeasibleE {n m k : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (cap : G.edgeSet → ℝ) (src sink : Fin k → Fin n) (f : Fin k → G.edgeSet → ℝ) : Prop :=
  (∀ i e, 0 ≤ f i e) ∧
  (∀ e : G.edgeSet, (∑ i, f i e) ≤ cap e) ∧
  (∀ i v, v ≠ src i → v ≠ sink i → netInE G (f i) v = 0) ∧
  (∀ i, netInE G (f i) (src i) = -netInE G (f i) (sink i))

noncomputable def totalValueE {n m k : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (sink : Fin k → Fin n) (f : Fin k → G.edgeSet → ℝ) : ℝ :=
  ∑ i, netInE G (f i) (sink i)

private noncomputable def extFlow {n m k : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (g : Fin k → G.edgeSet → ℝ) : Fin k → Fin m → ℝ :=
  fun i e => open Classical in if h : e ∈ G.edgeSet then g i ⟨e, h⟩ else 0

private theorem netIn'_extFlow {n m k : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (g : Fin k → G.edgeSet → ℝ) (i : Fin k) (v : Fin n) :
    netIn' G (extFlow g i) v = netInE G (g i) v := by
  classical
  unfold netIn' netInE extFlow
  refine Finset.sum_congr rfl fun e _ => by simp [e.2]

private theorem congestion'_extFlow {n m k : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (cap : G.edgeSet → ℝ) (g : Fin k → G.edgeSet → ℝ) :
    congestion' G cap (extFlow g) = congestionE G cap g := by
  classical
  unfold congestion' congestionE extFlow
  split_ifs with h
  · congr 1; funext e
    congr 1; refine Finset.sum_congr rfl fun i _ => by simp [e.2]
  · rfl

def validPairSpecE : PairInput → Option MultiFlowOutput → Prop := fun x output =>
  let ⟨n, m, k, G, cap, comm, eps⟩ := x
  G.vertexSet = Set.univ → G.edgeSet = Set.univ →
  1 ≤ k → 0 < eps → eps ≤ 1 →
  (∀ e, 1 ≤ cap e) →
  (∀ i, 1 ≤ (comm i).2.2) →
  ∀ (hsrc : ∀ i, (comm i).1 < n) (hsink : ∀ i, (comm i).2.1 < n),
  (∀ i, (comm i).1 ≠ (comm i).2.1) →
    let src : Fin k → Fin n := fun i => ⟨(comm i).1, hsrc i⟩
    let sink : Fin k → Fin n := fun i => ⟨(comm i).2.1, hsink i⟩
    let dem : Fin k → ℝ := fun i => ((comm i).2.2 : ℝ)
    let capR : G.edgeSet → ℝ := fun e => (cap e : ℝ)
    match output with
    | none => ¬ ∃ g, PairFeasibleE G src sink dem g
    | some out =>
        ∃ f : Fin k → Fin m → ℚ, out = ⟨k, m, f⟩ ∧
          let fR : Fin k → G.edgeSet → ℝ := fun i e => (f i e.1 : ℝ)
          PairFeasibleE G src sink dem fR ∧
          ∀ g, PairFeasibleE G src sink dem g →
            congestionE G capR fR ≤ (1 + (eps : ℝ)) * congestionE G capR g

def validCommSpecE : CommInput → MultiFlowOutput → Prop := fun x output =>
  let ⟨n, m, k, G, cap, dem, start, eps⟩ := x
  G.vertexSet = Set.univ → G.edgeSet = Set.univ →
  1 ≤ k → 0 < eps → eps ≤ 1 →
  (∀ e, 1 ≤ cap e) →
  (∀ i e, 1 ≤ start i e) →
  let demR : Fin k → Fin n → ℝ := fun i v => (dem i v : ℝ)
  let capR : G.edgeSet → ℝ := fun e => (cap e : ℝ)
  CommFeasibleE G demR (fun i e => (start i e : ℝ)) →
    ∃ f : Fin k → Fin m → ℚ, output = ⟨k, m, f⟩ ∧
      let fR : Fin k → G.edgeSet → ℝ := fun i e => (f i e.1 : ℝ)
      CommFeasibleE G demR fR ∧
      ∀ g, CommFeasibleE G demR g →
        congestionE G capR fR ≤ (1 + (eps : ℝ)) * congestionE G capR g

def validMultiSpecE : MultiflowInput → MultiFlowOutput → Prop := fun x output =>
  let ⟨n, m, k, G, cap, pairs, eps⟩ := x
  G.vertexSet = Set.univ → G.edgeSet = Set.univ →
  1 ≤ k → 0 < eps → eps ≤ 1 →
  (∀ e, 1 ≤ cap e) →
  ∀ (hsrc : ∀ i, (pairs i).1 < n) (hsink : ∀ i, (pairs i).2 < n),
  (∀ i, (pairs i).1 ≠ (pairs i).2) →
    let src : Fin k → Fin n := fun i => ⟨(pairs i).1, hsrc i⟩
    let sink : Fin k → Fin n := fun i => ⟨(pairs i).2, hsink i⟩
    let capR : G.edgeSet → ℝ := fun e => (cap e : ℝ)
    ∃ f : Fin k → Fin m → ℚ, output = ⟨k, m, f⟩ ∧
      let fR : Fin k → G.edgeSet → ℝ := fun i e => (f i e.1 : ℝ)
      MultiflowFeasibleE G capR src sink fR ∧
      ∀ g, MultiflowFeasibleE G capR src sink g →
        (1 - (eps : ℝ)) * totalValueE G sink g ≤ totalValueE G sink fR

theorem kCommodityPairFlowE (a : ℕ) (spec : IOSpec PairInput (Option MultiFlowOutput))
    (hspec : ∀ x y, validPairSpecE x y → spec.valid x y) :
    ∃ c d, (tdWordRAM.withChannel [.less, .add, .sub, .mul, .div]).SolvableZeroError
      uniformWordStream spec
      (fun ⟨n, m, k, _, cap, comm, eps⟩ =>
        let M := max (sSup (Set.range cap)) (sSup (Set.range fun i => (comm i).2.2))
        c * ((k + 1) * (n + m + 1)) * (eps.den / eps.num.toNat + 1) *
          (Nat.log 2 ((k + 1) * (n + m + 1) + M + eps.den + 2) + 1) ^ d)
      (fun ⟨n, m, k, _, _, _, _⟩ => 1 - 1 / ((k * (n + m) + 2 : ℝ)) ^ a) :=
  kCommodityPairFlow a spec fun x y h =>
    hspec x y fun hV hE hk hePos heLe hcap hdem hsrc hsink hne => by
      classical
      have h' := h hV hE hk hePos heLe hcap hdem hsrc hsink hne
      cases y with
      | none =>
        dsimp only; rintro ⟨g, hg⟩
        refine h' ⟨extFlow g, fun i e => ?_, fun i v => by rw [netIn'_extFlow]; exact hg.2 i v⟩
        unfold extFlow; split_ifs with he
        · exact hg.1 i ⟨e, he⟩
        · exact le_rfl
      | some out =>
        obtain ⟨f, hout, hfeas, hopt⟩ := h'
        refine ⟨f, hout, ⟨fun i e => hfeas.1 i e.1, hfeas.2⟩, fun g hg => ?_⟩
        have ho := hopt (extFlow g) ⟨fun i e => by
          unfold extFlow; split_ifs with he
          · exact hg.1 i ⟨e, he⟩
          · exact le_rfl,
          fun i v => by rw [netIn'_extFlow]; exact hg.2 i v⟩
        rw [congestion'_extFlow] at ho; exact ho

theorem kCommodityFlowE (a : ℕ) (spec : IOSpec CommInput MultiFlowOutput)
    (hspec : ∀ x y, validCommSpecE x y → spec.valid x y) :
    ∃ c d, (tdWordRAM.withChannel [.less, .add, .sub, .mul, .div]).SolvableZeroError
      uniformWordStream spec
      (fun ⟨n, m, k, G, cap, dem, start, eps⟩ =>
        let M := max (sSup (Set.range cap))
          (max (sSup (Set.range fun p : Fin k × Fin n => (dem p.1 p.2).natAbs))
               (sSup (Set.range fun p : Fin k × G.edgeSet => start p.1 p.2)))
        c * ((k + 1) * (n + m + 1)) * (eps.den / eps.num.toNat + 1) *
          (Nat.log 2 ((k + 1) * (n + m + 1) + M + eps.den + 2) + 1) ^ d)
      (fun ⟨n, m, k, _, _, _, _, _⟩ => 1 - 1 / ((k * (n + m) + 2 : ℝ)) ^ a) :=
  kCommodityFlow a spec fun x y h =>
    hspec x y fun hV hE hk hePos heLe hcap hst hfeasSt => by
      classical
      have hfeasSt' : CommFeasible' x.2.2.2.1 (fun i v => (x.2.2.2.2.2.1 i v : ℝ))
          (extFlow (fun i e => (x.2.2.2.2.2.2.1 i e : ℝ))) :=
        ⟨fun i e => by
          unfold extFlow; split_ifs with he
          · exact hfeasSt.1 i ⟨e, he⟩
          · exact le_rfl,
         fun i v => by rw [netIn'_extFlow]; exact hfeasSt.2 i v⟩
      obtain ⟨f, hout, hfeas, hopt⟩ := h hV hE hk hePos heLe hcap hst hfeasSt'
      refine ⟨f, hout, ⟨fun i e => hfeas.1 i e.1, hfeas.2⟩, fun g hg => ?_⟩
      have ho := hopt (extFlow g) ⟨fun i e => by
        unfold extFlow; split_ifs with he
        · exact hg.1 i ⟨e, he⟩
        · exact le_rfl,
        fun i v => by rw [netIn'_extFlow]; exact hg.2 i v⟩
      rw [congestion'_extFlow] at ho; exact ho

theorem kMultiflowE (a : ℕ) (spec : IOSpec MultiflowInput MultiFlowOutput)
    (hspec : ∀ x y, validMultiSpecE x y → spec.valid x y) :
    ∃ c d, (tdWordRAM.withChannel [.less, .add, .sub, .mul, .div]).SolvableZeroError
      uniformWordStream spec
      (fun ⟨n, m, k, _, cap, _, eps⟩ =>
        let M := sSup (Set.range cap)
        c * ((k + 1) * (n + m + 1)) * (eps.den / eps.num.toNat + 1) *
          (Nat.log 2 ((k + 1) * (n + m + 1) + M + eps.den + 2) + 1) ^ d)
      (fun ⟨n, m, k, _, _, _, _⟩ => 1 - 1 / ((k * (n + m) + 2 : ℝ)) ^ a) :=
  kMultiflow a spec fun x y h =>
    hspec x y fun hV hE hk hePos heLe hcap hsrc hsink hne => by
      classical
      obtain ⟨f, hout, hfeas, hopt⟩ := h hV hE hk hePos heLe hcap hsrc hsink hne
      refine ⟨f, hout, ⟨fun i e => hfeas.1 i e.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2⟩,
        fun g hg => ?_⟩
      have hgf : MultiflowFeasible' x.2.2.2.1 (fun e => (x.2.2.2.2.1 e : ℝ))
          (fun i => ⟨(x.2.2.2.2.2.1 i).1, hsrc i⟩) (fun i => ⟨(x.2.2.2.2.2.1 i).2, hsink i⟩)
          (extFlow g) :=
        ⟨fun i e => by
          unfold extFlow; split_ifs with he
          · exact hg.1 i ⟨e, he⟩
          · exact le_rfl,
         fun e => by
           have hse : (∑ i, extFlow g i e.1) = ∑ i, g i e :=
             Finset.sum_congr rfl fun i _ => by unfold extFlow; simp [e.2]
           rw [hse]; exact hg.2.1 e,
         fun i v h1 h2 => by rw [netIn'_extFlow]; exact hg.2.2.1 i v h1 h2,
         fun i => by rw [netIn'_extFlow, netIn'_extFlow]; exact hg.2.2.2 i⟩
      have ho := hopt (extFlow g) hgf
      have htv : totalValue' x.2.2.2.1 (fun i => ⟨(x.2.2.2.2.2.1 i).2, hsink i⟩) (extFlow g) =
          totalValueE x.2.2.2.1 (fun i => ⟨(x.2.2.2.2.2.1 i).2, hsink i⟩) g := by
        unfold totalValue' totalValueE; refine Finset.sum_congr rfl fun i _ => netIn'_extFlow g i _
      rw [htv] at ho; exact ho

end Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity
