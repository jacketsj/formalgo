import Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.Codec

set_option linter.all false

/-! # Linear-time `AlgoIR` pre-codecs for `kCommodityPairFlow` and `kMultiflow`

LLM-generated; not checked by a human.

Parses `PairInput` / `MultiflowInput` (with `eps : ℚ` and no artificial `U`), computes the exact
scaling `M_eff = max 1 M`, `U_int = M_eff * eps.den`, `eps_int = eps.num.natAbs * M_eff`, and
emits `(bits, ([valid, k, m, maxVal], innerSections))` in linear time.
-/

set_option linter.style.longLine false
set_option synthInstance.maxSize 512

namespace Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PrePairMulti

open Formalgo Formalgo.Lib.IR
open Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
open Formalgo.Algorithms.Flow.LLMUnchecked.ChannelHelpers
open Formalgo.Algorithms.BlockConvexFlow.Word
open BlockFlow.Word.Applications.Multi
open Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.Codec

/-! ## 1. `sSup` and `ℚ` helpers -/

theorem le_sSup_range {α : Type*} [Finite α] (f : α → ℕ) (a : α) :
    f a ≤ sSup (Set.range f) :=
  le_csSup (Set.finite_range f).bddAbove ⟨a, rfl⟩

theorem sSup_range_le {α : Type*} [Finite α] (f : α → ℕ) {B : ℕ} (h : ∀ a, f a ≤ B) :
    sSup (Set.range f) ≤ B := by
  by_cases hne : (Set.range f).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨a, rfl⟩
    exact h a
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le B

theorem foldl_max_ge_init (l : List ℕ) (init : ℕ) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a t ih => exact (le_max_left init a).trans (ih (max init a))

theorem foldl_max_ge_mem {l : List ℕ} {init x : ℕ} (hx : x ∈ l) : x ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => cases hx
  | cons a t ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right init x).trans (foldl_max_ge_init t (max init x))
    · exact ih hx

theorem foldl_max_le {l : List ℕ} {init B : ℕ} (hinit : init ≤ B) (hl : ∀ x ∈ l, x ≤ B) :
    l.foldl max init ≤ B := by
  induction l generalizing init with
  | nil => exact hinit
  | cons a t ih =>
    exact ih (max_le hinit (hl a List.mem_cons_self)) (fun x hx => hl x (List.mem_cons_of_mem _ hx))

theorem foldl_max_eq_max_sSup {α : Type*} [Finite α] (f : α → ℕ) (l : List ℕ) (init : ℕ)
    (hl : ∀ x, x ∈ l ↔ x ∈ Set.range f) :
    l.foldl max init = max init (sSup (Set.range f)) := by
  apply le_antisymm
  · refine foldl_max_le (le_max_left _ _) fun x hx => ?_
    obtain ⟨a, rfl⟩ := (hl x).mp hx
    exact (le_sSup_range f a).trans (le_max_right _ _)
  · refine max_le (foldl_max_ge_init l init) (sSup_range_le f fun a => ?_)
    exact foldl_max_ge_mem ((hl (f a)).mpr ⟨a, rfl⟩)

theorem rat_pos_le_one_iff (q : ℚ) :
    (0 < q ∧ q ≤ 1) ↔ (¬ q.num < 0 ∧ 1 ≤ q.num.natAbs ∧ q.num.natAbs ≤ q.den) := by
  constructor
  · rintro ⟨hpos, hle⟩
    have hnum : 0 < q.num := Rat.num_pos.mpr hpos
    have hq : (q.num : ℚ) / (q.den : ℚ) ≤ 1 := by rwa [Rat.num_div_den]
    have hden : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
    have hleZ : q.num ≤ (q.den : ℤ) := by
      have h1 : (q.num : ℚ) ≤ (q.den : ℚ) := by rwa [div_le_one hden] at hq
      exact_mod_cast h1
    refine ⟨by omega, by omega, by omega⟩
  · rintro ⟨hnn, h1, hle⟩
    have hnum : 0 < q.num := by omega
    have hpos : 0 < q := Rat.num_pos.mp hnum
    have hden : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
    have hleQ : (q.num : ℚ) ≤ (q.den : ℚ) := by
      have hleZ : q.num ≤ (q.den : ℤ) := by omega
      exact_mod_cast hleZ
    refine ⟨hpos, ?_⟩
    rw [← Rat.num_div_den q, div_le_one hden]
    exact hleQ

theorem rat_toNat_eq_natAbs {q : ℚ} (hq : 0 < q) : q.num.toNat = q.num.natAbs := by
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  omega

theorem rat_cast_eq_natAbs_div {q : ℚ} (hq : 0 < q) :
    (q : ℝ) = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
  have hnum : 0 < q.num := Rat.num_pos.mpr hq
  rw [Rat.cast_def]
  have h1 : (q.num : ℝ) = (q.num.natAbs : ℝ) := by
    have h : q.num = (q.num.natAbs : ℤ) := by omega
    conv_lhs => rw [h]
    simp
  rw [h1]

/-! ## 2. `PairInput` and `MultiflowInput` validity, scaling, and stream lemmas -/

noncomputable def pairMaxM {n m k : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (cap : G.edgeSet → ℕ) (comm : Fin k → ℕ × ℕ × ℕ) : ℕ :=
  max (sSup (Set.range cap)) (sSup (Set.range fun i => (comm i).2.2))

noncomputable def multiMaxM {n m : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (cap : G.edgeSet → ℕ) : ℕ :=
  sSup (Set.range cap)

noncomputable def isValidPair (x : PairInput) : Bool :=
  open Classical in
  let ⟨n, _, k, G, cap, comm, eps⟩ := x
  decide (G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ ∧
    1 ≤ k ∧ 0 < eps ∧ eps ≤ 1 ∧
    (∀ e, 1 ≤ cap e) ∧
    (∀ i, 1 ≤ (comm i).2.2) ∧
    (∀ i, (comm i).1 < n ∧ (comm i).2.1 < n ∧ (comm i).1 ≠ (comm i).2.1))

noncomputable def isValidMulti (x : MultiflowInput) : Bool :=
  open Classical in
  let ⟨n, _, k, G, cap, pairs, eps⟩ := x
  decide (G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ ∧
    1 ≤ k ∧ 0 < eps ∧ eps ≤ 1 ∧
    (∀ e, 1 ≤ cap e) ∧
    (∀ i, (pairs i).1 < n ∧ (pairs i).2 < n ∧ (pairs i).1 ≠ (pairs i).2))

noncomputable def mkPairData {n m k : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (cap : G.edgeSet → ℕ) (comm : Fin k → ℕ × ℕ × ℕ) (eps : ℚ)
    (hE : G.edgeSet = Set.univ) (hsrc : ∀ i, (comm i).1 < n) (hsink : ∀ i, (comm i).2.1 < n) :
    KCommodityPairData :=
  let Meff := max 1 (pairMaxM cap comm)
  let U := Meff * eps.den
  { n := n
    m := m
    k := k
    U := U
    eps := eps.num.natAbs * Meff
    tail := fun e => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).1
    head := fun e => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).2
    cap := fun e => cap ⟨e, hE ▸ Set.mem_univ e⟩ * U
    src := fun i => ⟨(comm i).1, hsrc i⟩
    sink := fun i => ⟨(comm i).2.1, hsink i⟩
    demand := fun i => (comm i).2.2 * U }

noncomputable def mkMultiData {n m k : ℕ} {G : MultiDigraph (Fin n) (Fin m)}
    (cap : G.edgeSet → ℕ) (pairs : Fin k → ℕ × ℕ) (eps : ℚ)
    (hE : G.edgeSet = Set.univ) (hsrc : ∀ i, (pairs i).1 < n) (hsink : ∀ i, (pairs i).2 < n) :
    KMultiflowData :=
  let Meff := max 1 (multiMaxM cap)
  let U := Meff * eps.den
  { n := n
    m := m
    k := k
    U := U
    eps := eps.num.natAbs * Meff
    tail := fun e => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).1
    head := fun e => (G.endpoints ⟨e, hE ▸ Set.mem_univ e⟩).2
    cap := fun e => cap ⟨e, hE ▸ Set.mem_univ e⟩ * U
    src := fun i => ⟨(pairs i).1, hsrc i⟩
    sink := fun i => ⟨(pairs i).2, hsink i⟩ }

noncomputable def pairDataOf (x : PairInput) : KCommodityPairData :=
  open Classical in
  if h : isValidPair x = true then
    let ⟨n, _, k, G, cap, comm, eps⟩ := x
    have hall : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ ∧
        1 ≤ k ∧ 0 < eps ∧ eps ≤ 1 ∧
        (∀ e, 1 ≤ cap e) ∧ (∀ i, 1 ≤ (comm i).2.2) ∧
        (∀ i, (comm i).1 < n ∧ (comm i).2.1 < n ∧ (comm i).1 ≠ (comm i).2.1) := by
      simpa [isValidPair] using h
    mkPairData cap comm eps hall.2.1 (fun i => (hall.2.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2.2 i).2.1)
  else KCommodityPairData.emptyData

theorem pairDataOf_valid (x : PairInput) : (pairDataOf x).Valid := by
  classical
  unfold pairDataOf
  split_ifs with h
  · rcases x with ⟨n, m, k, G, cap, comm, eps⟩
    simp only [isValidPair, decide_eq_true_eq] at h
    obtain ⟨_, hE, hk, hePos, heLe, hcap, hdem, hst⟩ := h
    obtain ⟨_, he1, heDen⟩ := (rat_pos_le_one_iff eps).mp ⟨hePos, heLe⟩
    set Meff := max 1 (pairMaxM cap comm)
    set U := Meff * eps.den
    have hMeff1 : 1 ≤ Meff := le_max_left 1 _
    have hDen1 : 1 ≤ eps.den := eps.den_pos
    have hU1 : 1 ≤ U := Nat.mul_pos hMeff1 hDen1
    have hMeffU : Meff ≤ U := Nat.le_mul_of_pos_right Meff hDen1
    refine ⟨hk, Nat.mul_pos he1 hMeff1, ?_, fun e => Nat.mul_pos (hcap _) hU1, fun e => ?_,
      fun i => Nat.mul_pos (hdem i) hU1, fun i => ?_, fun i heq => (hst i).2.2 (congrArg Fin.val heq)⟩
    · dsimp only [mkPairData]
      calc eps.num.natAbs * Meff ≤ eps.den * Meff := Nat.mul_le_mul_right Meff heDen
        _ = Meff * eps.den := Nat.mul_comm _ _
    · dsimp only [mkPairData]
      have hce : cap ⟨e, hE ▸ Set.mem_univ e⟩ ≤ U :=
        ((le_sSup_range cap _).trans (le_max_left _ _)).trans ((le_max_right 1 _).trans hMeffU)
      rw [sq]; exact Nat.mul_le_mul_right U hce
    · dsimp only [mkPairData]
      have hdi : (comm i).2.2 ≤ U :=
        ((le_sSup_range (fun j => (comm j).2.2) i).trans (le_max_right _ _)).trans
          ((le_max_right 1 _).trans hMeffU)
      rw [sq]; exact Nat.mul_le_mul_right U hdi
  · exact KCommodityPairData.emptyData_valid

noncomputable def pairInputOf (x : PairInput) : KCommodityPairInput :=
  ⟨pairDataOf x, pairDataOf_valid x⟩

noncomputable def multiDataOf (x : MultiflowInput) : KMultiflowData :=
  open Classical in
  if h : isValidMulti x = true then
    let ⟨n, _, k, G, cap, pairs, eps⟩ := x
    have hall : G.vertexSet = Set.univ ∧ G.edgeSet = Set.univ ∧
        1 ≤ k ∧ 0 < eps ∧ eps ≤ 1 ∧
        (∀ e, 1 ≤ cap e) ∧
        (∀ i, (pairs i).1 < n ∧ (pairs i).2 < n ∧ (pairs i).1 ≠ (pairs i).2) := by
      simpa [isValidMulti] using h
    mkMultiData cap pairs eps hall.2.1 (fun i => (hall.2.2.2.2.2.2 i).1) (fun i => (hall.2.2.2.2.2.2 i).2.1)
  else KMultiflowData.emptyData

theorem multiDataOf_valid (x : MultiflowInput) : (multiDataOf x).Valid := by
  classical
  unfold multiDataOf
  split_ifs with h
  · rcases x with ⟨n, m, k, G, cap, pairs, eps⟩
    simp only [isValidMulti, decide_eq_true_eq] at h
    obtain ⟨_, hE, hk, hePos, heLe, hcap, hst⟩ := h
    obtain ⟨_, he1, heDen⟩ := (rat_pos_le_one_iff eps).mp ⟨hePos, heLe⟩
    set Meff := max 1 (multiMaxM cap)
    set U := Meff * eps.den
    have hMeff1 : 1 ≤ Meff := le_max_left 1 _
    have hDen1 : 1 ≤ eps.den := eps.den_pos
    have hU1 : 1 ≤ U := Nat.mul_pos hMeff1 hDen1
    have hMeffU : Meff ≤ U := Nat.le_mul_of_pos_right Meff hDen1
    refine ⟨hk, Nat.mul_pos he1 hMeff1, ?_, fun e => Nat.mul_pos (hcap _) hU1, fun e => ?_,
      fun i heq => (hst i).2.2 (congrArg Fin.val heq)⟩
    · dsimp only [mkMultiData]
      calc eps.num.natAbs * Meff ≤ eps.den * Meff := Nat.mul_le_mul_right Meff heDen
        _ = Meff * eps.den := Nat.mul_comm _ _
    · dsimp only [mkMultiData]
      have hce : cap ⟨e, hE ▸ Set.mem_univ e⟩ ≤ U :=
        (le_sSup_range cap _).trans ((le_max_right 1 _).trans hMeffU)
      rw [sq]; exact Nat.mul_le_mul_right U hce
  · exact KMultiflowData.emptyData_valid

noncomputable def multiInputOf (x : MultiflowInput) : KMultiflowInput :=
  ⟨multiDataOf x, multiDataOf_valid x⟩

noncomputable def pairMaxVal (x : PairInput) : ℕ :=
  let ⟨n, m, k, _, cap, comm, eps⟩ := x
  n + 4 * m + 3 * k + 11 + pairMaxM cap comm + eps.den

noncomputable def multiMaxVal (x : MultiflowInput) : ℕ :=
  let ⟨n, m, k, _, cap, _, eps⟩ := x
  n + 4 * m + 2 * k + 11 + multiMaxM cap + eps.den

noncomputable def pairBitsOf (bits : Budget) (x : PairInput) : ℕ :=
  if isValidPair x then bits.eval (pairInputOf x) else 0

noncomputable def pairMetaOf (x : PairInput) : List ℕ :=
  if isValidPair x then [1, x.2.2.1, x.2.1, pairMaxVal x] else [0, 0, 0, 0]

noncomputable def pairInnerInOf (x : PairInput) : List ℕ :=
  Code.encode (Value := ℕ) (pairDataOf x).sections

noncomputable def multiBitsOf (bits : Budget) (x : MultiflowInput) : ℕ :=
  if isValidMulti x then bits.eval (multiInputOf x) else 0

noncomputable def multiMetaOf (x : MultiflowInput) : List ℕ :=
  if isValidMulti x then [1, x.2.2.1, x.2.1, multiMaxVal x] else [0, 0, 0, 0]

noncomputable def multiInnerInOf (x : MultiflowInput) : List ℕ :=
  Code.encode (Value := ℕ) (multiDataOf x).sections

private theorem flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem code_pairInput (x : PairInput) :
    let ⟨n, m, k, G, cap, comm, eps⟩ := x
    let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
    let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
    let eCard := G.edgeSet.toFinite.toFinset.card
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
    let commFlat := (List.ofFn fun i : Fin k => [(comm i).1, (comm i).2.1, (comm i).2.2]).flatten
    Code.encode (Value := ℕ) x =
      [n, m, k] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
      (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: commFlat) ++
      [if eps.num < 0 then 1 else 0, eps.num.natAbs, eps.den] := by
  rcases x with ⟨n, m, k, G, cap, comm, eps⟩
  dsimp only
  change [n] ++ ([m] ++ ([k] ++ (Code.encode (Value := ℕ) G ++
    (Code.encode (Value := ℕ) cap ++ (Code.encode (Value := ℕ) comm ++ Code.encode (Value := ℕ) eps))))) = _
  rw [code_multiDigraph_eq, code_set_fin, code_set_fin, code_rat]
  have hcardV : G.vertexSet.toFinite.toFinset.card =
      (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length := by simp [Finset.length_sort]
  have hcardE : G.edgeSet.toFinite.toFinset.card =
      (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length := by simp [Finset.length_sort]
  have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length =
      G.edgeSet.toFinite.toFinset.card := by
    letI : Fintype G.edgeSet := Set.Finite.fintype (Set.toFinite _)
    rw [Finset.length_sort]
    have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
    rw [h1, Finset.card_univ]
    have h2 := Fintype.card_coe (G.edgeSet.toFinite.toFinset)
    have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset := by
      apply Fintype.card_congr; exact Equiv.subtypeEquivRight fun e => by simp
    omega
  have hep : Code.encode (Value := ℕ)
      (fun e : G.edgeSet => Prod.map Code.position Code.position (G.endpoints e)) =
      G.edgeSet.toFinite.toFinset.card ::
        ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
          let p := G.endpoints e; [p.1.val, p.2.val]).flatten := by
    change [((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map _).length] ++
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map _).flatMap _ = _
    rw [List.length_map, hcardSub, List.singleton_append]; congr 1
    rw [List.flatMap_map, flatMap_eq_flatten_map]; congr 1
    apply List.map_congr_left; intro e _; simp [Code.encode, code_position_fin]
  have hcap : Code.encode (Value := ℕ) cap =
      G.edgeSet.toFinite.toFinset.card :: (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap := by
    change [((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap).length] ++
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap).flatMap (fun w => [w]) = _
    rw [List.length_map, hcardSub]; simp
  have hcomm : Code.encode (Value := ℕ) comm =
      k :: (List.ofFn fun i : Fin k => [(comm i).1, (comm i).2.1, (comm i).2.2]).flatten := by
    rw [code_fun_fin]; congr 1; rw [flatMap_eq_flatten_map, List.map_ofFn]; rfl
  rw [hcardV, hcardE, hep, hcap, hcomm]; simp [List.append_assoc]

theorem code_multiInput (x : MultiflowInput) :
    let ⟨n, m, k, G, cap, pairs, eps⟩ := x
    let vList := G.vertexSet.toFinite.toFinset.sort.map Fin.val
    let eList := G.edgeSet.toFinite.toFinset.sort.map Fin.val
    let eCard := G.edgeSet.toFinite.toFinset.card
    let epFlat := ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
      let p := G.endpoints e; [p.1.val, p.2.val]).flatten
    let capList := (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap
    let pairFlat := (List.ofFn fun i : Fin k => [(pairs i).1, (pairs i).2]).flatten
    Code.encode (Value := ℕ) x =
      [n, m, k] ++ (vList.length :: vList) ++ (eList.length :: eList) ++
      (eCard :: epFlat) ++ (eCard :: capList) ++ (k :: pairFlat) ++
      [if eps.num < 0 then 1 else 0, eps.num.natAbs, eps.den] := by
  rcases x with ⟨n, m, k, G, cap, pairs, eps⟩
  dsimp only
  change [n] ++ ([m] ++ ([k] ++ (Code.encode (Value := ℕ) G ++
    (Code.encode (Value := ℕ) cap ++ (Code.encode (Value := ℕ) pairs ++ Code.encode (Value := ℕ) eps))))) = _
  rw [code_multiDigraph_eq, code_set_fin, code_set_fin, code_rat]
  have hcardV : G.vertexSet.toFinite.toFinset.card =
      (G.vertexSet.toFinite.toFinset.sort.map Fin.val).length := by simp [Finset.length_sort]
  have hcardE : G.edgeSet.toFinite.toFinset.card =
      (G.edgeSet.toFinite.toFinset.sort.map Fin.val).length := by simp [Finset.length_sort]
  have hcardSub : (Set.finite_univ.toFinset : Finset G.edgeSet).sort.length =
      G.edgeSet.toFinite.toFinset.card := by
    letI : Fintype G.edgeSet := Set.Finite.fintype (Set.toFinite _)
    rw [Finset.length_sort]
    have h1 : (Set.finite_univ.toFinset : Finset G.edgeSet) = Finset.univ := by ext; simp
    rw [h1, Finset.card_univ]
    have h2 := Fintype.card_coe (G.edgeSet.toFinite.toFinset)
    have h3 : Fintype.card G.edgeSet = Fintype.card G.edgeSet.toFinite.toFinset := by
      apply Fintype.card_congr; exact Equiv.subtypeEquivRight fun e => by simp
    omega
  have hep : Code.encode (Value := ℕ)
      (fun e : G.edgeSet => Prod.map Code.position Code.position (G.endpoints e)) =
      G.edgeSet.toFinite.toFinset.card ::
        ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map fun e =>
          let p := G.endpoints e; [p.1.val, p.2.val]).flatten := by
    change [((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map _).length] ++
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map _).flatMap _ = _
    rw [List.length_map, hcardSub, List.singleton_append]; congr 1
    rw [List.flatMap_map, flatMap_eq_flatten_map]; congr 1
    apply List.map_congr_left; intro e _; simp [Code.encode, code_position_fin]
  have hcap : Code.encode (Value := ℕ) cap =
      G.edgeSet.toFinite.toFinset.card :: (Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap := by
    change [((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap).length] ++
      ((Set.finite_univ.toFinset : Finset G.edgeSet).sort.map cap).flatMap (fun w => [w]) = _
    rw [List.length_map, hcardSub]; simp
  have hp : Code.encode (Value := ℕ) pairs =
      k :: (List.ofFn fun i : Fin k => [(pairs i).1, (pairs i).2]).flatten := by
    rw [code_fun_fin]; congr 1; rw [flatMap_eq_flatten_map, List.map_ofFn]; rfl
  rw [hcardV, hcardE, hep, hcap, hp]; simp [List.append_assoc]

/-! ## 3. Shared variable layout & IR helpers for `prePairProg` and `preMultiProg` -/

private abbrev vN : Var := 0
private abbrev vM : Var := 1
private abbrev vK : Var := 2
private abbrev vVCnt : Var := 3
private abbrev vECnt : Var := 4
private abbrev vLen : Var := 5
private abbrev vLen2 : Var := 6
private abbrev vEpA : Var := 7
private abbrev vCapA : Var := 8
private abbrev vComA : Var := 9
private abbrev vU : Var := 10
private abbrev vEps : Var := 11
private abbrev vEpsSgn : Var := 12
private abbrev vValid : Var := 13
private abbrev vIdx : Var := 14
private abbrev vPos : Var := 15
private abbrev vTmp : Var := 16
private abbrev vA : Var := 17
private abbrev vB : Var := 18
private abbrev vC : Var := 19
private abbrev vArg : Var := 20
private abbrev vClM : Var := 21
private abbrev vPExp : Var := 22
private abbrev vClP : Var := 23
private abbrev vNval : Var := 24
private abbrev vRval : Var := 25
private abbrev vClR : Var := 26
private abbrev vPowR : Var := 27
private abbrev vSize : Var := 28
private abbrev vBits : Var := 29
private abbrev vEpsNum : Var := 30
private abbrev vEpsDen : Var := 31
private abbrev vMval : Var := 32
private abbrev vMeff : Var := 33
private abbrev vMaxV : Var := 34

/-- Check `1 ≤ cap[i]` for all `0 ≤ i < m` while accumulating `vMval = max vMval (max_i cap[i])`. -/
def checkCapsStmt : Stmt :=
  .seq (.setVar vMval (.lit 0))
    (.seq (.setVar vIdx (.lit 0))
      (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vM)))
        (.seq (.load vA (.var vCapA) (.var vIdx))
          (.seq (.ifThenElse (.bin .le (.lit 1) (.var vA))
              (.ifThenElse (.bin .less (.var vMval) (.var vA)) (.setVar vMval (.var vA)) .skip)
              (.setVar vValid (.lit 0)))
            (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))

/-- Emit edge section with scaled capacities `cap[i] * vU`. -/
def emitEdgeSectionStmt : Stmt :=
  .seq (.writeOut (.var vM))
    (.seq (.setVar vIdx (.lit 0))
      (.whileLoop (.bin .less (.var vIdx) (.var vM))
        (.seq (.setVar vPos (.bin .add (.var vIdx) (.var vIdx)))
          (.seq (.load vA (.var vEpA) (.var vPos))
            (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
              (.seq (.load vB (.var vEpA) (.var vPos))
                (.seq (.load vC (.var vCapA) (.var vIdx))
                  (.seq (.writeOut (.lit 3))
                    (.seq (.writeOut (.var vA))
                      (.seq (.writeOut (.var vB))
                        (.seq (.writeOut (.bin .mul (.var vC) (.var vU)))
                          (.setVar vIdx (.bin .add (.var vIdx) (.lit 1))))))))))))))

/-- Compute `vMeff = max 1 vMval`, `vU = vMeff * vEpsDen`, `vEps = vEpsNum * vMeff`. -/
def computeScaleStmt : Stmt :=
  .seq (.ifThenElse (.bin .less (.lit 0) (.var vMval))
      (.setVar vMeff (.var vMval)) (.setVar vMeff (.lit 1)))
    (.seq (.setVar vU (.bin .mul (.var vMeff) (.var vEpsDen)))
      (.setVar vEps (.bin .mul (.var vEpsNum) (.var vMeff))))

/-- Compute `vBits = bits.eval` for either `KCommodityPairInput` (`isMulti = false`) or
`KMultiflowInput` (`isMulti = true`), with static fast-path when `bits.factor = 0`. -/
def computeBitsStmt (bits : Budget) (isMulti : Bool) : Stmt :=
  if bits.factor = 0 then .setVar vBits (.lit 0) else
  let pMult : ℕ := if isMulti then 8 else 4
  let sizeExpr : Expr :=
    if isMulti then
      .bin .mul
        (.bin .mul
          (.bin .add
            (.bin .add
              (.bin .add (.bin .mul (.var vK) (.var vN)) (.lit 2))
              (.bin .mul
                (.bin .add (.bin .mul (.var vK) (.var vM)) (.bin .mul (.lit 2) (.var vK)))
                (.bin .add (.var vClP) (.lit 5))))
            (.bin .add (.bin .mul (.var vM) (.bin .add (.var vClP) (.lit 5))) (.lit 1)))
          (.var vPExp))
        (.lit 2)
    else
      .bin .mul
        (.bin .mul
          (.bin .add
            (.bin .add (.bin .mul (.var vK) (.var vN))
              (.bin .mul (.bin .mul (.var vK) (.var vM)) (.bin .add (.var vClP) (.lit 5))))
            (.bin .add (.bin .mul (.var vM) (.bin .add (.var vClP) (.lit 5))) (.lit 1)))
          (.var vPExp))
        (.lit 2)
  .seq (.setVar vArg (.bin .add (.var vM) (.lit 2)))
    (.seq (computeClog2' vArg vClM vIdx vTmp)
      (.seq (.setVar vPExp (.bin .mul (.lit pMult)
          (.bin .mul (.bin .add (.bin .div (.var vU) (.var vEps)) (.lit 1))
            (.bin .add (.var vClM) (.lit 1)))))
        (.seq (computeClog2' vPExp vClP vIdx vTmp)
          (.seq (.setVar vNval (.bin .add (.bin .add (.lit 2) (.bin .mul (.var vK) (.var vN)))
              (.bin .add (.bin .mul (.var vK) (.var vM)) (.var vU))))
            (.seq (.ifThenElse (.bin .less (.var vNval) (.var vPExp))
                (.setVar vRval (.bin .mul (.lit 2) (.var vPExp)))
                (.setVar vRval (.bin .mul (.lit 2) (.var vNval))))
              (.seq (computeClog2' vRval vClR vIdx vTmp)
                (.seq (.setVar vArg (.bin .add (.var vClR) (.lit 1)))
                  (.seq (computePowConst vArg vPowR bits.degree)
                    (.seq (.setVar vSize sizeExpr)
                      (.setVar vBits (.bin .mul (.bin .mul (.lit bits.factor) (.var vSize)) (.var vPowR))))))))))))

/-! ## 4. `prePairProg` -/

def parsePairStmt : Stmt :=
  .seq (.readIn vN)
    (.seq (.readIn vM)
      (.seq (.readIn vK)
        (.seq (.readIn vVCnt)
          (.seq (skipN vVCnt vIdx vTmp)
            (.seq (.readIn vECnt)
              (.seq (skipN vECnt vIdx vTmp)
                (.seq (.readIn vLen)
                  (.seq (.setVar vLen2 (.bin .add (.var vLen) (.var vLen)))
                    (.seq (readArray vEpA vLen2 vIdx vTmp)
                      (.seq (.readIn vLen)
                        (.seq (readArray vCapA vLen vIdx vTmp)
                          (.seq (.readIn vLen)
                            (.seq (.setVar vLen2 (.bin .mul (.lit 3) (.var vLen)))
                              (.seq (readArray vComA vLen2 vIdx vTmp)
                                (.seq (.readIn vEpsSgn)
                                  (.seq (.readIn vEpsNum) (.readIn vEpsDen)))))))))))))))))

def checkPairCommsStmt : Stmt :=
  .seq (.setVar vIdx (.lit 0))
    (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vK)))
      (.seq (.setVar vPos (.bin .mul (.lit 3) (.var vIdx)))
        (.seq (.load vA (.var vComA) (.var vPos))
          (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
            (.seq (.load vB (.var vComA) (.var vPos))
              (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                (.seq (.load vC (.var vComA) (.var vPos))
                  (.seq (.ifThenElse
                      (.bin .and (.bin .le (.lit 1) (.var vC))
                        (.bin .and (.bin .less (.var vA) (.var vN))
                          (.bin .and (.bin .less (.var vB) (.var vN))
                            (.bin .ne (.var vA) (.var vB)))))
                      (.ifThenElse (.bin .less (.var vMval) (.var vC)) (.setVar vMval (.var vC)) .skip)
                      (.setVar vValid (.lit 0)))
                    (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))))

def emitPairValidStmt (bits : Budget) : Stmt :=
  .seq computeScaleStmt
    (.seq (.setVar vMaxV (.bin .add
        (.bin .add (.bin .add (.bin .add (.var vN) (.bin .mul (.lit 4) (.var vM)))
          (.bin .mul (.lit 3) (.var vK))) (.lit 11))
        (.bin .add (.var vMval) (.var vEpsDen))))
      (.seq (computeBitsStmt bits false)
        (.seq (.writeOut (.var vBits))
          (.seq (.writeOut (.lit 4))
            (.seq (.writeOut (.lit 1))
              (.seq (.writeOut (.var vK))
                (.seq (.writeOut (.var vM))
                  (.seq (.writeOut (.var vMaxV))
                    (.seq (.writeOut (.bin .add (.bin .add (.lit 11) (.bin .mul (.lit 4) (.var vM)))
                        (.bin .mul (.lit 5) (.var vK))))
                      (.seq (.writeOut (.lit 4))
                        (.seq (.writeOut (.lit 1))
                          (.seq (.writeOut (.lit 5))
                            (.seq (.writeOut (.var vN))
                              (.seq (.writeOut (.var vM))
                                (.seq (.writeOut (.var vK))
                                  (.seq (.writeOut (.var vU))
                                    (.seq (.writeOut (.var vEps))
                                      (.seq emitEdgeSectionStmt
                                        (.seq (.writeOut (.var vK))
                                          (.seq (.setVar vIdx (.lit 0))
                                            (.seq (.whileLoop (.bin .less (.var vIdx) (.var vK))
                                              (.seq (.setVar vPos (.bin .mul (.lit 3) (.var vIdx)))
                                                (.seq (.load vA (.var vComA) (.var vPos))
                                                  (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                                                    (.seq (.load vB (.var vComA) (.var vPos))
                                                      (.seq (.writeOut (.lit 2))
                                                        (.seq (.writeOut (.var vA))
                                                          (.seq (.writeOut (.var vB))
                                                            (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))))
                                              (.seq (.writeOut (.var vK))
                                                (.seq (.setVar vIdx (.lit 0))
                                                  (.whileLoop (.bin .less (.var vIdx) (.var vK))
                                                    (.seq (.setVar vPos (.bin .add (.bin .mul (.lit 3) (.var vIdx)) (.lit 2)))
                                                      (.seq (.load vC (.var vComA) (.var vPos))
                                                        (.seq (.writeOut (.lit 1))
                                                          (.seq (.writeOut (.bin .mul (.var vC) (.var vU)))
                                                            (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))))))))))))))))))))))))

def emitPairInvalidStmt : Stmt :=
  .seq (.writeOut (.lit 0))
    (.seq (.writeOut (.lit 4))
      (.seq (.writeOut (.lit 0))
        (.seq (.writeOut (.lit 0))
          (.seq (.writeOut (.lit 0))
            (.seq (.writeOut (.lit 0))
              (.seq (.writeOut (.lit 16))
                (.seq (.writeOut (.lit 4))
                  (.seq (.writeOut (.lit 1))
                    (.seq (.writeOut (.lit 5))
                      (.seq (.writeOut (.lit 2))
                        (.seq (.writeOut (.lit 0))
                          (.seq (.writeOut (.lit 1))
                            (.seq (.writeOut (.lit 1))
                              (.seq (.writeOut (.lit 1))
                                (.seq (.writeOut (.lit 0))
                                  (.seq (.writeOut (.lit 1))
                                    (.seq (.writeOut (.lit 2))
                                      (.seq (.writeOut (.lit 0))
                                        (.seq (.writeOut (.lit 1))
                                          (.seq (.writeOut (.lit 1))
                                            (.seq (.writeOut (.lit 1))
                                              (.writeOut (.lit 1)))))))))))))))))))))))

def prePairProg (bits : Budget) : Prog where
  procs := []
  mainLocals := 35
  main :=
    .seq parsePairStmt
      (.seq (.setVar vValid
          (.bin .and (.bin .eq (.var vVCnt) (.var vN))
            (.bin .and (.bin .eq (.var vECnt) (.var vM))
              (.bin .and (.bin .le (.lit 1) (.var vK))
                (.bin .and (.bin .eq (.var vEpsSgn) (.lit 0))
                  (.bin .and (.bin .le (.lit 1) (.var vEpsNum))
                    (.bin .le (.var vEpsNum) (.var vEpsDen))))))))
        (.seq (.ifThenElse (.var vValid) (.seq checkCapsStmt checkPairCommsStmt) .skip)
          (.ifThenElse (.var vValid) (emitPairValidStmt bits) emitPairInvalidStmt)))

theorem prePairProg_wf (bits : Budget) : (prePairProg bits).wf := by
  refine ⟨?_, ?_, by simp [prePairProg]⟩
  · have hpow : (computePowConst vArg vPowR bits.degree).maxVar ≤ 35 := by
      induction bits.degree with
      | zero => decide
      | succ e ih =>
        change max (computePowConst vArg vPowR e).maxVar (max (vPowR + 1) (max (vPowR + 1) (vArg + 1))) ≤ 35
        exact max_le ih (by decide)
    simp only [prePairProg, parsePairStmt, checkCapsStmt, checkPairCommsStmt, emitPairValidStmt,
      emitPairInvalidStmt, emitEdgeSectionStmt, computeScaleStmt, computeBitsStmt, skipN, readArray,
      computeClog2', Stmt.maxVar, Expr.maxVar, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> repeat (first | apply max_le | exact hpow | simp only [Expr.maxVar] | decide)
  · unfold prePairProg emitPairValidStmt computeBitsStmt
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs
    · simp [parsePairStmt, checkCapsStmt, checkPairCommsStmt, emitPairInvalidStmt,
        emitEdgeSectionStmt, computeScaleStmt, skipN_wf, readArray_wf, Stmt.wfCalls]
    · simp [parsePairStmt, checkCapsStmt, checkPairCommsStmt, emitPairInvalidStmt,
        emitEdgeSectionStmt, computeScaleStmt, skipN_wf, readArray_wf, computeClog2'_wf,
        computePowConst_wf, Stmt.wfCalls]

/-! ## 5. `preMultiProg` -/

def parseMultiStmt : Stmt :=
  .seq (.readIn vN)
    (.seq (.readIn vM)
      (.seq (.readIn vK)
        (.seq (.readIn vVCnt)
          (.seq (skipN vVCnt vIdx vTmp)
            (.seq (.readIn vECnt)
              (.seq (skipN vECnt vIdx vTmp)
                (.seq (.readIn vLen)
                  (.seq (.setVar vLen2 (.bin .add (.var vLen) (.var vLen)))
                    (.seq (readArray vEpA vLen2 vIdx vTmp)
                      (.seq (.readIn vLen)
                        (.seq (readArray vCapA vLen vIdx vTmp)
                          (.seq (.readIn vLen)
                            (.seq (.setVar vLen2 (.bin .add (.var vLen) (.var vLen)))
                              (.seq (readArray vComA vLen2 vIdx vTmp)
                                (.seq (.readIn vEpsSgn)
                                  (.seq (.readIn vEpsNum) (.readIn vEpsDen)))))))))))))))))

def checkMultiPairsStmt : Stmt :=
  .seq (.setVar vIdx (.lit 0))
    (.whileLoop (.bin .and (.var vValid) (.bin .less (.var vIdx) (.var vK)))
      (.seq (.setVar vPos (.bin .add (.var vIdx) (.var vIdx)))
        (.seq (.load vA (.var vComA) (.var vPos))
          (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
            (.seq (.load vB (.var vComA) (.var vPos))
              (.seq (.ifThenElse
                  (.bin .and (.bin .less (.var vA) (.var vN))
                    (.bin .and (.bin .less (.var vB) (.var vN))
                      (.bin .ne (.var vA) (.var vB))))
                  .skip (.setVar vValid (.lit 0)))
                (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))

def emitMultiValidStmt (bits : Budget) : Stmt :=
  .seq computeScaleStmt
    (.seq (.setVar vMaxV (.bin .add
        (.bin .add (.bin .add (.bin .add (.var vN) (.bin .mul (.lit 4) (.var vM)))
          (.bin .mul (.lit 2) (.var vK))) (.lit 11))
        (.bin .add (.var vMval) (.var vEpsDen))))
      (.seq (computeBitsStmt bits true)
        (.seq (.writeOut (.var vBits))
          (.seq (.writeOut (.lit 4))
            (.seq (.writeOut (.lit 1))
              (.seq (.writeOut (.var vK))
                (.seq (.writeOut (.var vM))
                  (.seq (.writeOut (.var vMaxV))
                    (.seq (.writeOut (.bin .add (.bin .add (.lit 10) (.bin .mul (.lit 4) (.var vM)))
                        (.bin .mul (.lit 3) (.var vK))))
                      (.seq (.writeOut (.lit 3))
                        (.seq (.writeOut (.lit 1))
                          (.seq (.writeOut (.lit 5))
                            (.seq (.writeOut (.var vN))
                              (.seq (.writeOut (.var vM))
                                (.seq (.writeOut (.var vK))
                                  (.seq (.writeOut (.var vU))
                                    (.seq (.writeOut (.var vEps))
                                      (.seq emitEdgeSectionStmt
                                        (.seq (.writeOut (.var vK))
                                          (.seq (.setVar vIdx (.lit 0))
                                            (.whileLoop (.bin .less (.var vIdx) (.var vK))
                                              (.seq (.setVar vPos (.bin .add (.var vIdx) (.var vIdx)))
                                                (.seq (.load vA (.var vComA) (.var vPos))
                                                  (.seq (.setVar vPos (.bin .add (.var vPos) (.lit 1)))
                                                    (.seq (.load vB (.var vComA) (.var vPos))
                                                      (.seq (.writeOut (.lit 2))
                                                        (.seq (.writeOut (.var vA))
                                                          (.seq (.writeOut (.var vB))
                                                            (.setVar vIdx (.bin .add (.var vIdx) (.lit 1)))))))))))))))))))))))))))))))

def emitMultiInvalidStmt : Stmt :=
  .seq (.writeOut (.lit 0))
    (.seq (.writeOut (.lit 4))
      (.seq (.writeOut (.lit 0))
        (.seq (.writeOut (.lit 0))
          (.seq (.writeOut (.lit 0))
            (.seq (.writeOut (.lit 0))
              (.seq (.writeOut (.lit 13))
                (.seq (.writeOut (.lit 3))
                  (.seq (.writeOut (.lit 1))
                    (.seq (.writeOut (.lit 5))
                      (.seq (.writeOut (.lit 2))
                        (.seq (.writeOut (.lit 0))
                          (.seq (.writeOut (.lit 1))
                            (.seq (.writeOut (.lit 1))
                              (.seq (.writeOut (.lit 1))
                                (.seq (.writeOut (.lit 0))
                                  (.seq (.writeOut (.lit 1))
                                    (.seq (.writeOut (.lit 2))
                                      (.seq (.writeOut (.lit 0))
                                        (.writeOut (.lit 1))))))))))))))))))))

def preMultiProg (bits : Budget) : Prog where
  procs := []
  mainLocals := 35
  main :=
    .seq parseMultiStmt
      (.seq (.setVar vValid
          (.bin .and (.bin .eq (.var vVCnt) (.var vN))
            (.bin .and (.bin .eq (.var vECnt) (.var vM))
              (.bin .and (.bin .le (.lit 1) (.var vK))
                (.bin .and (.bin .eq (.var vEpsSgn) (.lit 0))
                  (.bin .and (.bin .le (.lit 1) (.var vEpsNum))
                    (.bin .le (.var vEpsNum) (.var vEpsDen))))))))
        (.seq (.ifThenElse (.var vValid) (.seq checkCapsStmt checkMultiPairsStmt) .skip)
          (.ifThenElse (.var vValid) (emitMultiValidStmt bits) emitMultiInvalidStmt)))

theorem preMultiProg_wf (bits : Budget) : (preMultiProg bits).wf := by
  refine ⟨?_, ?_, by simp [preMultiProg]⟩
  · have hpow : (computePowConst vArg vPowR bits.degree).maxVar ≤ 35 := by
      induction bits.degree with
      | zero => decide
      | succ e ih =>
        change max (computePowConst vArg vPowR e).maxVar (max (vPowR + 1) (max (vPowR + 1) (vArg + 1))) ≤ 35
        exact max_le ih (by decide)
    simp only [preMultiProg, parseMultiStmt, checkCapsStmt, checkMultiPairsStmt, emitMultiValidStmt,
      emitMultiInvalidStmt, emitEdgeSectionStmt, computeScaleStmt, computeBitsStmt, skipN, readArray,
      computeClog2', Stmt.maxVar, Expr.maxVar, ↓reduceIte]
    split_ifs <;> repeat (first | apply max_le | exact hpow | simp only [Expr.maxVar] | decide)
  · unfold preMultiProg emitMultiValidStmt computeBitsStmt
    simp only [↓reduceIte]
    split_ifs
    · simp [parseMultiStmt, checkCapsStmt, checkMultiPairsStmt, emitMultiInvalidStmt,
        emitEdgeSectionStmt, computeScaleStmt, skipN_wf, readArray_wf, Stmt.wfCalls]
    · simp [parseMultiStmt, checkCapsStmt, checkMultiPairsStmt, emitMultiInvalidStmt,
        emitEdgeSectionStmt, computeScaleStmt, skipN_wf, readArray_wf, computeClog2'_wf,
        computePowConst_wf, Stmt.wfCalls]

end Formalgo.Algorithms.Flow.LLMUnchecked.Multicommodity.PrePairMulti
