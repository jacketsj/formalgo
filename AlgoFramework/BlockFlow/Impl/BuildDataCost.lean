import BlockFlow.Impl.BuildData
import Lean

open Lean Elab Command

/-!
# Cost of `buildDataM` (task L3c)

Frozen (manager-written).
-/

namespace BlockFlow.Impl

open Engine BlockFlow.Spec

/-- Expose the private helper declarations of `BuildData` under public aliases so that the
cost proof can refer to them.  Each alias is definitionally the original constant. -/
private def l3cPrivPrefix : String :=
  "_private.BlockFlow.Impl.BuildData.0.BlockFlow.Impl."

run_cmd do
  let env ← getEnv
  let pref := l3cPrivPrefix
  let mut count := 0
  for (n, ci) in env.constants.toList do
    let s := n.toString
    if s.startsWith pref then
      let last := (s.drop pref.length).toString
      if last.startsWith "l3a_" && !last.contains '.' then
        let aliasName :=
          Name.str (Name.str (Name.str Name.anonymous "BlockFlow") "Impl") last
        if env.find? aliasName |>.isNone then
          match ci with
          | .thmInfo t =>
            liftCoreM <| addDecl (Declaration.thmDecl
              { name := aliasName, levelParams := ci.levelParams, type := ci.type,
                value := t.value })
          | .defnInfo d =>
            liftCoreM <| addDecl (Declaration.defnDecl
              { name := aliasName, levelParams := ci.levelParams, type := ci.type,
                value := d.value, hints := d.hints, safety := d.safety })
          | _ => pure ()
          count := count + 1
  IO.println s!"exposed {count} helper aliases"

/-! ### Generic column-size bounds -/

private lemma l3c_ensures_bind_any {Q : Type} {R : Q → Type} {A B : Type}
    {p : Method R A} {f : A → Method R B} {P : B → Prop}
    (h : ∀ a, (f a).Ensures P) : (p >>= f).Ensures P :=
  (Method.ensures_bind p f P).mpr (Method.any_reply p _ h)

private lemma l3c_flowLoadEntry_colSize {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (zero four : V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (e : Fin m) :
    (l3a_flowLoadEntry x zero four rows cols e).Ensures
      (fun out => l3a_colSize out.2 = l3a_colSize cols + 1) := by
  unfold l3a_flowLoadEntry
  dsimp only
  apply l3c_ensures_bind_any; intro a
  apply l3c_ensures_bind_any; intro b
  apply l3c_ensures_bind_any; intro c
  apply l3c_ensures_bind_any; intro d
  apply l3c_ensures_bind_any; intro e'
  simp only [Method.ensures_pure]
  exact l3a_colSize_update cols (l3a_pLoad (x.group e)) (l3a_bFlow e, e')

private lemma l3c_flowLoadLoop_colSize {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (zero four : V) :
    ∀ (es : List (Fin m))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × V)),
      (l3a_flowLoadLoop x zero four es rows cols).Ensures
        (fun out => l3a_colSize out.2 = l3a_colSize cols + es.length) := by
  intro es
  induction es with
  | nil =>
      intro rows cols
      unfold l3a_flowLoadLoop
      simp
  | cons e es ih =>
      intro rows cols
      unfold l3a_flowLoadLoop
      simp only [Method.ensures_bind]
      refine (l3c_flowLoadEntry_colSize x zero four rows cols e).weaken ?_
      intro rc hrc
      refine (ih rc.1 rc.2).weaken ?_
      intro out hout
      rw [hout, hrc]
      simp only [List.length_cons]
      omega

private lemma l3c_loadEntry_colSize {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (four quarter : V) (resLoad : Fin J → V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (gc : Fin (L + J) → V) (j : Fin J) :
    (l3a_loadEntry x four quarter resLoad rows cols gc j).Ensures
      (fun out => l3a_colSize out.2.1 = l3a_colSize cols + 1) := by
  unfold l3a_loadEntry
  dsimp only
  apply l3c_ensures_bind_any; intro a
  apply l3c_ensures_bind_any; intro b
  apply l3c_ensures_bind_any; intro c
  apply l3c_ensures_bind_any; intro d
  simp only [Method.ensures_pure]
  exact l3a_colSize_update cols (l3a_pLoad j) (l3a_bLoad (x.blockOf j), a)

private lemma l3c_loadLoop_colSize {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (four quarter : V) (resLoad : Fin J → V) :
    ∀ (js : List (Fin J))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
      (gc : Fin (L + J) → V),
      (l3a_loadLoop x four quarter resLoad js rows cols gc).Ensures
        (fun out => l3a_colSize out.2.1 = l3a_colSize cols + js.length) := by
  intro js
  induction js with
  | nil =>
      intro rows cols gc
      unfold l3a_loadLoop
      simp
  | cons j js ih =>
      intro rows cols gc
      unfold l3a_loadLoop
      simp only [Method.ensures_bind]
      refine (l3c_loadEntry_colSize x four quarter resLoad rows cols gc j).weaken ?_
      intro rc hrc
      refine (ih rc.1 rc.2.1 rc.2.2).weaken ?_
      intro out hout
      rw [hout, hrc]
      simp only [List.length_cons]
      omega

private lemma l3c_cutScan2_colSize {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (k : Fin L) (W negW : V) :
    ∀ (us : List (Fin (n + m)))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × V)),
      (l3a_cutScan2 x k W negW rows cols us).Ensures
        (fun out => l3a_colSize out.2 ≤
          l3a_colSize cols + 2 * (us.map (fun u => (vinc x u).length)).sum) := by
  intro us
  induction us with
  | nil =>
      intro rows cols
      unfold l3a_cutScan2
      simp
  | cons u us ih =>
      intro rows cols
      unfold l3a_cutScan2
      cases h : finSumFinEquiv.symm u with
      | inl v =>
          have hu : u = l3a_origIdx (m := m) v := by
            have h2 := congrArg finSumFinEquiv h
            simp only [Equiv.apply_symm_apply] at h2
            rw [h2]
            rfl
          simp only [Method.ensures_bind]
          refine (l3a_cutIncPass2_colSize x k W negW v (x.inc v) rows cols).weaken ?_
          intro rc hrc
          refine (ih rc.1 rc.2).weaken ?_
          intro out hout
          simp only [List.map_cons, List.sum_cons, hu, l3a_vinc_orig]
          omega
      | inr e =>
          have hu : u = l3a_midIdx (n := n) e := by
            have h2 := congrArg finSumFinEquiv h
            simp only [Equiv.apply_symm_apply] at h2
            rw [h2]
            rfl
          simp only [Method.ensures_bind]
          set b1 : Bool := !decide (l3a_origIdx (x.tail e) ∈ x.cuts k)
          set b2 : Bool := !decide (l3a_origIdx (x.head e) ∈ x.cuts k)
          have hcond1 : ∀ (rc1 : (Fin (m + (m + J)) → List (Fin (L + J) × V × V)) ×
              (Fin (L + J) → List (Fin (m + (m + K)) × V))),
              l3a_colSize rc1.2 ≤ l3a_colSize cols + 1 →
              (l3a_cond b2 (l3a_crossSlackUpdate x k W rc1.1 rc1.2 e) rc1).Ensures
                (fun rc2 => l3a_colSize rc2.2 ≤ l3a_colSize cols + 2) := by
            intro rc1 h1
            refine l3a_cond_ensures b2 _ _ _ ?_ ?_
            · omega
            · refine (l3a_crossSlackUpdate_colSize x k W rc1.1 rc1.2 e).weaken ?_
              intro out hout
              rw [hout]; omega
          have hcond2 : ∀ (rc2 : (Fin (m + (m + J)) → List (Fin (L + J) × V × V)) ×
              (Fin (L + J) → List (Fin (m + (m + K)) × V))),
              l3a_colSize rc2.2 ≤ l3a_colSize cols + 2 →
              (l3a_cutScan2 x k W negW rc2.1 rc2.2 us).Ensures
                (fun out => l3a_colSize out.2 ≤
                  l3a_colSize cols + 2 * ((u :: us).map (fun u => (vinc x u).length)).sum) := by
            intro rc2 h2
            refine (ih rc2.1 rc2.2).weaken ?_
            intro out hout
            simp only [List.map_cons, List.sum_cons, hu, l3a_vinc_mid]
            simp only [List.length_cons, List.length_nil]
            omega
          refine l3a_cond_ensures b1
            (l3a_crossFlowUpdate x k W rows cols e) (rows, cols) _ ?_ ?_
          · have h0 : l3a_colSize (rows, cols).2 ≤ l3a_colSize cols + 1 := by
              dsimp only; omega
            refine (hcond1 (rows, cols) h0).weaken ?_
            intro rc2 h2
            exact hcond2 rc2 h2
          · refine (l3a_crossFlowUpdate_colSize x k W rows cols e).weaken ?_
            intro rc1 h1
            refine (hcond1 rc1 (le_of_eq h1)).weaken ?_
            intro rc2 h2
            exact hcond2 rc2 h2

private lemma l3c_processCut_colSize {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (resBal : Fin n → V) (resCap : Fin m → V)
    (k : Fin L) (zero : V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V)) :
    (l3a_processCut x resBal resCap k zero rows cols).Ensures
      (fun out => l3a_colSize out.2.2 ≤ l3a_colSize cols +
        2 * ((x.cuts k).map (fun u => (vinc x u).length)).sum) := by
  unfold l3a_processCut
  dsimp only
  apply l3c_ensures_bind_any; intro p1
  apply l3c_ensures_bind_any; intro g
  apply l3c_ensures_bind_any; intro negW
  simp only [Method.ensures_bind, Method.ensures_pure]
  refine l3a_cond_ensures (!(x.cuts k).isEmpty)
    (l3a_cutScan2 x k p1.1 negW rows cols (x.cuts k)) (rows, cols) _ ?_ ?_
  · exact Nat.le_add_right _ _
  · refine (l3c_cutScan2_colSize x k p1.1 negW (x.cuts k) rows cols).weaken ?_
    intro out hout
    exact hout

private lemma l3c_cutLoop_colSize {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (resBal : Fin n → V) (resCap : Fin m → V)
    (zero : V) :
    ∀ (ks : List (Fin L))
      (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
      (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
      (gc : Fin (L + J) → V),
      (l3a_cutLoop x resBal resCap zero ks rows cols gc).Ensures
        (fun out => l3a_colSize out.2.1 ≤ l3a_colSize cols +
          2 * (ks.map (fun k => ((x.cuts k).map (fun u => (vinc x u).length)).sum)).sum) := by
  intro ks
  induction ks with
  | nil =>
      intro rows cols gc
      unfold l3a_cutLoop
      simp
  | cons k ks ih =>
      intro rows cols gc
      unfold l3a_cutLoop
      dsimp only
      simp only [Method.ensures_bind]
      refine (l3c_processCut_colSize x resBal resCap k zero rows cols).weaken ?_
      intro pr hpr
      refine (ih pr.2.1 pr.2.2 (Function.update gc (l3a_pCut k) pr.1)).weaken ?_
      intro out hout
      simp only [List.map_cons, List.sum_cons]
      have h : l3a_colSize out.2.1 ≤ l3a_colSize cols +
          2 * (((x.cuts k).map (fun u => (vinc x u).length)).sum +
            (ks.map (fun k => ((x.cuts k).map (fun u => (vinc x u).length)).sum)).sum) := by
        omega
      omega

private lemma l3c_accounts_and_prefix {Q A : Type} {R : Q → Type}
    {p : Method R A} {fee : Q → Nat} {P : A → Prop} (c n : Nat)
    (hw : p.Accounts fee (fun _ t => c + t ≤ n)) (he : p.Ensures P) :
    p.Accounts fee (fun a t => P a ∧ c + t ≤ n) := by
  induction p generalizing P c with
  | done a => exact ⟨he, hw⟩
  | call q k ih =>
      intro x
      refine (ih x (P := P) (c := c + fee q)
        ((hw x).weaken (fun a t ht => by omega)) (he x)).weaken ?_
      intro a t ht
      exact ⟨ht.1, by omega⟩

private lemma l3c_within_ensures {Q A : Type} {R : Q → Type}
    {p : Method R A} {fee : Q → Nat} {n : Nat} {P : A → Prop}
    (hw : p.Within fee n) (he : p.Ensures P) :
    p.Accounts fee (fun a t => P a ∧ t ≤ n) := by
  have hw' : p.Accounts fee (fun _ t => 0 + t ≤ n) := by
    unfold Method.Within at hw
    simpa using hw
  have := l3c_accounts_and_prefix (P := P) 0 n hw' he
  simpa using this

private lemma l3c_accounts_bind {Q A B : Type} {R : Q → Type}
    {fee : Q → Nat} {p : Method R A} {f : A → Method R B}
    {P : A → Prop} {Q' : B → Prop} {n m : Nat}
    (hp : p.Accounts fee (fun a u => P a ∧ u ≤ n))
    (hf : ∀ a, P a → (f a).Accounts fee (fun b v => Q' b ∧ v ≤ m)) :
    (p >>= f).Accounts fee (fun b t => Q' b ∧ t ≤ n + m) := by
  rw [Method.accounts_bind]
  refine hp.weaken ?_
  intro a u ha
  refine (hf a ha.1).weaken ?_
  intro b v ⟨hb, hv⟩
  exact ⟨hb, by omega⟩

private lemma l3c_accounts_of_within {Q A : Type} {R : Q → Type}
    {p : Method R A} {fee : Q → Nat} {n : Nat} (h : p.Within fee n) :
    p.Accounts fee (fun _ t => True ∧ t ≤ n) :=
  h.weaken (fun _ _ ht => ⟨trivial, ht⟩)

private lemma l3c_accounts_pure {Q A : Type} {R : Q → Type}
    {fee : Q → Nat} (a : A) :
    (pure a : Method R A).Accounts fee (fun b t => b = a ∧ t ≤ 0) :=
  ⟨rfl, le_refl 0⟩

private lemma l3c_cutMap_le {V : Type} {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (k : Fin L) :
    ((x.cuts k).map (fun u => (vinc x u).length)).sum ≤
      ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum := by
  induction (x.cuts k) with
  | nil => simp
  | cons u us ih =>
      simp only [List.map_cons, List.sum_cons] at *
      omega

private lemma l3c_cutLoop_colSize_bound {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (resBal : Fin n → V) (resCap : Fin m → V)
    (zero : V) (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (gc : Fin (L + J) → V) :
    (l3a_cutLoop x resBal resCap zero (List.finRange L) rows cols gc).Ensures
      (fun out => l3a_colSize out.2.1 ≤ l3a_colSize cols +
        2 * ∑ k : Fin L, ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum) := by
  refine (l3c_cutLoop_colSize x resBal resCap zero (List.finRange L) rows cols gc).weaken ?_
  intro out hout
  have hsum : ((List.finRange L).map (fun k =>
      ((x.cuts k).map (fun u => (vinc x u).length)).sum)).sum =
      ∑ k : Fin L, ((x.cuts k).map (fun u => (vinc x u).length)).sum :=
    l3a_finRange_sum_comm _
  rw [hsum] at hout
  have hle : (∑ k : Fin L, ((x.cuts k).map (fun u => (vinc x u).length)).sum) ≤
      ∑ k : Fin L, ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum :=
    Finset.sum_le_sum (fun k _ => l3c_cutMap_le x k)
  omega

private lemma l3c_accounts_bind_pure {Q A : Type} {R : Q → Type}
    {p : Method R A} {fee : Q → Nat} {P : A → Nat → Prop}
    (h : p.Accounts fee P) : (p >>= pure).Accounts fee P := by
  rw [Method.accounts_bind]
  refine h.weaken ?_
  intro a n ha
  exact ha

private lemma l3c_loops_accounts {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (hCost : ℕ)
    (zero four quarter : V)
    (resBal : Fin n → V) (resCap : Fin m → V) (resLoad : Fin J → V)
    (rows : Fin (m + (m + J)) → List (Fin (L + J) × V × V))
    (cols : Fin (L + J) → List (Fin (m + (m + K)) × V))
    (gc : Fin (L + J) → V) :
    (((l3a_cutLoop x resBal resCap zero (List.finRange L) rows cols gc) >>= fun st1 =>
      (l3a_flowLoadLoop x zero four (List.finRange m) st1.1 st1.2.1) >>= fun rc2 =>
      (l3a_loadLoop x four quarter resLoad (List.finRange J) rc2.1 rc2.2 st1.2.2) >>= fun st3 =>
      pure st3)).Accounts (opFee hCost)
      (fun out t =>
        l3a_colSize out.2.1 ≤ l3a_colSize cols +
            2 * ∑ k : Fin L, ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum + m + J ∧
          t ≤ 10 * (∑ k : Fin L, ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum) +
            (5 * m + 4 * J)) := by
  set C : ℕ := ∑ k : Fin L, ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum with hC
  have h1 : (l3a_cutLoop x resBal resCap zero (List.finRange L) rows cols gc).Accounts
      (opFee hCost)
      (fun st1 u => l3a_colSize st1.2.1 ≤ l3a_colSize cols + 2 * C ∧ u ≤ 10 * C) := by
    have hw : (l3a_cutLoop x resBal resCap zero (List.finRange L) rows cols gc).Within
        (opFee hCost) (10 * C) := by
      have h := l3a_cutLoop_within_refined x resBal resCap zero hCost (List.finRange L)
        rows cols gc
      rw [hC]
      have hsum : ((List.finRange L).map (fun k =>
          ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum)).sum =
          ∑ k : Fin L, ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum :=
        l3a_finRange_sum_comm _
      rw [hsum] at h
      exact h
    have he := l3c_cutLoop_colSize_bound x resBal resCap zero rows cols gc
    have hacc := l3c_within_ensures hw he
    refine hacc.weaken ?_
    intro st1 u ⟨hcol, hu⟩
    exact ⟨by rw [hC]; exact hcol, hu⟩
  -- unfold target one bind layer
  change ((l3a_cutLoop x resBal resCap zero (List.finRange L) rows cols gc) >>= fun st1 =>
      ((l3a_flowLoadLoop x zero four (List.finRange m) st1.1 st1.2.1) >>= fun rc2 =>
      ((l3a_loadLoop x four quarter resLoad (List.finRange J) rc2.1 rc2.2 st1.2.2) >>= fun st3 =>
      pure st3))).Accounts (opFee hCost) _
  refine (l3c_accounts_bind h1 ?_)
  intro st1 hst1
  -- prove flowLoad >>= load >>= pure with predicate finalcol ∧ cost ≤ 5m+4J
  have h2 : (l3a_flowLoadLoop x zero four (List.finRange m) st1.1 st1.2.1).Accounts
      (opFee hCost)
      (fun rc2 u => l3a_colSize rc2.2 ≤ l3a_colSize cols + 2 * C + m ∧ u ≤ 5 * m) := by
    let cols1 : Fin (L + J) → List (Fin (m + (m + K)) × V) := st1.2.1
    have hw : (l3a_flowLoadLoop x zero four (List.finRange m) st1.1 cols1).Within
        (opFee hCost) (5 * m) := by
      have h := l3a_flowLoadLoop_within x zero four hCost (List.finRange m) st1.1 cols1
      simpa using h
    have he : (l3a_flowLoadLoop x zero four (List.finRange m) st1.1 cols1).Ensures
        (fun rc2 => l3a_colSize rc2.2 = l3a_colSize cols1 + m) := by
      refine (l3c_flowLoadLoop_colSize x zero four (List.finRange m) st1.1 cols1).weaken ?_
      intro out hout
      simpa using hout
    have hacc := l3c_within_ensures hw he
    refine hacc.weaken ?_
    intro rc2 u ⟨hcol, hu⟩
    rw [hcol]
    have hcols1 : l3a_colSize cols1 ≤ l3a_colSize cols + 2 * C := hst1
    exact ⟨by omega, hu⟩
  change ((l3a_flowLoadLoop x zero four (List.finRange m) st1.1 st1.2.1) >>= fun rc2 =>
      ((l3a_loadLoop x four quarter resLoad (List.finRange J) rc2.1 rc2.2 st1.2.2) >>= fun st3 =>
      pure st3)).Accounts (opFee hCost) _
  refine (l3c_accounts_bind h2 ?_)
  intro rc2 hrc2
  have h3 : (l3a_loadLoop x four quarter resLoad (List.finRange J)
        rc2.1 rc2.2 st1.2.2).Accounts (opFee hCost)
      (fun out u => l3a_colSize out.2.1 ≤ l3a_colSize cols + 2 * C + m + J ∧
        u ≤ 4 * J) := by
    have hw : (l3a_loadLoop x four quarter resLoad (List.finRange J)
        rc2.1 rc2.2 st1.2.2).Within (opFee hCost) (4 * J) := by
      have h := l3a_loadLoop_within x four quarter resLoad hCost (List.finRange J)
        rc2.1 rc2.2 st1.2.2
      simpa using h
    have he : (l3a_loadLoop x four quarter resLoad (List.finRange J)
        rc2.1 rc2.2 st1.2.2).Ensures
        (fun out => l3a_colSize out.2.1 = l3a_colSize rc2.2 + J) := by
      refine (l3c_loadLoop_colSize x four quarter resLoad (List.finRange J)
        rc2.1 rc2.2 st1.2.2).weaken ?_
      intro out hout
      simpa using hout
    have hacc := l3c_within_ensures hw he
    refine hacc.weaken ?_
    intro out u ⟨hcol, hu⟩
    rw [hcol]
    exact ⟨by omega, hu⟩
  change ((l3a_loadLoop x four quarter resLoad (List.finRange J) rc2.1 rc2.2 st1.2.2) >>=
      fun st3 => pure st3).Accounts (opFee hCost) _
  exact l3c_accounts_bind_pure h3

private lemma l3c_tail_within {V : Type} {n m J L K : ℕ}
    (x : IpmIn V n m J L K) (hCost : ℕ)
    (zero one negOne four quarter denomAH : V)
    (resBal : Fin n → V) (resCap : Fin m → V) (resLoad : Fin J → V)
    (coefs : Fin (m + (m + J)) → V × V × V)
    (f0 : Fin (m + (m + K)) → V) :
    (do
      let N := m + (m + J)
       let p := L + J
       let q := m + (m + K)
       let rows0 : Fin N → List (Fin p × V × V) := fun _ => []
       let cols0 : Fin p → List (Fin q × V) := fun _ => []
       let gc0 : Fin p → V := fun _ => zero
       let st1 ← l3a_cutLoop x resBal resCap zero (List.finRange L) rows0 cols0 gc0
       let rows1 := st1.1
       let cols1 := st1.2.1
       let gc1 := st1.2.2
       let rc2 ← l3a_flowLoadLoop x zero four (List.finRange m) rows1 cols1
       let rows2 := rc2.1
       let cols2 := rc2.2
       let st3 ← l3a_loadLoop x four quarter resLoad (List.finRange J) rows2 cols2 gc1
       let rows3 := st3.1
       let cols3 := st3.2.1
       let gc3 := st3.2.2
       let sortedCols : Fin p → List (Fin q × V) := fun j =>
         List.mergeSort (cols3 j) (fun a b : Fin q × V => a.1 ≤ b.1)
       let preLists ← l3a_buildFinArray
         (fun j => (do let a ← l3a_prefixLoopM zero ((sortedCols j).map Prod.snd); pure (a : List V)))
         (fun _ => []) (List.finRange p)
       let loVal ← l3a_div negOne x.h
       pure (l3a_mkOut x zero loVal coefs f0 gc3 rows3 sortedCols preLists)).Within      (opFee hCost)
      (12 * (∑ k : Fin L, ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum) +
        6 * m + 5 * J + 1) := by
  set C : ℕ := ∑ k : Fin L, ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum with hC
  dsimp only
  let rows0 : Fin (m + (m + J)) → List (Fin (L + J) × V × V) := fun _ => []
  let cols0 : Fin (L + J) → List (Fin (m + (m + K)) × V) := fun _ => []
  let gc0 : Fin (L + J) → V := fun _ => zero
  have hbase : l3a_colSize cols0 = 0 := by simp [l3a_colSize, cols0]
  unfold Method.Within
  -- nested proof
  have hcut : (l3a_cutLoop x resBal resCap zero (List.finRange L) rows0 cols0 gc0).Accounts
      (opFee hCost)
      (fun st1 u => l3a_colSize st1.2.1 ≤ l3a_colSize cols0 + 2 * C ∧ u ≤ 10 * C) := by
    have hw : (l3a_cutLoop x resBal resCap zero (List.finRange L) rows0 cols0 gc0).Within
        (opFee hCost) (10 * C) := by
      have h := l3a_cutLoop_within_refined x resBal resCap zero hCost (List.finRange L)
        rows0 cols0 gc0
      rw [hC]
      have hsum : ((List.finRange L).map (fun k =>
          ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum)).sum =
          ∑ k : Fin L, ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum :=
        l3a_finRange_sum_comm _
      rw [hsum] at h
      exact h
    have he := l3c_cutLoop_colSize_bound x resBal resCap zero rows0 cols0 gc0
    have hacc := l3c_within_ensures hw he
    refine hacc.weaken ?_
    intro st1 u ⟨hcol, hu⟩
    exact ⟨by rw [hC]; exact hcol, hu⟩
  -- The expected outer predicate doesn't match the natural total yet; prove with nested bound.
  -- We'll prove a generalized accounts and weaken at end.
  have hall : ((l3a_cutLoop x resBal resCap zero (List.finRange L) rows0 cols0 gc0) >>=
      fun st1 =>
      (l3a_flowLoadLoop x zero four (List.finRange m) st1.1 st1.2.1) >>= fun rc2 =>
      (l3a_loadLoop x four quarter resLoad (List.finRange J) rc2.1 rc2.2 st1.2.2) >>=
        fun st3 =>
      (do
        let sortedCols : Fin (L + J) → List (Fin (m + (m + K)) × V) := fun j =>
          List.mergeSort (st3.2.1 j) (fun a b : Fin (m + (m + K)) × V => a.1 ≤ b.1)
        let preLists ← l3a_buildFinArray
          (fun j => (do let a ← l3a_prefixLoopM zero ((sortedCols j).map Prod.snd); pure (a : List V)))
          (fun _ => []) (List.finRange (L + J))
        let loVal ← l3a_div negOne x.h
        pure (l3a_mkOut x zero loVal coefs f0 st3.2.2 st3.1 sortedCols preLists))).Accounts
      (opFee hCost)
      (fun _ t => True ∧ t ≤
        10 * C + (5 * m + (4 * J + ((l3a_colSize cols0 + 2 * C + m + J) + 1)))) := by
    refine (l3c_accounts_bind hcut ?_)
    intro st1 hst1
    have hflow : (l3a_flowLoadLoop x zero four (List.finRange m)
          st1.1 st1.2.1).Accounts (opFee hCost)
        (fun rc2 u => l3a_colSize rc2.2 ≤ l3a_colSize cols0 + 2 * C + m ∧
          u ≤ 5 * m) := by
      let cols1 : Fin (L + J) → List (Fin (m + (m + K)) × V) := st1.2.1
      have hw : (l3a_flowLoadLoop x zero four (List.finRange m) st1.1 cols1).Within
          (opFee hCost) (5 * m) := by
        have h := l3a_flowLoadLoop_within x zero four hCost (List.finRange m) st1.1 cols1
        simpa using h
      have he : (l3a_flowLoadLoop x zero four (List.finRange m) st1.1 cols1).Ensures
          (fun rc2 => l3a_colSize rc2.2 = l3a_colSize cols1 + m) := by
        refine (l3c_flowLoadLoop_colSize x zero four (List.finRange m) st1.1 cols1).weaken ?_
        intro out hout
        simpa using hout
      have hacc := l3c_within_ensures hw he
      refine hacc.weaken ?_
      intro rc2 u ⟨hcol, hu⟩
      rw [hcol]
      have hcols1 : l3a_colSize cols1 ≤ l3a_colSize cols0 + 2 * C := hst1
      exact ⟨by omega, hu⟩
    refine (l3c_accounts_bind hflow ?_)
    intro rc2 hrc2
    have hload : (l3a_loadLoop x four quarter resLoad (List.finRange J)
          rc2.1 rc2.2 st1.2.2).Accounts (opFee hCost)
        (fun out u => l3a_colSize out.2.1 ≤ l3a_colSize cols0 + 2 * C + m + J ∧
          u ≤ 4 * J) := by
      have hw : (l3a_loadLoop x four quarter resLoad (List.finRange J)
          rc2.1 rc2.2 st1.2.2).Within (opFee hCost) (4 * J) := by
        have h := l3a_loadLoop_within x four quarter resLoad hCost (List.finRange J)
          rc2.1 rc2.2 st1.2.2
        simpa using h
      have he : (l3a_loadLoop x four quarter resLoad (List.finRange J)
          rc2.1 rc2.2 st1.2.2).Ensures
          (fun out => l3a_colSize out.2.1 = l3a_colSize rc2.2 + J) := by
        refine (l3c_loadLoop_colSize x four quarter resLoad (List.finRange J)
          rc2.1 rc2.2 st1.2.2).weaken ?_
        intro out hout
        simpa using hout
      have hacc := l3c_within_ensures hw he
      refine hacc.weaken ?_
      intro out u ⟨hcol, hu⟩
      rw [hcol]
      have hcols2 : l3a_colSize rc2.2 ≤ l3a_colSize cols0 + 2 * C + m := hrc2
      exact ⟨by omega, hu⟩
    refine (l3c_accounts_bind hload ?_)
    intro st3 hst3
    have hremacc : (do
        let sortedCols : Fin (L + J) → List (Fin (m + (m + K)) × V) := fun j =>
          List.mergeSort (st3.2.1 j) (fun a b : Fin (m + (m + K)) × V => a.1 ≤ b.1)
        let preLists ← l3a_buildFinArray
          (fun j => (do let a ← l3a_prefixLoopM zero ((sortedCols j).map Prod.snd); pure (a : List V)))
          (fun _ => []) (List.finRange (L + J))
        let loVal ← l3a_div negOne x.h
        pure (l3a_mkOut x zero loVal coefs f0 st3.2.2 st3.1 sortedCols preLists)).Accounts
        (opFee hCost)
        (fun _ v => True ∧ v ≤ (l3a_colSize cols0 + 2 * C + m + J) + 1) := by
      let sortedCols : Fin (L + J) → List (Fin (m + (m + K)) × V) := fun j =>
        List.mergeSort (st3.2.1 j) (fun a b : Fin (m + (m + K)) × V => a.1 ≤ b.1)
      have hpre : (l3a_buildFinArray
          (fun j => (do let a ← l3a_prefixLoopM zero ((sortedCols j).map Prod.snd); pure (a : List V)))
          (fun _ => []) (List.finRange (L + J))).Within (opFee hCost)
          (l3a_colSize st3.2.1) := by
        have hb := l3a_buildFinArray_within_var
          (A := List V)
          (fun j : Fin (L + J) =>
            (do let a ← l3a_prefixLoopM (V := V) zero ((sortedCols j).map Prod.snd);
                pure (a : List V)))
          (fun _ : Fin (L + J) => ([] : List V))
          hCost (fun j : Fin (L + J) => (sortedCols j).length)
          (fun j => by
            have h := l3a_prefixLoopM_within (V := V) zero hCost ((sortedCols j).map Prod.snd)
            refine (h.bind (m := 0) ?_).mono ?_
            · intro a
              exact Method.within_pure _ _
            · simp)
          (List.finRange (L + J))
        refine hb.mono ?_
        rw [l3a_finRange_sum_comm]
        apply le_of_eq
        unfold l3a_colSize
        apply Finset.sum_congr rfl
        intro j _
        simp [sortedCols]
      have hrem : (do
          let preLists ← l3a_buildFinArray
            (fun j => (do let a ← l3a_prefixLoopM zero ((sortedCols j).map Prod.snd); pure (a : List V)))
            (fun _ => []) (List.finRange (L + J))
          let loVal ← l3a_div negOne x.h
          pure (l3a_mkOut x zero loVal coefs f0 st3.2.2 st3.1 sortedCols preLists)).Within
          (opFee hCost)
          ((l3a_colSize cols0 + 2 * C + m + J) + 1) := by
        change ((l3a_buildFinArray
            (fun j => (do let a ← l3a_prefixLoopM zero ((sortedCols j).map Prod.snd); pure (a : List V)))
            (fun _ => []) (List.finRange (L + J))) >>= fun preLists =>
            (l3a_div negOne x.h) >>= fun loVal =>
            pure (l3a_mkOut x zero loVal coefs f0 st3.2.2 st3.1 sortedCols preLists)).Within
            (opFee hCost)
            ((l3a_colSize cols0 + 2 * C + m + J) + 1)
        have hdiv : ∀ preLists : Fin (L + J) → List V,
            ((l3a_div negOne x.h) >>= fun loVal =>
              pure (l3a_mkOut x zero loVal coefs f0 st3.2.2 st3.1 sortedCols preLists)).Within
              (opFee hCost) 1 := by
          intro preLists
          refine ((l3a_div_within negOne x.h hCost).bind (m := 0) ?_).mono ?_
          · intro loVal
            exact Method.within_pure _ _
          · omega
        refine (hpre.bind (m := 1) hdiv).mono ?_
        have hcol3 : l3a_colSize st3.2.1 ≤ l3a_colSize cols0 + 2 * C + m + J := hst3
        omega
      -- convert the do-let shape to bind shape and use accounts_of_within
      exact l3c_accounts_of_within hrem
    exact hremacc
  refine hall.weaken ?_
  intro out t ht
  have hcost := ht.2
  rw [hbase] at hcost
  omega
-- Sketch: one `Within` lemma per sub-method of `buildDataM` (residual, per-cut marks and weights,
-- rows, columns, coefficients), composed with `Within.bind`; each list scan costs its length.
/-- **Cost**: linear in `n + m + J + K`, the cut volume and the incidence/member list lengths. -/
theorem buildDataM_within {V : Type} [Inhabited V] {n m J L K : ℕ} (x : IpmIn V n m J L K)
    (hCost : ℕ) :
    (buildDataM x).Within (opFee hCost)
      (100 * (n + m + J + K + 1) + 20 * ∑ k, ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum +
        ∑ v, (x.inc v).length + 2 * ∑ j, (x.members j).length + J) := by
  let N : ℕ := m + (m + J)
  let C : ℕ := ∑ k : Fin L, ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum
  let c7 : ℕ := ((List.finRange n).map (fun v : Fin n => (x.inc v).length + 1)).sum
  let c8 : ℕ := ((List.finRange m).map (fun _ : Fin m => 2)).sum
  let c9 : ℕ := ((List.finRange J).map (fun j : Fin J => 2 * (x.members j).length + 1)).sum
  let c10 : ℕ := ((List.finRange N).map (fun _ : Fin N => 7)).sum
  let c11 : ℕ := ((List.finRange N).map (fun _ : Fin N => 3)).sum
  let c12 : ℕ := (List.finRange N).length
  let B : ℕ := 12 * C + 6 * m + 5 * J + 1
  let E : ℕ := 1 + (1 + (1 + (1 + (1 + (1 +
    (c7 + (c8 + (c9 + (c10 + (c11 + (c12 + B)))))))))))
  have hCeq : C = ∑ k : Fin L, ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum := rfl
  have hc7 : c7 = (∑ v : Fin n, (x.inc v).length) + n := by
    dsimp only [c7]
    rw [l3a_finRange_sum_comm]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_const]
  have hc8 : c8 = 2 * m := by
    dsimp only [c8]
    rw [l3a_finRange_sum_comm]
    simp [Finset.sum_const]
    omega
  have hc9 : c9 = 2 * (∑ j : Fin J, (x.members j).length) + J := by
    dsimp only [c9]
    rw [l3a_finRange_sum_comm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Finset.sum_const]
  have hc10 : c10 = 7 * (m + (m + J)) := by
    dsimp only [c10, N]
    rw [l3a_finRange_sum_comm]
    simp [Finset.sum_const, Nat.mul_comm]
  have hc11 : c11 = 3 * (m + (m + J)) := by
    dsimp only [c11, N]
    rw [l3a_finRange_sum_comm]
    simp [Finset.sum_const, Nat.mul_comm]
  have hc12 : c12 = m + (m + J) := by
    dsimp only [c12, N]
    simp
  have hE : E ≤ 100 * (n + m + J + K + 1) +
      20 * ∑ k, ((x.cuts k).map (fun u => (vinc x u).length + 2)).sum +
      ∑ v, (x.inc v).length + 2 * ∑ j, (x.members j).length + J := by
    dsimp only [E, B]
    rw [hc7, hc8, hc9, hc10, hc11, hc12, ← hCeq]
    omega
  suffices h : (buildDataM x).Within (opFee hCost) E from h.mono hE
  unfold buildDataM l3a_buildDataM
  dsimp only [E, N, C, c7, c8, c9, c10, c11, c12, B]
  refine ((l3a_const_within (V := V) (0 : ℚ) hCost).bind ?_)
  · intro zero
    refine ((l3a_const_within (V := V) (1 : ℚ) hCost).bind ?_)
    · intro one
      refine ((l3a_const_within (V := V) ((-1 : ℚ)) hCost).bind ?_)
      · intro negOne
        refine ((l3a_const_within (V := V) (4 : ℚ) hCost).bind ?_)
        · intro four
          refine ((l3a_const_within (V := V) (1 / 4 : ℚ) hCost).bind ?_)
          · intro quarter
            refine ((l3a_mul_within x.alpha x.h hCost).bind ?_)
            · intro denomAH
              refine ((l3a_buildFinArray_within_var
                (fun v : Fin n => l3a_resBalVertex x zero v)
                (fun _ : Fin n => zero) hCost
                (fun v : Fin n => (x.inc v).length + 1)
                (fun v => l3a_resBalVertex_within x zero v hCost)
                (List.finRange n)).bind ?_)
              · intro resBal
                refine ((l3a_buildFinArray_within_var
                  (fun e : Fin m => l3a_resCap x e)
                  (fun _ : Fin m => zero) hCost
                  (fun _ : Fin m => 2)
                  (fun e => l3a_resCap_within x e hCost)
                  (List.finRange m)).bind ?_)
                · intro resCap
                  refine ((l3a_buildFinArray_within_var
                    (fun j : Fin J => l3a_resLoadVertex x zero j)
                    (fun _ : Fin J => zero) hCost
                    (fun j : Fin J => 2 * (x.members j).length + 1)
                    (fun j => l3a_resLoadVertex_within x zero j hCost)
                    (List.finRange J)).bind ?_)
                  · intro resLoad
                    refine ((l3a_buildFinArray_within_var
                      (fun c : Fin (m + (m + J)) => l3a_coefAt x one denomAH c)
                      (fun _ => (zero, zero, zero)) hCost
                      (fun _ : Fin (m + (m + J)) => 7)
                      (fun c => l3a_coefAt_within x one denomAH c hCost)
                      (List.finRange (m + (m + J)))).bind ?_)
                    · intro coefs
                      refine ((l3a_buildFinArray_within_var
                        (fun c : Fin (m + (m + J)) =>
                          l3a_f0Coord (coefs c).1 (coefs c).2.1 (coefs c).2.2)
                        (fun _ => zero) hCost
                        (fun _ : Fin (m + (m + J)) => 3)
                        (fun c => l3a_f0Coord_within _ _ _ hCost)
                        (List.finRange (m + (m + J)))).bind ?_)
                      · intro f0coord
                        exact (l3a_f0Loop_within (l3a_blockOfCoord x) f0coord hCost
                          (List.finRange (m + (m + J))) (fun _ => zero)).bind
                          (fun f0 => l3c_tail_within x hCost zero one negOne four quarter
                            denomAH resBal resCap resLoad coefs f0)

end BlockFlow.Impl
