import Formalgo.Core.Code.Graph
import Formalgo.Lib.IR.Semantics
import Formalgo.Lib.IR.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option linter.all false

/-! # Reusable `Code.encode (Value := ℕ)` lemmas and `AlgoIR` stream combinators

LLM-generated; not checked by a human.

Provides exact stream characterizations for `MultiDigraph (Fin n) (Fin m)`,
`SimpleGraph (Fin n)`, `Set (Fin n)`, `Fin n → β`, `Option α`, and linear-time
`AlgoIR` reading/writing/filtering/logarithm building blocks used by the `pre` and `post`
codecs of all five algorithm families (`MaxFlow`, `MinCostFlow`, `MulticommodityFlow`,
`DirectedSpectralCuts`, `GraphSeparators`).
-/


namespace Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs

open Formalgo Formalgo.Lib.IR

/-! ## 1. Exact `Code.encode (Value := ℕ)` characterizations -/

theorem fin_sort_univ (n : ℕ) :
    (Set.finite_univ.toFinset : Finset (Fin n)).sort = List.finRange n := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
  · exact Finset.pairwise_sort _ _
  · exact (List.pairwise_lt_finRange n).imp (fun h => le_of_lt h)
  · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (List.nodup_finRange n)]
    intro v
    simp [Finset.mem_sort, List.mem_finRange]

private theorem map_finRange_eq_ofFn {n : ℕ} {β : Type*} (f : Fin n → β) :
    (List.finRange n).map f = List.ofFn f := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

private theorem map_val_finRange (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i hi _
  simp

private theorem flatMap_eq_flatten_map {α β : Type*} (f : α → List β) (l : List α) :
    l.flatMap f = (l.map f).flatten := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem code_position_fin {n : ℕ} (v : Fin n) : Code.position v = v.val := by
  unfold Code.position
  rw [fin_sort_univ]
  exact List.idxOf_finRange v

theorem code_list_nat (l : List ℕ) :
    Code.encode (Value := ℕ) l = l.length :: l := by
  change [l.length] ++ l.flatMap (fun x => [x]) = l.length :: l
  simp

theorem code_option_eq {α : Type*} [Code α ℕ] (o : Option α) :
    Code.encode (Value := ℕ) o =
      match o with
      | none => [0]
      | some a => 1 :: Code.encode (Value := ℕ) a := by
  cases o with
  | none => rfl
  | some a =>
    change [1] ++ (Code.encode (Value := ℕ) a ++ []) = _
    simp

theorem code_fun_fin {n : ℕ} {β : Type*} [Inhabited β] [Code β ℕ] (f : Fin n → β) :
    Code.encode (Value := ℕ) f =
      n :: (List.ofFn f).flatMap (Code.encode (Value := ℕ)) := by
  change [(Set.finite_univ.toFinset : Finset (Fin n)).sort.map f |>.length] ++
    ((Set.finite_univ.toFinset : Finset (Fin n)).sort.map f).flatMap
      (Code.encode (Value := ℕ)) = _
  rw [fin_sort_univ, map_finRange_eq_ofFn]
  simp

theorem code_fun_fin_nat {n : ℕ} (f : Fin n → ℕ) :
    Code.encode (Value := ℕ) f = n :: List.ofFn f := by
  rw [code_fun_fin]
  simp [Code.encode]

theorem code_fun_fin_pair {n : ℕ} (f : Fin n → ℕ × ℕ) :
    Code.encode (Value := ℕ) f =
      n :: (List.ofFn f).flatMap (fun p => [p.1, p.2]) := by
  rw [code_fun_fin]
  rfl

theorem code_set_fin {n : ℕ} (S : Set (Fin n)) :
    Code.encode (Value := ℕ) S =
      S.toFinite.toFinset.card :: (S.toFinite.toFinset.sort.map Fin.val) := by
  change Code.encode (Value := ℕ) (S.toFinite.toFinset.sort.map Code.position) = _
  rw [code_list_nat]
  have hmap : S.toFinite.toFinset.sort.map Code.position =
      S.toFinite.toFinset.sort.map Fin.val := by
    apply List.map_congr_left
    intro v _
    exact code_position_fin v
  rw [hmap, List.length_map, Finset.length_sort]

theorem code_set_fin_eq_univ_iff {n : ℕ} (S : Set (Fin n)) :
    S = Set.univ ↔ S.toFinite.toFinset.card = n := by
  constructor
  · rintro rfl
    have : (Set.univ : Set (Fin n)).toFinite.toFinset = Finset.univ := by ext x; simp
    rw [this, Finset.card_fin]
  · intro hcard
    have hsub : S.toFinite.toFinset ⊆ Finset.univ := Finset.subset_univ _
    have heq : S.toFinite.toFinset = Finset.univ :=
      Finset.eq_of_subset_of_card_le hsub (by simp [hcard])
    ext x
    simp only [Set.mem_univ, iff_true]
    have : x ∈ S.toFinite.toFinset := by rw [heq]; exact Finset.mem_univ x
    simpa using this

theorem fin_filter_range_eq_sort {n : ℕ} (P : Fin n → Bool) :
    let S : Set (Fin n) := {v | P v = true}
    S.toFinite.toFinset.sort.map Fin.val =
      (List.range n).filter (fun i => if h : i < n then P ⟨i, h⟩ else false) := by
  intro S
  have h1 : S.toFinite.toFinset.sort = (List.finRange n).filter P := by
    apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    · exact Finset.pairwise_sort _ _
    · exact ((List.pairwise_lt_finRange n).imp (fun h => le_of_lt h)).filter P
    · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
        ((List.nodup_finRange n).filter P)]
      intro v
      simp [S, Finset.mem_sort, List.mem_filter, List.mem_finRange]
  rw [h1]
  have h2 : List.range n = (List.finRange n).map Fin.val := (map_val_finRange n).symm
  rw [h2, List.filter_map]
  congr 1
  apply List.filter_congr
  intro v _
  simp [v.isLt]

theorem code_set_fin_of_bool {n : ℕ} (P : Fin n → Bool) :
    let xs := (List.range n).filter (fun i => if h : i < n then P ⟨i, h⟩ else false)
    Code.encode (Value := ℕ) ({v : Fin n | P v = true} : Set (Fin n)) = xs.length :: xs := by
  intro xs
  rw [code_set_fin, fin_filter_range_eq_sort P]
  have hlen : ({v : Fin n | P v = true} : Set (Fin n)).toFinite.toFinset.card = xs.length := by
    have := congrArg List.length (fin_filter_range_eq_sort P)
    rw [List.length_map, Finset.length_sort] at this
    exact this
  rw [hlen]

theorem code_edgeSet_sort_full {m : ℕ} {E : Set (Fin m)} (hE : E = Set.univ) :
    (Set.finite_univ.toFinset : Finset E).sort =
      (List.finRange m).map (fun i => ⟨i, hE ▸ Set.mem_univ i⟩) := by
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
  · exact Finset.pairwise_sort _ _
  · rw [List.pairwise_map]
    exact (List.pairwise_lt_finRange m).imp (fun h => le_of_lt h)
  · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
      ((List.nodup_finRange m).map (fun a b h => by injection h))]
    intro ⟨v, hv⟩
    simp [Finset.mem_sort, List.mem_map, List.mem_finRange]

theorem code_fun_edgeSet_full {m : ℕ} {E : Set (Fin m)} (hE : E = Set.univ)
    {β : Type*} [Inhabited β] [Code β ℕ] (f : E → β) :
    Code.encode (Value := ℕ) f =
      m :: (List.ofFn fun i : Fin m => f ⟨i, hE ▸ Set.mem_univ i⟩).flatMap
        (Code.encode (Value := ℕ)) := by
  change [(Set.finite_univ.toFinset : Finset E).sort.map f |>.length] ++
    ((Set.finite_univ.toFinset : Finset E).sort.map f).flatMap
      (Code.encode (Value := ℕ)) = _
  rw [code_edgeSet_sort_full hE, List.map_map, map_finRange_eq_ofFn]
  simp [Function.comp_def]

theorem code_multiDigraph_eq {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m)) :
    Code.encode (Value := ℕ) G =
      Code.encode (Value := ℕ) G.vertexSet ++
      Code.encode (Value := ℕ) G.edgeSet ++
      Code.encode (Value := ℕ)
        (fun e : G.edgeSet => Prod.map Code.position Code.position (G.endpoints e)) := by
  change (Code.encode (Value := ℕ) G.vertexSet ++
      (Code.encode (Value := ℕ) G.edgeSet ++
        Code.encode (Value := ℕ)
          (fun e : G.edgeSet => Prod.map Code.position Code.position (G.endpoints e)))) = _
  rw [List.append_assoc]

theorem code_multiDigraph_full {n m : ℕ} (G : MultiDigraph (Fin n) (Fin m))
    (hV : G.vertexSet = Set.univ) (hE : G.edgeSet = Set.univ) :
    Code.encode (Value := ℕ) G =
      (n :: List.range n) ++ (m :: List.range m) ++
      (m :: (List.ofFn fun i : Fin m =>
        let p := G.endpoints ⟨i, hE ▸ Set.mem_univ i⟩
        [p.1.val, p.2.val]).flatten) := by
  rw [code_multiDigraph_eq]
  have hV' : Code.encode (Value := ℕ) G.vertexSet = n :: List.range n := by
    rw [hV, code_set_fin]
    have hc : (Set.univ : Set (Fin n)).toFinite.toFinset.card = n := by
      have : (Set.univ : Set (Fin n)).toFinite.toFinset = Finset.univ := by ext x; simp
      rw [this, Finset.card_fin]
    rw [hc]
    congr 1
    have hs : (Set.univ : Set (Fin n)).toFinite.toFinset.sort = List.finRange n := fin_sort_univ n
    rw [hs, map_val_finRange]
  have hE' : Code.encode (Value := ℕ) G.edgeSet = m :: List.range m := by
    rw [hE, code_set_fin]
    have hc : (Set.univ : Set (Fin m)).toFinite.toFinset.card = m := by
      have : (Set.univ : Set (Fin m)).toFinite.toFinset = Finset.univ := by ext x; simp
      rw [this, Finset.card_fin]
    rw [hc]
    congr 1
    have hs : (Set.univ : Set (Fin m)).toFinite.toFinset.sort = List.finRange m := fin_sort_univ m
    rw [hs, map_val_finRange]
  have hEp : Code.encode (Value := ℕ)
      (fun e : G.edgeSet => Prod.map Code.position Code.position (G.endpoints e)) =
      m :: (List.ofFn fun i : Fin m =>
        let p := G.endpoints ⟨i, hE ▸ Set.mem_univ i⟩
        [p.1.val, p.2.val]).flatten := by
    rw [code_fun_edgeSet_full hE]
    congr 1
    rw [flatMap_eq_flatten_map, List.map_ofFn]
    congr 2
    funext i
    simp [Code.encode, code_position_fin]
  rw [hV', hE', hEp]

theorem code_simpleGraph_eq {n : ℕ} (Γ : SimpleGraph (Fin n)) :
    Code.encode (Value := ℕ) Γ =
      n :: (List.ofFn fun u : Fin n =>
        Code.encode (Value := ℕ) ({v : Fin n | Γ.Adj u v} : Set (Fin n))).flatten := by
  change Code.encode (Value := ℕ) (fun u : Fin n => ({v : Fin n | Γ.Adj u v} : Set (Fin n))) = _
  rw [code_fun_fin, flatMap_eq_flatten_map, List.map_ofFn]
  rfl

/-! ## 2. Reusable `AlgoIR` stream combinators -/

/-- Skip `n` words from `inStream` (`cntV` holds `n`; `idxV`, `tmpV` are distinct scratch vars). -/
def skipN (cntV idxV tmpV : Var) : Stmt :=
  .seq (.setVar idxV (.lit 0))
    (.whileLoop (.bin .less (.var idxV) (.var cntV))
      (.seq (.readIn tmpV)
        (.setVar idxV (.bin .add (.var idxV) (.lit 1)))))

theorem skipN_wf {cntV idxV tmpV : Var} : (skipN cntV idxV tmpV).wfCalls [] := by
  simp [skipN, Stmt.wfCalls]

theorem skipN_exec {procs : List Proc} {W : ℕ} {cntV idxV tmpV : Var}
    (h1 : idxV ≠ cntV) (h2 : tmpV ≠ cntV) (h3 : tmpV ≠ idxV)
    {xs rest : List ℕ} {st : State}
    (hW : 1 < W) (hcnt : st.env cntV = xs.length) (hlenW : xs.length + 1 < W)
    (hin : st.inStream = xs ++ rest) (hvals : ∀ v ∈ xs, v < W) :
    ∃ env' k,
      Exec procs W (skipN cntV idxV tmpV) st ⟨env', st.heap, rest, st.outStream⟩ k ∧
      k = 1 + 3 * xs.length + 1 ∧
      (∀ z, z ≠ idxV → z ≠ tmpV → env' z = st.env z) := by
  have hloop : ∀ (rem : List ℕ) (i : ℕ) (env : Env),
      env cntV = xs.length → env idxV = i → i + rem.length = xs.length →
      (∀ v ∈ rem, v < W) →
      ∃ env' k,
        Exec procs W (.whileLoop (.bin .less (.var idxV) (.var cntV))
          (.seq (.readIn tmpV) (.setVar idxV (.bin .add (.var idxV) (.lit 1)))))
          ⟨env, st.heap, rem ++ rest, st.outStream⟩
          ⟨env', st.heap, rest, st.outStream⟩ k ∧
        k = 3 * rem.length + 1 ∧
        (∀ z, z ≠ idxV → z ≠ tmpV → env' z = env z) := by
    intro rem
    induction rem with
    | nil =>
      intro i env hce hie hsum _
      have hi : i = xs.length := by simp at hsum; omega
      refine ⟨env, 1, .whileFalse ?_, by simp, fun _ _ _ => rfl⟩
      simp [evalExpr, evalBinOp, hce, hie, hi, show xs.length < W by omega, hW]
    | cons a rem' ih =>
      intro i env hce hie hsum hvr
      have hi_lt : i < xs.length := by simp at hsum; omega
      have hcond : evalExpr W env (.bin .less (.var idxV) (.var cntV)) = some 1 := by
        simp [evalExpr, evalBinOp, hce, hie, show i < W by omega,
          show xs.length < W by omega, hW, hi_lt]
      have haW : a < W := hvr a List.mem_cons_self
      let env1 := env.set tmpV a
      let env2 := env1.set idxV (i + 1)
      have hread : Exec procs W (.readIn tmpV)
          ⟨env, st.heap, (a :: rem') ++ rest, st.outStream⟩
          ⟨env1, st.heap, rem' ++ rest, st.outStream⟩ 1 :=
        .readIn _ rfl haW
      have hinc : Exec procs W (.setVar idxV (.bin .add (.var idxV) (.lit 1)))
          ⟨env1, st.heap, rem' ++ rest, st.outStream⟩
          ⟨env2, st.heap, rem' ++ rest, st.outStream⟩ 1 := by
        refine .setVar _ ?_
        simp [evalExpr, evalBinOp, env1, Env.set_ne _ _ h3.symm, hie,
          show i < W by omega, hW, show i + 1 < W by omega]
      obtain ⟨env', k', hrec, hk', hpres⟩ := ih (i + 1) env2
        (by simp [env2, env1, Env.set_ne _ _ h1.symm, Env.set_ne _ _ h2.symm, hce])
        (by simp [env2])
        (by simp at hsum; omega)
        (fun v hv => hvr v (List.mem_cons_of_mem _ hv))
      refine ⟨env', 1 + (1 + 1) + k', .whileTrue hcond (by decide) (.seq hread hinc) hrec,
        by simp [hk']; omega, fun z hz1 hz2 => ?_⟩
      rw [hpres z hz1 hz2]
      simp [env2, env1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]
  have hinit : Exec procs W (.setVar idxV (.lit 0)) st
      ⟨st.env.set idxV 0, st.heap, xs ++ rest, st.outStream⟩ 1 := by
    have hst : { st with inStream := xs ++ rest } = st := by cases st; simpa using hin.symm
    rw [← hst]
    exact .setVar _ (by simp [evalExpr, show 0 < W by omega])
  obtain ⟨env', k', hlp, hk', hpres⟩ := hloop xs 0 (st.env.set idxV 0)
    (by simp [Env.set_ne _ _ h1.symm, hcnt]) (by simp) (by omega) hvals
  refine ⟨env', 1 + k', .seq hinit hlp, by omega, fun z hz1 hz2 => ?_⟩
  rw [hpres z hz1 hz2, Env.set_ne _ _ hz1]

/-- Read `n` words from `inStream` into a fresh heap array `arrV`. -/
def readArray (arrV lenV idxV tmpV : Var) : Stmt :=
  .seq (.alloc arrV (.var lenV) (.lit 0))
    (.seq (.setVar idxV (.lit 0))
      (.whileLoop (.bin .less (.var idxV) (.var lenV))
        (.seq (.readIn tmpV)
          (.seq (.store (.var arrV) (.var idxV) (.var tmpV))
            (.setVar idxV (.bin .add (.var idxV) (.lit 1)))))))

theorem readArray_wf {arrV lenV idxV tmpV : Var} : (readArray arrV lenV idxV tmpV).wfCalls [] := by
  simp [readArray, Stmt.wfCalls]

theorem readArray_exec {procs : List Proc} {W : ℕ} {arrV lenV idxV tmpV : Var}
    (h_al : arrV ≠ lenV) (h_ai : arrV ≠ idxV) (h_at : arrV ≠ tmpV)
    (h_il : idxV ≠ lenV) (h_tl : tmpV ≠ lenV) (h_ti : tmpV ≠ idxV)
    {xs rest : List ℕ} {st : State}
    (hW : 1 < W) (hlen : st.env lenV = xs.length) (hlenW : xs.length + 1 < W)
    (hheapW : st.heap.length < W)
    (hin : st.inStream = xs ++ rest) (hvals : ∀ v ∈ xs, v < W) :
    ∃ env' k,
      Exec procs W (readArray arrV lenV idxV tmpV) st
        ⟨env', st.heap ++ [xs.toArray], rest, st.outStream⟩ k ∧
      k = xs.length + 1 + 1 + 4 * xs.length + 1 ∧
      env' arrV = st.heap.length ∧
      (∀ z, z ≠ arrV → z ≠ idxV → z ≠ tmpV → env' z = st.env z) := by
  let b := st.heap.length
  have halloc : Exec procs W (.alloc arrV (.var lenV) (.lit 0)) st
      ⟨st.env.set arrV b, st.heap ++ [Array.replicate xs.length 0], xs ++ rest, st.outStream⟩
      (xs.length + 1) := by
    have hst : { st with inStream := xs ++ rest } = st := by cases st; simpa using hin.symm
    rw [← hst]
    exact .alloc _ (by simp [evalExpr, hlen, show xs.length < W by omega])
      (by simp [evalExpr, show 0 < W by omega]) hheapW
  have hzero : Exec procs W (.setVar idxV (.lit 0))
      ⟨st.env.set arrV b, st.heap ++ [Array.replicate xs.length 0], xs ++ rest, st.outStream⟩
      ⟨(st.env.set arrV b).set idxV 0, st.heap ++ [Array.replicate xs.length 0], xs ++ rest, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have hloop : ∀ (rem : List ℕ) (i : ℕ) (arr : Array ℕ) (env : Env)
      (hsz : arr.size = xs.length) (hi_le : i ≤ xs.length),
      (∀ j (hj : j < i), arr[j]'(by omega) = xs[j]'(by omega)) →
      env arrV = b → env lenV = xs.length → env idxV = i →
      i + rem.length = xs.length →
      rem = xs.drop i →
      (∀ v ∈ rem, v < W) →
      ∃ env' k,
        Exec procs W (.whileLoop (.bin .less (.var idxV) (.var lenV))
          (.seq (.readIn tmpV)
            (.seq (.store (.var arrV) (.var idxV) (.var tmpV))
              (.setVar idxV (.bin .add (.var idxV) (.lit 1))))))
          ⟨env, st.heap ++ [arr], rem ++ rest, st.outStream⟩
          ⟨env', st.heap ++ [xs.toArray], rest, st.outStream⟩ k ∧
        k = 4 * rem.length + 1 ∧
        env' arrV = b ∧
        (∀ z, z ≠ idxV → z ≠ tmpV → env' z = env z) := by
    intro rem
    induction rem with
    | nil =>
      intro i arr env hsz hi_le hpref hae hle hie hsum _ _
      have hi : i = xs.length := by simp at hsum; omega
      have harr : arr = xs.toArray := by
        apply Array.ext
        · simp [hsz]
        · intro j hj1 hj2
          have := hpref j (by omega)
          simpa using this
      rw [harr]
      refine ⟨env, 1, .whileFalse ?_, by simp, hae, fun _ _ _ => rfl⟩
      simp [evalExpr, evalBinOp, hle, hie, hi, show xs.length < W by omega, hW]
    | cons a rem' ih =>
      intro i arr env hsz hi_le hpref hae hle hie hsum hdrop hvr
      have hi_lt : i < xs.length := by simp at hsum; omega
      have ha_eq : a = xs[i]'hi_lt := by
        have h1 : (a :: rem')[0] = (xs.drop i)[0]'(by rw [← hdrop]; simp) := by
          congr 1
        simpa using h1
      have hcond : evalExpr W env (.bin .less (.var idxV) (.var lenV)) = some 1 := by
        simp [evalExpr, evalBinOp, hle, hie, show i < W by omega,
          show xs.length < W by omega, hW, hi_lt]
      have haW : a < W := hvr a List.mem_cons_self
      let env1 := env.set tmpV a
      let arr' := arr.set i a (by omega)
      let env2 := env1.set idxV (i + 1)
      have hread : Exec procs W (.readIn tmpV)
          ⟨env, st.heap ++ [arr], (a :: rem') ++ rest, st.outStream⟩
          ⟨env1, st.heap ++ [arr], rem' ++ rest, st.outStream⟩ 1 :=
        .readIn _ rfl haW
      have hstore : Exec procs W (.store (.var arrV) (.var idxV) (.var tmpV))
          ⟨env1, st.heap ++ [arr], rem' ++ rest, st.outStream⟩
          ⟨env1, st.heap ++ [arr'], rem' ++ rest, st.outStream⟩ 1 := by
        have hset_eq : (st.heap ++ [arr]).set b arr' = st.heap ++ [arr'] := by
          simp [b]
        rw [← hset_eq]
        exact .store _
          (by simp [evalExpr, env1, Env.set_ne _ _ h_at, hae, show b < W from hheapW])
          (by simp [evalExpr, env1, Env.set_ne _ _ h_ti.symm, hie, show i < W by omega])
          (by simp [evalExpr, env1, haW])
          (by simp [b]) (by omega)
      have hinc : Exec procs W (.setVar idxV (.bin .add (.var idxV) (.lit 1)))
          ⟨env1, st.heap ++ [arr'], rem' ++ rest, st.outStream⟩
          ⟨env2, st.heap ++ [arr'], rem' ++ rest, st.outStream⟩ 1 := by
        refine .setVar _ ?_
        simp [evalExpr, evalBinOp, env1, Env.set_ne _ _ h_ti.symm, hie,
          show i < W by omega, hW, show i + 1 < W by omega]
      have hdrop' : rem' = xs.drop (i + 1) := by
        have h1 := List.drop_eq_getElem_cons hi_lt
        rw [← hdrop] at h1
        exact (List.cons.inj h1).2
      obtain ⟨env', k', hrec, hk', ha', hpres⟩ := ih (i + 1) arr' env2
        (by simp [arr', hsz]) (by omega)
        (fun j hj => by
          by_cases hji : j = i
          · subst hji; simp [arr', ha_eq]
          · have hne : i ≠ j := Ne.symm hji
            have hget : arr'[j]'(by simp [arr', hsz]; omega) = arr[j]'(by omega) := by
              dsimp only [arr']
              exact Array.getElem_set_ne (by omega) (by omega) hne
            rw [hget]
            exact hpref j (by omega))
        (by simp [env2, env1, Env.set_ne _ _ h_ai, Env.set_ne _ _ h_at, hae])
        (by simp [env2, env1, Env.set_ne _ _ h_il.symm, Env.set_ne _ _ h_tl.symm, hle])
        (by simp [env2])
        (by simp at hsum; omega) hdrop'
        (fun v hv => hvr v (List.mem_cons_of_mem _ hv))
      refine ⟨env', 1 + (1 + (1 + 1)) + k',
        .whileTrue hcond (by decide) (.seq hread (.seq hstore hinc)) hrec,
        by simp [hk']; omega, ha', fun z hz1 hz2 => ?_⟩
      rw [hpres z hz1 hz2]
      simp [env2, env1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]
  obtain ⟨env', k', hlp, hk', ha', hpres⟩ := hloop xs 0 (Array.replicate xs.length 0)
    ((st.env.set arrV b).set idxV 0)
    (by simp) (Nat.zero_le _) (fun _ hj => absurd hj (Nat.not_lt_zero _))
    (by simp [Env.set_ne _ _ h_ai])
    (by simp [Env.set_ne _ _ h_il.symm, Env.set_ne _ _ h_al.symm, hlen])
    (by simp) (by omega) (by simp) hvals
  refine ⟨env', (xs.length + 1) + (1 + k'), .seq halloc (.seq hzero hlp), by omega, ha',
    fun z hz1 hz2 hz3 => ?_⟩
  rw [hpres z hz2 hz3]
  simp [Env.set_ne _ _ hz2, Env.set_ne _ _ hz1]

/-- Write `arr[0..len-1]` to `outStream`. -/
def writeArray (arrV lenV idxV tmpV : Var) : Stmt :=
  .seq (.setVar idxV (.lit 0))
    (.whileLoop (.bin .less (.var idxV) (.var lenV))
      (.seq (.load tmpV (.var arrV) (.var idxV))
        (.seq (.writeOut (.var tmpV))
          (.setVar idxV (.bin .add (.var idxV) (.lit 1))))))

theorem writeArray_wf {arrV lenV idxV tmpV : Var} : (writeArray arrV lenV idxV tmpV).wfCalls [] := by
  simp [writeArray, Stmt.wfCalls]

theorem writeArray_exec {procs : List Proc} {W : ℕ} {arrV lenV idxV tmpV : Var}
    (h_ai : arrV ≠ idxV) (h_at : arrV ≠ tmpV)
    (h_il : idxV ≠ lenV) (h_tl : tmpV ≠ lenV) (h_ti : tmpV ≠ idxV)
    {xs : List ℕ} {b : ℕ} {st : State}
    (hW : 1 < W) (ha : st.env arrV = b) (hb : st.heap[b]? = some xs.toArray)
    (hbW : b < W) (hlen : st.env lenV = xs.length) (hlenW : xs.length + 1 < W)
    (hvals : ∀ v ∈ xs, v < W) :
    ∃ env' k,
      Exec procs W (writeArray arrV lenV idxV tmpV) st
        ⟨env', st.heap, st.inStream, st.outStream ++ xs⟩ k ∧
      k = 1 + 4 * xs.length + 1 ∧
      (∀ z, z ≠ idxV → z ≠ tmpV → env' z = st.env z) := by
  have hloop : ∀ (i : ℕ) (env : Env) (out : List ℕ),
      i ≤ xs.length → env arrV = b → env lenV = xs.length → env idxV = i →
      ∃ env' k,
        Exec procs W (.whileLoop (.bin .less (.var idxV) (.var lenV))
          (.seq (.load tmpV (.var arrV) (.var idxV))
            (.seq (.writeOut (.var tmpV))
              (.setVar idxV (.bin .add (.var idxV) (.lit 1))))))
          ⟨env, st.heap, st.inStream, out⟩
          ⟨env', st.heap, st.inStream, out ++ xs.drop i⟩ k ∧
        k = 4 * (xs.length - i) + 1 ∧
        (∀ z, z ≠ idxV → z ≠ tmpV → env' z = env z) := by
    intro i
    induction hrem : xs.length - i generalizing i with
    | zero =>
      intro env out hi hae hle hie
      have hi' : i = xs.length := by omega
      have hdrop : xs.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
      rw [hdrop, List.append_nil]
      refine ⟨env, 1, .whileFalse ?_, by simp, fun _ _ _ => rfl⟩
      simp [evalExpr, evalBinOp, hle, hie, hi', show xs.length < W by omega, hW]
    | succ d ih =>
      intro env out hi hae hle hie
      have hi_lt : i < xs.length := by omega
      have hcond : evalExpr W env (.bin .less (.var idxV) (.var lenV)) = some 1 := by
        simp [evalExpr, evalBinOp, hle, hie, show i < W by omega,
          show xs.length < W by omega, hW, hi_lt]
      have hvW : xs[i]'hi_lt < W := hvals _ (List.getElem_mem hi_lt)
      let env1 := env.set tmpV (xs[i]'hi_lt)
      let env2 := env1.set idxV (i + 1)
      have hload : Exec procs W (.load tmpV (.var arrV) (.var idxV))
          ⟨env, st.heap, st.inStream, out⟩
          ⟨env1, st.heap, st.inStream, out⟩ 1 := by
        have h := Exec.load (procs := procs) (W := W) (dst := tmpV) (blkE := .var arrV)
          (idxE := .var idxV) (b := b) (idx := i) (a := xs.toArray)
          ⟨env, st.heap, st.inStream, out⟩
          (by simp [evalExpr, hae, hbW])
          (by simp [evalExpr, hie, show i < W by omega]) hb
          (by simpa using hi_lt) (by simpa using hvW)
        simpa [env1] using h
      have hwr : Exec procs W (.writeOut (.var tmpV))
          ⟨env1, st.heap, st.inStream, out⟩
          ⟨env1, st.heap, st.inStream, out ++ [xs[i]'hi_lt]⟩ 1 :=
        .writeOut _ (by simp [evalExpr, env1, hvW])
      have hinc : Exec procs W (.setVar idxV (.bin .add (.var idxV) (.lit 1)))
          ⟨env1, st.heap, st.inStream, out ++ [xs[i]'hi_lt]⟩
          ⟨env2, st.heap, st.inStream, out ++ [xs[i]'hi_lt]⟩ 1 := by
        refine .setVar _ ?_
        simp [evalExpr, evalBinOp, env1, Env.set_ne _ _ h_ti.symm, hie,
          show i < W by omega, hW, show i + 1 < W by omega]
      obtain ⟨env', k', hrec, hk', hpres⟩ := ih (i + 1) (by omega) env2 (out ++ [xs[i]'hi_lt])
        (by omega)
        (by simp [env2, env1, Env.set_ne _ _ h_ai, Env.set_ne _ _ h_at, hae])
        (by simp [env2, env1, Env.set_ne _ _ h_il.symm, Env.set_ne _ _ h_tl.symm, hle])
        (by simp [env2])
      have hdrop : out ++ [xs[i]'hi_lt] ++ xs.drop (i + 1) = out ++ xs.drop i := by
        rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hi_lt]
      rw [hdrop] at hrec
      refine ⟨env', 1 + (1 + (1 + 1)) + k',
        .whileTrue hcond (by decide) (.seq hload (.seq hwr hinc)) hrec,
        by omega, fun z hz1 hz2 => ?_⟩
      rw [hpres z hz1 hz2]
      simp [env2, env1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]
  have hinit : Exec procs W (.setVar idxV (.lit 0)) st
      ⟨st.env.set idxV 0, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  obtain ⟨env', k', hlp, hk', hpres⟩ := hloop 0 (st.env.set idxV 0) st.outStream
    (Nat.zero_le _) (by simp [Env.set_ne _ _ h_ai, ha])
    (by simp [Env.set_ne _ _ h_il.symm, hlen]) (by simp)
  simp only [List.drop_zero, Nat.sub_zero] at hlp hk'
  refine ⟨env', 1 + k', .seq hinit hlp, by omega, fun z hz1 hz2 => ?_⟩
  rw [hpres z hz1 hz2, Env.set_ne _ _ hz1]

/-- Compute `Nat.log 2 x` (for any `x : ℕ`; returns `0` for `x ≤ 1`) in `O(log x + 1)` steps.
Loops `cur := x; res := 0; while 1 < cur { cur := cur / 2; res := res + 1 }`. -/
def computeLog2 (xV resV curV : Var) : Stmt :=
  .seq (.setVar curV (.var xV))
    (.seq (.setVar resV (.lit 0))
      (.whileLoop (.bin .less (.lit 1) (.var curV))
        (.seq (.setVar curV (.bin .div (.var curV) (.lit 2)))
          (.setVar resV (.bin .add (.var resV) (.lit 1))))))

theorem computeLog2_wf {xV resV curV : Var} : (computeLog2 xV resV curV).wfCalls [] := by
  simp [computeLog2, Stmt.wfCalls]

theorem computeLog2_exec {procs : List Proc} {W : ℕ} {xV resV curV : Var}
    (h_rc : resV ≠ curV)
    {x : ℕ} {st : State}
    (hW : 2 < W) (hx : st.env xV = x) (hxW : x < W) (hlogW : Nat.log 2 x + 1 < W) :
    ∃ env' k,
      Exec procs W (computeLog2 xV resV curV) st ⟨env', st.heap, st.inStream, st.outStream⟩ k ∧
      k = 2 + 3 * Nat.log 2 x + 1 ∧
      env' resV = Nat.log 2 x ∧
      (∀ z, z ≠ resV → z ≠ curV → env' z = st.env z) := by
  have hloop : ∀ (c r : ℕ) (env : Env),
      c < W → r + Nat.log 2 c + 1 < W → env curV = c → env resV = r →
      ∃ env' k,
        Exec procs W (.whileLoop (.bin .less (.lit 1) (.var curV))
          (.seq (.setVar curV (.bin .div (.var curV) (.lit 2)))
            (.setVar resV (.bin .add (.var resV) (.lit 1)))))
          ⟨env, st.heap, st.inStream, st.outStream⟩
          ⟨env', st.heap, st.inStream, st.outStream⟩ k ∧
        k = 3 * Nat.log 2 c + 1 ∧
        env' resV = r + Nat.log 2 c ∧
        (∀ z, z ≠ resV → z ≠ curV → env' z = env z) := by
    intro c
    induction c using Nat.strong_induction_on with
    | h c ih =>
      intro r env hcW hrW hce hre
      by_cases h1 : 1 < c
      · have hlog_eq : Nat.log 2 c = Nat.log 2 (c / 2) + 1 := by
          rw [Nat.log_of_one_lt_of_le (by decide) (by omega)]
        have hcond : evalExpr W env (.bin .less (.lit 1) (.var curV)) = some 1 := by
          simp [evalExpr, evalBinOp, hce, hcW, show 1 < W by omega, h1]
        let env1 := env.set curV (c / 2)
        let env2 := env1.set resV (r + 1)
        have hdiv : Exec procs W (.setVar curV (.bin .div (.var curV) (.lit 2)))
            ⟨env, st.heap, st.inStream, st.outStream⟩
            ⟨env1, st.heap, st.inStream, st.outStream⟩ 1 := by
          refine .setVar _ ?_
          simp [evalExpr, evalBinOp, hce, hcW, hW]
        have hinc : Exec procs W (.setVar resV (.bin .add (.var resV) (.lit 1)))
            ⟨env1, st.heap, st.inStream, st.outStream⟩
            ⟨env2, st.heap, st.inStream, st.outStream⟩ 1 := by
          refine .setVar _ ?_
          simp [evalExpr, evalBinOp, env1, Env.set_ne _ _ h_rc, hre,
            show r < W by omega, show 1 < W by omega, show r + 1 < W by omega]
        obtain ⟨env', k', hrec, hk', hres', hpres⟩ := ih (c / 2) (Nat.div_lt_self (by omega) (by decide))
          (r + 1) env2 (lt_of_le_of_lt (Nat.div_le_self _ _) hcW) (by omega)
          (by simp [env2, env1, Env.set_ne _ _ h_rc.symm]) (by simp [env2])
        refine ⟨env', 1 + (1 + 1) + k', .whileTrue hcond (by decide) (.seq hdiv hinc) hrec,
          by omega, by omega, fun z hz1 hz2 => ?_⟩
        rw [hpres z hz1 hz2]
        simp [env2, env1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]
      · have hlog0 : Nat.log 2 c = 0 := Nat.log_eq_zero_iff.mpr (.inl (by omega))
        refine ⟨env, 1, .whileFalse ?_, by simp [hlog0], by simp [hlog0, hre], fun _ _ _ => rfl⟩
        simp [evalExpr, evalBinOp, hce, hcW, show 1 < W by omega, h1]
  have h1 : Exec procs W (.setVar curV (.var xV)) st
      ⟨st.env.set curV x, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, hx, hxW])
  have h2 : Exec procs W (.setVar resV (.lit 0))
      ⟨st.env.set curV x, st.heap, st.inStream, st.outStream⟩
      ⟨(st.env.set curV x).set resV 0, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  obtain ⟨env', k', hlp, hk', hres', hpres⟩ := hloop x 0 ((st.env.set curV x).set resV 0)
    hxW (by omega) (by simp [Env.set_ne _ _ h_rc.symm]) (by simp)
  refine ⟨env', 1 + (1 + k'), .seq h1 (.seq h2 hlp), by omega, by omega, fun z hz1 hz2 => ?_⟩
  rw [hpres z hz1 hz2]
  simp [Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]

/-- Compute `Nat.clog 2 x` in `O(log x + 1)` steps:
`if x ≤ 1 then 0 else Nat.log 2 (x - 1) + 1`. -/
def computeClog2 (xV resV curV : Var) : Stmt :=
  .ifThenElse (.bin .le (.var xV) (.lit 1))
    (.setVar resV (.lit 0))
    (.seq (.setVar curV (.bin .sub (.var xV) (.lit 1)))
      (.seq (computeLog2 curV resV curV)
        (.setVar resV (.bin .add (.var resV) (.lit 1)))))

/-- Alternative clean `computeClog2` with a distinct `tmpV` so `computeLog2_exec` applies directly. -/
def computeClog2' (xV resV curV tmpV : Var) : Stmt :=
  .ifThenElse (.bin .le (.var xV) (.lit 1))
    (.setVar resV (.lit 0))
    (.seq (.setVar tmpV (.bin .sub (.var xV) (.lit 1)))
      (.seq (computeLog2 tmpV resV curV)
        (.setVar resV (.bin .add (.var resV) (.lit 1)))))

theorem computeClog2'_wf {xV resV curV tmpV : Var} :
    (computeClog2' xV resV curV tmpV).wfCalls [] := by
  simp [computeClog2', computeLog2_wf, Stmt.wfCalls]

theorem clog2_eq_log2_pred {x : ℕ} (hx : 1 < x) :
    Nat.clog 2 x = Nat.log 2 (x - 1) + 1 := by
  have h1 : 0 < x - 1 := by omega
  have hlt : 2 ^ Nat.log 2 (x - 1) ≤ x - 1 := Nat.pow_log_le_self 2 (by omega)
  have hgt : x - 1 < 2 ^ (Nat.log 2 (x - 1) + 1) := Nat.lt_pow_succ_log_self (by decide) (x - 1)
  apply le_antisymm
  · exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr (by omega)
  · by_contra hcontra
    push Not at hcontra
    have hle : Nat.clog 2 x ≤ Nat.log 2 (x - 1) := by omega
    have hpow : x ≤ 2 ^ Nat.log 2 (x - 1) :=
      (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hle
    omega

theorem computeClog2'_exec {procs : List Proc} {W : ℕ} {xV resV curV tmpV : Var}
    (h_rc : resV ≠ curV) (h_rt : resV ≠ tmpV) (h_ct : curV ≠ tmpV)
    {x : ℕ} {st : State}
    (hW : 2 < W) (hx : st.env xV = x) (hxW : x < W) (hclogW : Nat.clog 2 x + 2 < W) :
    ∃ env' k,
      Exec procs W (computeClog2' xV resV curV tmpV) st
        ⟨env', st.heap, st.inStream, st.outStream⟩ k ∧
      k ≤ 3 * Nat.clog 2 x + 6 ∧
      env' resV = Nat.clog 2 x ∧
      (∀ z, z ≠ resV → z ≠ curV → z ≠ tmpV → env' z = st.env z) := by
  by_cases h1 : x ≤ 1
  · have hc0 : Nat.clog 2 x = 0 := Nat.clog_of_right_le_one h1 2
    have hcond : evalExpr W st.env (.bin .le (.var xV) (.lit 1)) = some 1 := by
      simp [evalExpr, evalBinOp, hx, hxW, show 1 < W by omega, h1]
    have hset : Exec procs W (.setVar resV (.lit 0)) st
        ⟨st.env.set resV 0, st.heap, st.inStream, st.outStream⟩ 1 :=
      .setVar _ (by simp [evalExpr, show 0 < W by omega])
    refine ⟨st.env.set resV 0, 2, .ifTrue hcond (by decide) hset, by omega, by simp [hc0],
      fun z hz1 _ _ => Env.set_ne _ _ hz1⟩
  · have hx1 : 1 < x := by omega
    have hc_eq : Nat.clog 2 x = Nat.log 2 (x - 1) + 1 := clog2_eq_log2_pred hx1
    have hcond : evalExpr W st.env (.bin .le (.var xV) (.lit 1)) = some 0 := by
      simp [evalExpr, evalBinOp, hx, hxW, show 1 < W by omega, h1]
    let env1 := st.env.set tmpV (x - 1)
    have hsub : Exec procs W (.setVar tmpV (.bin .sub (.var xV) (.lit 1))) st
        ⟨env1, st.heap, st.inStream, st.outStream⟩ 1 := by
      refine .setVar _ ?_
      simp [evalExpr, evalBinOp, hx, hxW, show 1 < W by omega, show 1 ≤ x by omega]
    obtain ⟨env2, k2, hlog, hk2, hres2, hpres2⟩ := computeLog2_exec (procs := procs) (W := W)
      (xV := tmpV) (resV := resV) (curV := curV)
      h_rc (x := x - 1) (st := ⟨env1, st.heap, st.inStream, st.outStream⟩)
      hW (by simp [env1]) (by omega) (by omega)
    let env3 := env2.set resV (Nat.log 2 (x - 1) + 1)
    have hadd : Exec procs W (.setVar resV (.bin .add (.var resV) (.lit 1)))
        ⟨env2, st.heap, st.inStream, st.outStream⟩
        ⟨env3, st.heap, st.inStream, st.outStream⟩ 1 := by
      refine .setVar _ ?_
      simp [evalExpr, evalBinOp, hres2, show Nat.log 2 (x - 1) < W by omega,
        show 1 < W by omega, show Nat.log 2 (x - 1) + 1 < W by omega]
    refine ⟨env3, 1 + (k2 + 1) + 1, .ifFalse hcond (.seq hsub (.seq hlog hadd)),
      by omega, by simp [env3, hc_eq], fun z hz1 hz2 hz3 => ?_⟩
    simp only [env3, Env.set_ne _ _ hz1]
    rw [hpres2 z hz1 hz2]
    simp [env1, Env.set_ne _ _ hz3]

/-- Compute `base ^ e` (`e` is a compile-time constant `ℕ`) in `O(e + 1)` steps. -/
def computePowConst (baseV resV : Var) : ℕ → Stmt
  | 0 => .setVar resV (.lit 1)
  | e + 1 => .seq (computePowConst baseV resV e) (.setVar resV (.bin .mul (.var resV) (.var baseV)))

theorem computePowConst_wf {baseV resV : Var} (e : ℕ) : (computePowConst baseV resV e).wfCalls [] := by
  induction e with
  | zero => simp [computePowConst, Stmt.wfCalls]
  | succ e ih => simp [computePowConst, Stmt.wfCalls, ih]

theorem computePowConst_exec {procs : List Proc} {W : ℕ} {baseV resV : Var} (h_rb : resV ≠ baseV) (e : ℕ)
    {b : ℕ} {st : State}
    (hW : 1 < W) (hb : st.env baseV = b) (hbW : b < W) (hpowW : b ^ e < W) :
    ∃ env' k,
      Exec procs W (computePowConst baseV resV e) st
        ⟨env', st.heap, st.inStream, st.outStream⟩ k ∧
      k = e + 1 ∧
      env' resV = b ^ e ∧
      (∀ z, z ≠ resV → env' z = st.env z) := by
  induction e with
  | zero =>
    refine ⟨st.env.set resV 1, 1, .setVar _ (by simp [evalExpr, hW]), rfl, by simp,
      fun z hz => Env.set_ne _ _ hz⟩
  | succ e ih =>
    have hpow_le : b ^ e < W := by
      cases b with
      | zero =>
        cases e <;> simp [hW, show 0 < W by omega]
      | succ b' =>
        exact lt_of_le_of_lt (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ e)) hpowW
    obtain ⟨env1, k1, h1, hk1, hres1, hpres1⟩ := ih hpow_le
    let env2 := env1.set resV (b ^ e * b)
    have hmul : Exec procs W (.setVar resV (.bin .mul (.var resV) (.var baseV)))
        ⟨env1, st.heap, st.inStream, st.outStream⟩
        ⟨env2, st.heap, st.inStream, st.outStream⟩ 1 := by
      refine .setVar _ ?_
      have hbe : env1 baseV = b := by rw [hpres1 _ h_rb.symm, hb]
      simp [evalExpr, evalBinOp, hres1, hbe, hpow_le, hbW,
        show b ^ e * b < W by rwa [← pow_succ]]
    refine ⟨env2, k1 + 1, .seq h1 hmul, by omega, by simp [env2, pow_succ], fun z hz => ?_⟩
    simp only [env2, Env.set_ne _ _ hz]
    exact hpres1 z hz

/-- Write a `Set (Fin n)` encoded from a boolean mark array `mark[0..n-1]` (0 = absent, nonzero = present)
as `count` followed by all indices `i` with `mark[i] ≠ 0` in increasing order `0..n-1`. -/
def writeMarkSet (markV nV cntV idxV tmpV : Var) : Stmt :=
  .seq (.setVar cntV (.lit 0))
    (.seq (.setVar idxV (.lit 0))
      (.seq (.whileLoop (.bin .less (.var idxV) (.var nV))
        (.seq (.load tmpV (.var markV) (.var idxV))
          (.seq (.ifThenElse (.bin .ne (.var tmpV) (.lit 0))
            (.setVar cntV (.bin .add (.var cntV) (.lit 1))) .skip)
            (.setVar idxV (.bin .add (.var idxV) (.lit 1))))))
        (.seq (.writeOut (.var cntV))
          (.seq (.setVar idxV (.lit 0))
            (.whileLoop (.bin .less (.var idxV) (.var nV))
              (.seq (.load tmpV (.var markV) (.var idxV))
                (.seq (.ifThenElse (.bin .ne (.var tmpV) (.lit 0))
                  (.writeOut (.var idxV)) .skip)
                  (.setVar idxV (.bin .add (.var idxV) (.lit 1))))))))))

theorem writeMarkSet_wf {markV nV cntV idxV tmpV : Var} :
    (writeMarkSet markV nV cntV idxV tmpV).wfCalls [] := by
  simp [writeMarkSet, Stmt.wfCalls]

theorem writeMarkSet_exec {procs : List Proc} {W : ℕ} {markV nV cntV idxV tmpV : Var}
    (h_mn : markV ≠ nV) (h_mc : markV ≠ cntV) (h_mi : markV ≠ idxV) (h_mt : markV ≠ tmpV)
    (h_nc : nV ≠ cntV) (h_ni : nV ≠ idxV) (h_nt : nV ≠ tmpV)
    (h_ci : cntV ≠ idxV) (h_ct : cntV ≠ tmpV) (h_it : idxV ≠ tmpV)
    {n b : ℕ} {marks : List ℕ} {st : State}
    (hW : 1 < W) (hm : st.env markV = b) (hb : st.heap[b]? = some marks.toArray)
    (hbW : b < W) (hn : st.env nV = n) (hlen : marks.length = n)
    (hnW : n + 1 < W) (hvals : ∀ v ∈ marks, v < W) :
    let P : Fin n → Bool := fun v => decide (marks[v.val]'(by omega) ≠ 0)
    ∃ env' k,
      Exec procs W (writeMarkSet markV nV cntV idxV tmpV) st
        ⟨env', st.heap, st.inStream,
          st.outStream ++ Code.encode (Value := ℕ) ({v : Fin n | P v = true} : Set (Fin n))⟩ k ∧
      k = 10 * n + 6 ∧
      (∀ z, z ≠ cntV → z ≠ idxV → z ≠ tmpV → env' z = st.env z) := by
  intro P
  let pred : ℕ → Bool := fun i => if h : i < n then P ⟨i, h⟩ else false
  let filtered := (List.range n).filter pred
  have hcode : Code.encode (Value := ℕ) ({v : Fin n | P v = true} : Set (Fin n)) =
      filtered.length :: filtered := code_set_fin_of_bool P
  rw [hcode]
  -- Pass 1: count nonzeros
  have hpass1 : ∀ (i c : ℕ) (env : Env),
      i ≤ n → c = ((List.range i).filter pred).length →
      env markV = b → env nV = n → env cntV = c → env idxV = i →
      ∃ env' k,
        Exec procs W (.whileLoop (.bin .less (.var idxV) (.var nV))
          (.seq (.load tmpV (.var markV) (.var idxV))
            (.seq (.ifThenElse (.bin .ne (.var tmpV) (.lit 0))
              (.setVar cntV (.bin .add (.var cntV) (.lit 1))) .skip)
              (.setVar idxV (.bin .add (.var idxV) (.lit 1))))))
          ⟨env, st.heap, st.inStream, st.outStream⟩
          ⟨env', st.heap, st.inStream, st.outStream⟩ k ∧
        k = 5 * (n - i) + 1 ∧
        env' cntV = filtered.length ∧
        (∀ z, z ≠ cntV → z ≠ idxV → z ≠ tmpV → env' z = env z) := by
    intro i
    induction hrem : n - i generalizing i with
    | zero =>
      intro c env hi hc hme hne hce hie
      have hi' : i = n := by omega
      refine ⟨env, 1, .whileFalse ?_, by simp, by rw [hi'] at hc; simp [hce, hc, filtered],
        fun _ _ _ _ => rfl⟩
      simp [evalExpr, evalBinOp, hne, hie, hi', show n < W by omega, hW]
    | succ d ih =>
      intro c env hi hc hme hne hce hie
      have hi_lt : i < n := by omega
      have hc_le : c ≤ i := by
        rw [hc]
        exact (List.length_filter_le _ _).trans (by simp)
      have hcond : evalExpr W env (.bin .less (.var idxV) (.var nV)) = some 1 := by
        simp [evalExpr, evalBinOp, hne, hie, show i < W by omega, show n < W by omega, hW, hi_lt]
      have hmv : marks[i]'(by omega) < W := hvals _ (List.getElem_mem (by omega))
      let env1 := env.set tmpV (marks[i]'(by omega))
      have hload : Exec procs W (.load tmpV (.var markV) (.var idxV))
          ⟨env, st.heap, st.inStream, st.outStream⟩
          ⟨env1, st.heap, st.inStream, st.outStream⟩ 1 := by
        have h := Exec.load (procs := procs) (W := W) (dst := tmpV) (blkE := .var markV)
          (idxE := .var idxV) (b := b) (idx := i) (a := marks.toArray)
          ⟨env, st.heap, st.inStream, st.outStream⟩
          (by simp [evalExpr, hme, hbW])
          (by simp [evalExpr, hie, show i < W by omega]) hb
          (by simpa [hlen] using hi_lt) (by simpa using hmv)
        simpa [env1] using h
      have hrange : (List.range (i + 1)).filter pred =
          (List.range i).filter pred ++ if pred i then [i] else [] := by
        rw [List.range_succ, List.filter_append]
        simp only [List.filter]
        cases pred i <;> rfl
      by_cases hnz : marks[i]'(by omega) ≠ 0
      · have hpi : pred i = true := by simp [pred, hi_lt, P, hnz]
        let env2 := env1.set cntV (c + 1)
        let env3 := env2.set idxV (i + 1)
        have hif : Exec procs W (.ifThenElse (.bin .ne (.var tmpV) (.lit 0))
            (.setVar cntV (.bin .add (.var cntV) (.lit 1))) .skip)
            ⟨env1, st.heap, st.inStream, st.outStream⟩
            ⟨env2, st.heap, st.inStream, st.outStream⟩ 2 := by
          refine .ifTrue (v := 1) ?_ (by decide) (.setVar _ ?_)
          · simp [evalExpr, evalBinOp, env1, hmv, show 0 < W by omega, hW, hnz]
          · simp [evalExpr, evalBinOp, env1, Env.set_ne _ _ h_ct, hce,
              show c < W by omega, hW, show c + 1 < W by omega]
        have hinc : Exec procs W (.setVar idxV (.bin .add (.var idxV) (.lit 1)))
            ⟨env2, st.heap, st.inStream, st.outStream⟩
            ⟨env3, st.heap, st.inStream, st.outStream⟩ 1 := by
          refine .setVar _ ?_
          simp [evalExpr, evalBinOp, env2, env1, Env.set_ne _ _ h_ci.symm,
            Env.set_ne _ _ h_it, hie, show i < W by omega, hW, show i + 1 < W by omega]
        obtain ⟨env', k', hrec, hk', hcnt', hpres⟩ := ih (i + 1) (by omega) (c + 1) env3 (by omega)
          (by rw [hrange, hpi]; simp [hc])
          (by simp [env3, env2, env1, Env.set_ne _ _ h_mi, Env.set_ne _ _ h_mc, Env.set_ne _ _ h_mt, hme])
          (by simp [env3, env2, env1, Env.set_ne _ _ h_ni, Env.set_ne _ _ h_nc, Env.set_ne _ _ h_nt, hne])
          (by simp [env3, env2, Env.set_ne _ _ h_ci])
          (by simp [env3])
        refine ⟨env', 1 + (1 + (2 + 1)) + k', .whileTrue hcond (by decide) (.seq hload (.seq hif hinc)) hrec,
          by omega, hcnt', fun z hz1 hz2 hz3 => ?_⟩
        rw [hpres z hz1 hz2 hz3]
        simp [env3, env2, env1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2, Env.set_ne _ _ hz3]
      · have hpi : pred i = false := by simp [pred, hi_lt, P]; omega
        let env3 := env1.set idxV (i + 1)
        have hif : Exec procs W (.ifThenElse (.bin .ne (.var tmpV) (.lit 0))
            (.setVar cntV (.bin .add (.var cntV) (.lit 1))) .skip)
            ⟨env1, st.heap, st.inStream, st.outStream⟩
            ⟨env1, st.heap, st.inStream, st.outStream⟩ 2 := by
          refine .ifFalse ?_ (.skip _)
          simp [evalExpr, evalBinOp, env1, hmv, show 0 < W by omega, hW, hnz]
        have hinc : Exec procs W (.setVar idxV (.bin .add (.var idxV) (.lit 1)))
            ⟨env1, st.heap, st.inStream, st.outStream⟩
            ⟨env3, st.heap, st.inStream, st.outStream⟩ 1 := by
          refine .setVar _ ?_
          simp [evalExpr, evalBinOp, env1, Env.set_ne _ _ h_it, hie,
            show i < W by omega, hW, show i + 1 < W by omega]
        obtain ⟨env', k', hrec, hk', hcnt', hpres⟩ := ih (i + 1) (by omega) c env3 (by omega)
          (by rw [hrange, hpi]; simp [hc])
          (by simp [env3, env1, Env.set_ne _ _ h_mi, Env.set_ne _ _ h_mt, hme])
          (by simp [env3, env1, Env.set_ne _ _ h_ni, Env.set_ne _ _ h_nt, hne])
          (by simp [env3, env1, Env.set_ne _ _ h_ci, Env.set_ne _ _ h_ct, hce])
          (by simp [env3])
        refine ⟨env', 1 + (1 + (2 + 1)) + k', .whileTrue hcond (by decide) (.seq hload (.seq hif hinc)) hrec,
          by omega, hcnt', fun z hz1 hz2 hz3 => ?_⟩
        rw [hpres z hz1 hz2 hz3]
        simp [env3, env1, Env.set_ne _ _ hz2, Env.set_ne _ _ hz3]
  -- Pass 2: emit matching indices
  have hpass2 : ∀ (i : ℕ) (env : Env) (out : List ℕ),
      i ≤ n → env markV = b → env nV = n → env idxV = i →
      ∃ env' k,
        Exec procs W (.whileLoop (.bin .less (.var idxV) (.var nV))
          (.seq (.load tmpV (.var markV) (.var idxV))
            (.seq (.ifThenElse (.bin .ne (.var tmpV) (.lit 0))
              (.writeOut (.var idxV)) .skip)
              (.setVar idxV (.bin .add (.var idxV) (.lit 1))))))
          ⟨env, st.heap, st.inStream, out⟩
          ⟨env', st.heap, st.inStream, out ++ ((List.range n).drop i).filter pred⟩ k ∧
        k = 5 * (n - i) + 1 ∧
        (∀ z, z ≠ idxV → z ≠ tmpV → env' z = env z) := by
    intro i
    induction hrem : n - i generalizing i with
    | zero =>
      intro env out hi hme hne hie
      have hi' : i = n := by omega
      have hd : ((List.range n).drop i).filter pred = [] := by
        rw [hi', List.drop_eq_nil_of_le (by simp)]; rfl
      rw [hd, List.append_nil]
      refine ⟨env, 1, .whileFalse ?_, by simp, fun _ _ _ => rfl⟩
      simp [evalExpr, evalBinOp, hne, hie, hi', show n < W by omega, hW]
    | succ d ih =>
      intro env out hi hme hne hie
      have hi_lt : i < n := by omega
      have hcond : evalExpr W env (.bin .less (.var idxV) (.var nV)) = some 1 := by
        simp [evalExpr, evalBinOp, hne, hie, show i < W by omega, show n < W by omega, hW, hi_lt]
      have hmv : marks[i]'(by omega) < W := hvals _ (List.getElem_mem (by omega))
      let env1 := env.set tmpV (marks[i]'(by omega))
      let env2 := env1.set idxV (i + 1)
      have hload : Exec procs W (.load tmpV (.var markV) (.var idxV))
          ⟨env, st.heap, st.inStream, out⟩
          ⟨env1, st.heap, st.inStream, out⟩ 1 := by
        have h := Exec.load (procs := procs) (W := W) (dst := tmpV) (blkE := .var markV)
          (idxE := .var idxV) (b := b) (idx := i) (a := marks.toArray)
          ⟨env, st.heap, st.inStream, out⟩
          (by simp [evalExpr, hme, hbW])
          (by simp [evalExpr, hie, show i < W by omega]) hb
          (by simpa [hlen] using hi_lt) (by simpa using hmv)
        simpa [env1] using h
      have hdrop_eq : (List.range n).drop i = i :: (List.range n).drop (i + 1) := by
        have := List.drop_eq_getElem_cons (l := List.range n) (i := i) (by simp [hi_lt])
        simpa using this
      by_cases hnz : marks[i]'(by omega) ≠ 0
      · have hpi : pred i = true := by simp [pred, hi_lt, P, hnz]
        have hif : Exec procs W (.ifThenElse (.bin .ne (.var tmpV) (.lit 0))
            (.writeOut (.var idxV)) .skip)
            ⟨env1, st.heap, st.inStream, out⟩
            ⟨env1, st.heap, st.inStream, out ++ [i]⟩ 2 := by
          refine .ifTrue (v := 1) ?_ (by decide) (.writeOut _ ?_)
          · simp [evalExpr, evalBinOp, env1, hmv, show 0 < W by omega, hW, hnz]
          · simp [evalExpr, env1, Env.set_ne _ _ h_it, hie, show i < W by omega]
        have hinc : Exec procs W (.setVar idxV (.bin .add (.var idxV) (.lit 1)))
            ⟨env1, st.heap, st.inStream, out ++ [i]⟩
            ⟨env2, st.heap, st.inStream, out ++ [i]⟩ 1 := by
          refine .setVar _ ?_
          simp [evalExpr, evalBinOp, env1, Env.set_ne _ _ h_it, hie,
            show i < W by omega, hW, show i + 1 < W by omega]
        obtain ⟨env', k', hrec, hk', hpres⟩ := ih (i + 1) (by omega) env2 (out ++ [i]) (by omega)
          (by simp [env2, env1, Env.set_ne _ _ h_mi, Env.set_ne _ _ h_mt, hme])
          (by simp [env2, env1, Env.set_ne _ _ h_ni, Env.set_ne _ _ h_nt, hne])
          (by simp [env2])
        have hout : out ++ [i] ++ ((List.range n).drop (i + 1)).filter pred =
            out ++ ((List.range n).drop i).filter pred := by
          rw [hdrop_eq, List.filter_cons, hpi]; simp
        rw [hout] at hrec
        refine ⟨env', 1 + (1 + (2 + 1)) + k', .whileTrue hcond (by decide) (.seq hload (.seq hif hinc)) hrec,
          by omega, fun z hz1 hz2 => ?_⟩
        rw [hpres z hz1 hz2]
        simp [env2, env1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]
      · have hpi : pred i = false := by simp [pred, hi_lt, P]; omega
        have hif : Exec procs W (.ifThenElse (.bin .ne (.var tmpV) (.lit 0))
            (.writeOut (.var idxV)) .skip)
            ⟨env1, st.heap, st.inStream, out⟩
            ⟨env1, st.heap, st.inStream, out⟩ 2 := by
          refine .ifFalse ?_ (.skip _)
          simp [evalExpr, evalBinOp, env1, hmv, show 0 < W by omega, hW, hnz]
        have hinc : Exec procs W (.setVar idxV (.bin .add (.var idxV) (.lit 1)))
            ⟨env1, st.heap, st.inStream, out⟩
            ⟨env2, st.heap, st.inStream, out⟩ 1 := by
          refine .setVar _ ?_
          simp [evalExpr, evalBinOp, env1, Env.set_ne _ _ h_it, hie,
            show i < W by omega, hW, show i + 1 < W by omega]
        obtain ⟨env', k', hrec, hk', hpres⟩ := ih (i + 1) (by omega) env2 out (by omega)
          (by simp [env2, env1, Env.set_ne _ _ h_mi, Env.set_ne _ _ h_mt, hme])
          (by simp [env2, env1, Env.set_ne _ _ h_ni, Env.set_ne _ _ h_nt, hne])
          (by simp [env2])
        have hout : out ++ ((List.range n).drop (i + 1)).filter pred =
            out ++ ((List.range n).drop i).filter pred := by
          rw [hdrop_eq, List.filter_cons, hpi]; simp
        rw [hout] at hrec
        refine ⟨env', 1 + (1 + (2 + 1)) + k', .whileTrue hcond (by decide) (.seq hload (.seq hif hinc)) hrec,
          by omega, fun z hz1 hz2 => ?_⟩
        rw [hpres z hz1 hz2]
        simp [env2, env1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]
  have hs1 : Exec procs W (.setVar cntV (.lit 0)) st
      ⟨st.env.set cntV 0, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  have hs2 : Exec procs W (.setVar idxV (.lit 0))
      ⟨st.env.set cntV 0, st.heap, st.inStream, st.outStream⟩
      ⟨(st.env.set cntV 0).set idxV 0, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  obtain ⟨env1, k1, hp1, hk1, hcnt1, hpres1⟩ := hpass1 0 0 ((st.env.set cntV 0).set idxV 0)
    (Nat.zero_le _) (by simp)
    (by simp [Env.set_ne _ _ h_mi, Env.set_ne _ _ h_mc, hm])
    (by simp [Env.set_ne _ _ h_ni, Env.set_ne _ _ h_nc, hn])
    (by simp [Env.set_ne _ _ h_ci]) (by simp)
  have hflen : filtered.length ≤ n := (List.length_filter_le _ _).trans (by simp)
  have hwr : Exec procs W (.writeOut (.var cntV))
      ⟨env1, st.heap, st.inStream, st.outStream⟩
      ⟨env1, st.heap, st.inStream, st.outStream ++ [filtered.length]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hcnt1, show filtered.length < W by omega])
  have hs3 : Exec procs W (.setVar idxV (.lit 0))
      ⟨env1, st.heap, st.inStream, st.outStream ++ [filtered.length]⟩
      ⟨env1.set idxV 0, st.heap, st.inStream, st.outStream ++ [filtered.length]⟩ 1 :=
    .setVar _ (by simp [evalExpr, show 0 < W by omega])
  obtain ⟨env2, k2, hp2, hk2, hpres2⟩ := hpass2 0 (env1.set idxV 0) (st.outStream ++ [filtered.length])
    (Nat.zero_le _)
    (by simp [Env.set_ne _ _ h_mi, hpres1 markV h_mc h_mi h_mt, Env.set_ne _ _ h_mc, hm])
    (by simp [Env.set_ne _ _ h_ni, hpres1 nV h_nc h_ni h_nt, Env.set_ne _ _ h_nc, hn])
    (by simp)
  simp only [List.drop_zero, Nat.sub_zero, List.append_assoc, List.cons_append, List.nil_append] at hp1 hp2 hk1 hk2
  refine ⟨env2, 1 + (1 + (k1 + (1 + (1 + k2)))),
    .seq hs1 (.seq hs2 (.seq hp1 (.seq hwr (.seq hs3 hp2)))), by omega, fun z hz1 hz2 hz3 => ?_⟩
  rw [hpres2 z hz2 hz3, Env.set_ne _ _ hz2, hpres1 z hz1 hz2 hz3]
  simp [Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]

/-! ## 5. Exact `Code.encode (Value := ℕ)` lemmas for `Bool`, `ℤ`, and `ℚ` -/

theorem code_bool (b : Bool) :
    Code.encode (Value := ℕ) b = [if b then 1 else 0] := rfl

theorem code_int (z : ℤ) :
    Code.encode (Value := ℕ) z = [if z < 0 then 1 else 0, z.natAbs] := by
  change Code.encode (Value := ℕ) (decide (z < 0)) ++ Code.encode (Value := ℕ) z.natAbs = _
  rw [code_bool]
  change [if decide (z < 0) = true then 1 else 0] ++ [z.natAbs] = _
  simp

theorem code_rat (q : ℚ) :
    Code.encode (Value := ℕ) q = [if q.num < 0 then 1 else 0, q.num.natAbs, q.den] := by
  change Code.encode (Value := ℕ) q.num ++ Code.encode (Value := ℕ) q.den = _
  rw [code_int]
  rfl

theorem code_fun_fin_int {n : ℕ} (f : Fin n → ℤ) :
    Code.encode (Value := ℕ) f =
      n :: (List.ofFn f).flatMap (fun z => [if z < 0 then 1 else 0, z.natAbs]) := by
  rw [code_fun_fin]
  congr 1
  apply List.flatMap_congr
  intro z _
  exact code_int z

theorem code_fun_fin_rat {n : ℕ} (f : Fin n → ℚ) :
    Code.encode (Value := ℕ) f =
      n :: (List.ofFn f).flatMap (fun q => [if q.num < 0 then 1 else 0, q.num.natAbs, q.den]) := by
  rw [code_fun_fin]
  congr 1
  apply List.flatMap_congr
  intro q _
  exact code_rat q

theorem code_rat_of_parts (pos neg D : ℕ) (hD : 0 < D) :
    let sgn := if pos < neg then 1 else 0
    let mag := if pos < neg then neg - pos else pos - neg
    let g := Nat.gcd mag D
    Code.encode (Value := ℕ) ((((pos : ℤ) - (neg : ℤ)) / (D : ℤ) : ℚ)) =
      [sgn, mag / g, D / g] := by
  dsimp only
  set mag := if pos < neg then neg - pos else pos - neg
  set g := Nat.gcd mag D
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right mag hD
  have hg_dvd_mag : g ∣ mag := Nat.gcd_dvd_left mag D
  have hg_dvd_D : g ∣ D := Nat.gcd_dvd_right mag D
  have hg_le_D : g ≤ D := Nat.le_of_dvd hD hg_dvd_D
  have hd'_pos : 0 < D / g := Nat.div_pos hg_le_D hg_pos
  have hd'_nz : D / g ≠ 0 := Nat.ne_of_gt hd'_pos
  set n' : ℤ := if pos < neg then -((mag / g : ℕ) : ℤ) else ((mag / g : ℕ) : ℤ)
  have hn'_abs : n'.natAbs = mag / g := by
    by_cases hlt : pos < neg
    · simp only [n', if_pos hlt, Int.natAbs_neg, Int.natAbs_natCast]
    · simp only [n', if_neg hlt, Int.natAbs_natCast]
  have hcop : Nat.Coprime n'.natAbs (D / g) := by
    rw [hn'_abs]
    exact Nat.coprime_div_gcd_div_gcd hg_pos
  let q' : ℚ := { num := n', den := D / g, den_nz := hd'_nz, reduced := hcop }
  have hq_eq : ((((pos : ℤ) - (neg : ℤ)) / (D : ℤ) : ℚ)) = q' := by
    have hq'_val : (q' : ℚ) = (n' : ℚ) / ((D / g : ℕ) : ℚ) := by
      simpa [q'] using (Rat.num_div_den q').symm
    rw [hq'_val]
    have hD_ne : ((D : ℤ) : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hD
    have hd'_ne : ((D / g : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hd'_nz
    rw [div_eq_div_iff hD_ne hd'_ne]
    have hmul_mag : (mag / g) * g = mag := Nat.div_mul_cancel hg_dvd_mag
    have hmul_D : (D / g) * g = D := Nat.div_mul_cancel hg_dvd_D
    have hg_ne : (g : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hg_pos
    apply mul_right_cancel₀ hg_ne
    have hsub_eq : (((pos : ℤ) - (neg : ℤ) : ℤ) : ℚ) = (n' : ℚ) * (g : ℚ) := by
      by_cases hlt : pos < neg
      · have hmag_eq : mag = neg - pos := by dsimp only [mag]; rw [if_pos hlt]
        have hcast : ((mag : ℕ) : ℚ) = (neg : ℚ) - (pos : ℚ) := by
          rw [hmag_eq]; exact_mod_cast Nat.cast_sub (le_of_lt hlt)
        have hmul_q : ((mag / g : ℕ) : ℚ) * (g : ℚ) = (mag : ℚ) := by
          exact_mod_cast hmul_mag
        have hn'_q : (n' : ℚ) = -((mag / g : ℕ) : ℚ) := by
          simp only [n', if_pos hlt, Int.cast_neg, Int.cast_natCast]
        rw [hn'_q]; simp only [Int.cast_sub, Int.cast_natCast]; linarith [hcast, hmul_q]
      · have hmag_eq : mag = pos - neg := by dsimp only [mag]; rw [if_neg hlt]
        have hcast : ((mag : ℕ) : ℚ) = (pos : ℚ) - (neg : ℚ) := by
          rw [hmag_eq]; exact_mod_cast Nat.cast_sub (Nat.le_of_not_lt hlt)
        have hmul_q : ((mag / g : ℕ) : ℚ) * (g : ℚ) = (mag : ℚ) := by
          exact_mod_cast hmul_mag
        have hn'_q : (n' : ℚ) = ((mag / g : ℕ) : ℚ) := by
          simp only [n', if_neg hlt, Int.cast_natCast]
        rw [hn'_q]; simp only [Int.cast_sub, Int.cast_natCast]; linarith [hcast, hmul_q]
    have hD_q : ((D / g : ℕ) : ℚ) * (g : ℚ) = (D : ℚ) := by exact_mod_cast hmul_D
    push_cast at hsub_eq ⊢
    calc (((pos : ℚ) - (neg : ℚ)) * ((D / g : ℕ) : ℚ)) * (g : ℚ)
        = ((pos : ℚ) - (neg : ℚ)) * (((D / g : ℕ) : ℚ) * (g : ℚ)) := by ring
      _ = ((n' : ℚ) * (g : ℚ)) * (D : ℚ) := by rw [hD_q, hsub_eq]
      _ = ((n' : ℚ) * (D : ℚ)) * (g : ℚ) := by ring
  rw [hq_eq, code_rat]
  have hsgn : (if q'.num < 0 then 1 else 0) = if pos < neg then 1 else 0 := by
    change (if n' < 0 then 1 else 0) = _
    by_cases hlt : pos < neg
    · rw [if_pos hlt]
      have hn'_eq : n' = -((mag / g : ℕ) : ℤ) := by simp only [n', if_pos hlt]
      have hmag_pos : 0 < mag := by dsimp only [mag]; rw [if_pos hlt]; omega
      have hdiv_pos : 0 < mag / g := Nat.div_pos (Nat.le_of_dvd hmag_pos hg_dvd_mag) hg_pos
      rw [hn'_eq, if_pos (by omega)]
    · rw [if_neg hlt]
      have hn'_eq : n' = ((mag / g : ℕ) : ℤ) := by simp only [n', if_neg hlt]
      rw [hn'_eq, if_neg (by omega)]
  simp only [hsgn, show q'.num.natAbs = mag / g from hn'_abs, show q'.den = D / g from rfl]

theorem code_rat_of_nat_div (num D : ℕ) (hD : 0 < D) :
    let g := Nat.gcd num D
    Code.encode (Value := ℕ) ((num : ℚ) / (D : ℚ)) = [0, num / g, D / g] := by
  have h := code_rat_of_parts num 0 D hD
  simpa using h

/-! ## 6. `AlgoIR` Euclidean GCD and reduced rational writers -/

/-- Euclidean GCD in-place: ends with `aV = Nat.gcd a b` and `bV = 0`, using only
`[.less, .add, .sub, .mul, .div]` (via `r := a - (a / b) * b`). -/
def computeGcd (aV bV rV : Var) : Stmt :=
  .whileLoop (.bin .ne (.var bV) (.lit 0))
    (.seq (.setVar rV (.bin .sub (.var aV) (.bin .mul (.bin .div (.var aV) (.var bV)) (.var bV))))
      (.seq (.setVar aV (.var bV))
        (.setVar bV (.var rV))))

theorem computeGcd_wf {aV bV rV : Var} : (computeGcd aV bV rV).wfCalls [] := by
  simp [computeGcd, Stmt.wfCalls]

private def gcdPot (a b : ℕ) : ℕ :=
  if b = 0 then 0
  else if a < b then 2 * Nat.log 2 (a * b + 1) + 2
  else 2 * Nat.log 2 (a * b + 1) + 1

private theorem gcdPot_step {a b : ℕ} (hb : b ≠ 0) :
    gcdPot b (a % b) < gcdPot a b := by
  unfold gcdPot
  rw [if_neg hb]
  by_cases hlt : a < b
  · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
    by_cases ha0 : a = 0
    · rw [if_pos ha0]; omega
    · rw [if_neg ha0, if_neg (by omega : ¬ b < a), mul_comm b a]; omega
  · rw [if_neg hlt]
    by_cases hr0 : a % b = 0
    · rw [if_pos hr0]; omega
    · rw [if_neg hr0]
      have hrb : a % b < b := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
      have h2r : 2 * (a % b) < a := by
        have hdiv : 1 ≤ a / b := Nat.div_pos (Nat.le_of_not_lt hlt) (Nat.pos_of_ne_zero hb)
        have hdm : b * (a / b) + a % b = a := Nat.div_add_mod a b
        have : b ≤ b * (a / b) := Nat.le_mul_of_pos_right b hdiv
        omega
      have hb2 : 2 ≤ b := by
        by_contra h
        have : b = 1 := by omega
        subst this; rw [Nat.mod_one] at hr0; exact hr0 rfl
      have hprod : 2 * (b * (a % b) + 1) ≤ a * b + 1 := by
        have h1 : 2 * (a % b) + 1 ≤ a := by omega
        have h2 : (2 * (a % b) + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
        have h3 : 2 * (b * (a % b) + 1) = (2 * (a % b)) * b + 2 := by ring
        have h4 : (2 * (a % b) + 1) * b = (2 * (a % b)) * b + b := by ring
        omega
      have hlog : Nat.log 2 (b * (a % b) + 1) + 1 ≤ Nat.log 2 (a * b + 1) := by
        have hpos : 0 < b * (a % b) + 1 := Nat.succ_pos _
        have hlog2 : Nat.log 2 (2 * (b * (a % b) + 1)) = Nat.log 2 (b * (a % b) + 1) + 1 := by
          rw [mul_comm 2, Nat.log_mul_base (by decide : 1 < 2) (Nat.ne_of_gt hpos)]
        rw [← hlog2]
        exact Nat.log_mono_right hprod
      split_ifs <;> omega

private theorem gcdPot_le (a b : ℕ) : gcdPot a b ≤ 4 * Nat.log 2 (a + b + 2) + 4 := by
  unfold gcdPot
  have hprod : a * b + 1 ≤ (a + b + 2) ^ 2 := by
    have : a * b ≤ (a + b) * (a + b) := Nat.mul_le_mul (Nat.le_add_right a b) (Nat.le_add_left b a)
    nlinarith only [this]
  have hlog : Nat.log 2 (a * b + 1) ≤ 2 * Nat.log 2 (a + b + 2) + 1 := by
    have h1 : Nat.log 2 (a * b + 1) ≤ Nat.log 2 ((a + b + 2) ^ 2) := Nat.log_mono_right hprod
    have hlt : (a + b + 2) ^ 2 < 2 ^ (2 * Nat.log 2 (a + b + 2) + 2) := by
      have hlt1 : a + b + 2 < 2 ^ (Nat.log 2 (a + b + 2) + 1) :=
        Nat.lt_pow_succ_log_self (by decide : 1 < 2) (a + b + 2)
      calc (a + b + 2) ^ 2
          < (2 ^ (Nat.log 2 (a + b + 2) + 1)) ^ 2 := Nat.pow_lt_pow_left hlt1 (by decide)
        _ = 2 ^ (2 * Nat.log 2 (a + b + 2) + 2) := by rw [← pow_mul]; congr 1; omega
    have h2 : Nat.log 2 ((a + b + 2) ^ 2) < 2 * Nat.log 2 (a + b + 2) + 2 :=
      Nat.log_lt_of_lt_pow (by positivity) hlt
    omega
  split_ifs <;> omega

theorem computeGcd_exec {procs : List Proc} {W : ℕ} {aV bV rV : Var}
    (h_ab : aV ≠ bV) (h_ar : aV ≠ rV) (h_br : bV ≠ rV)
    {a b : ℕ} {st : State}
    (hW : 1 < W) (ha : st.env aV = a) (hb : st.env bV = b)
    (haW : a < W) (hbW : b < W) :
    ∃ env' k,
      Exec procs W (computeGcd aV bV rV) st
        ⟨env', st.heap, st.inStream, st.outStream⟩ k ∧
      k ≤ 16 * Nat.log 2 (a + b + 2) + 17 ∧
      env' aV = Nat.gcd a b ∧
      env' bV = 0 ∧
      (∀ z, z ≠ aV → z ≠ bV → z ≠ rV → env' z = st.env z) := by
  suffices hgen : ∀ (P a b : ℕ) (env : Env),
      gcdPot a b ≤ P → env aV = a → env bV = b → a < W → b < W →
      ∃ env' k,
        Exec procs W (computeGcd aV bV rV)
          ⟨env, st.heap, st.inStream, st.outStream⟩
          ⟨env', st.heap, st.inStream, st.outStream⟩ k ∧
        k ≤ 4 * P + 1 ∧
        env' aV = Nat.gcd a b ∧
        env' bV = 0 ∧
        (∀ z, z ≠ aV → z ≠ bV → z ≠ rV → env' z = env z) by
    obtain ⟨env', k, hex, hk, ha', hb', hpres⟩ := hgen (gcdPot a b) a b st.env le_rfl ha hb haW hbW
    have hpot := gcdPot_le a b
    exact ⟨env', k, hex, by omega, ha', hb', hpres⟩
  intro P
  induction P with
  | zero =>
    intro a b env hP ha' hb' _ hbW'
    have hb0 : b = 0 := by
      by_contra hne
      unfold gcdPot at hP
      rw [if_neg hne] at hP
      split_ifs at hP <;> omega
    subst hb0
    refine ⟨env, 1, .whileFalse ?_, by omega, by simp [ha'], hb', fun _ _ _ _ => rfl⟩
    simp [evalExpr, evalBinOp, hb', show 0 < W by omega, hW]
  | succ P ih =>
    intro a b env hP ha' hb' haW' hbW'
    by_cases hb0 : b = 0
    · subst hb0
      refine ⟨env, 1, .whileFalse ?_, by omega, by simp [ha'], hb', fun _ _ _ _ => rfl⟩
      simp [evalExpr, evalBinOp, hb', show 0 < W by omega, hW]
    · have hcond : evalExpr W env (.bin .ne (.var bV) (.lit 0)) = some 1 := by
        simp [evalExpr, evalBinOp, hb', hbW', show 0 < W by omega, hW, hb0]
      have hqW : a / b < W := lt_of_le_of_lt (Nat.div_le_self a b) haW'
      have hmul_le : (a / b) * b ≤ a := Nat.div_mul_le_self a b
      have hmulW : (a / b) * b < W := lt_of_le_of_lt hmul_le haW'
      have hr_eq : a - (a / b) * b = a % b := by
        have hdm := Nat.div_add_mod a b
        have : (a / b) * b = b * (a / b) := mul_comm _ _
        omega
      have hrW : a % b < W := lt_of_lt_of_le (Nat.mod_lt a (Nat.pos_of_ne_zero hb0)) (le_of_lt hbW')
      let env1 := env.set rV (a % b)
      let env2 := env1.set aV b
      let env3 := env2.set bV (a % b)
      have hs1 : Exec procs W
          (.setVar rV (.bin .sub (.var aV) (.bin .mul (.bin .div (.var aV) (.var bV)) (.var bV))))
          ⟨env, st.heap, st.inStream, st.outStream⟩
          ⟨env1, st.heap, st.inStream, st.outStream⟩ 1 := by
        refine .setVar _ ?_
        simp [evalExpr, evalBinOp, ha', hb', haW', hbW', hmulW, hmul_le, hr_eq]
      have hs2 : Exec procs W (.setVar aV (.var bV))
          ⟨env1, st.heap, st.inStream, st.outStream⟩
          ⟨env2, st.heap, st.inStream, st.outStream⟩ 1 :=
        .setVar _ (by simp [evalExpr, env1, Env.set_ne _ _ h_br, hb', hbW'])
      have hs3 : Exec procs W (.setVar bV (.var rV))
          ⟨env2, st.heap, st.inStream, st.outStream⟩
          ⟨env3, st.heap, st.inStream, st.outStream⟩ 1 :=
        .setVar _ (by simp [evalExpr, env2, env1, Env.set_ne _ _ h_ar.symm, hrW])
      have hstep_pot : gcdPot b (a % b) ≤ P := Nat.lt_succ_iff.mp ((gcdPot_step hb0).trans_le hP)
      obtain ⟨env', k', hrec, hk', ha_out, hb_out, hpres⟩ := ih b (a % b) env3 hstep_pot
        (by simp [env3, env2, Env.set_ne _ _ h_ab]) (by simp [env3]) hbW' hrW
      have hgcd_eq : Nat.gcd b (a % b) = Nat.gcd a b := by
        rw [Nat.gcd_comm b (a % b), ← Nat.gcd_rec, Nat.gcd_comm]
      refine ⟨env', 1 + (1 + (1 + 1)) + k', .whileTrue hcond (by decide) (.seq hs1 (.seq hs2 hs3)) hrec,
        by omega, by rw [ha_out, hgcd_eq], hb_out, fun z hz1 hz2 hz3 => ?_⟩
      rw [hpres z hz1 hz2 hz3]
      simp [env3, env2, env1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2, Env.set_ne _ _ hz3]

/-- Write `Code.encode (Value := ℕ) ((((pos : ℤ) - neg) / D : ℚ))` from variables
`posV, negV, dV` (preserving them), using scratch `sV, mV, gV, bV, rV`. -/
def writeRatOfParts (posV negV dV sV mV gV bV rV : Var) : Stmt :=
  .seq (.ifThenElse (.bin .less (.var posV) (.var negV))
      (.seq (.setVar sV (.lit 1)) (.setVar mV (.bin .sub (.var negV) (.var posV))))
      (.seq (.setVar sV (.lit 0)) (.setVar mV (.bin .sub (.var posV) (.var negV)))))
    (.seq (.setVar gV (.var mV))
      (.seq (.setVar bV (.var dV))
        (.seq (computeGcd gV bV rV)
          (.seq (.writeOut (.var sV))
            (.seq (.writeOut (.bin .div (.var mV) (.var gV)))
              (.writeOut (.bin .div (.var dV) (.var gV))))))))

theorem writeRatOfParts_wf {posV negV dV sV mV gV bV rV : Var} :
    (writeRatOfParts posV negV dV sV mV gV bV rV).wfCalls [] := by
  simp [writeRatOfParts, computeGcd_wf, Stmt.wfCalls]

theorem writeRatOfParts_exec {procs : List Proc} {W : ℕ} {posV negV dV sV mV gV bV rV : Var}
    (h_ps : posV ≠ sV) (h_pm : posV ≠ mV) (h_pg : posV ≠ gV) (h_pb : posV ≠ bV) (h_pr : posV ≠ rV)
    (h_ns : negV ≠ sV) (h_nm : negV ≠ mV) (h_ng : negV ≠ gV) (h_nb : negV ≠ bV) (h_nr : negV ≠ rV)
    (h_ds : dV ≠ sV) (h_dm : dV ≠ mV) (h_dg : dV ≠ gV) (h_db : dV ≠ bV) (h_dr : dV ≠ rV)
    (h_sm : sV ≠ mV) (h_sg : sV ≠ gV) (h_sb : sV ≠ bV) (h_sr : sV ≠ rV)
    (h_mg : mV ≠ gV) (h_mb : mV ≠ bV) (h_mr : mV ≠ rV)
    (h_gb : gV ≠ bV) (h_gr : gV ≠ rV) (h_br : bV ≠ rV)
    {pos neg D : ℕ} {st : State}
    (hW : 1 < W) (hD : 0 < D)
    (hpos : st.env posV = pos) (hneg : st.env negV = neg) (hd : st.env dV = D)
    (hposW : pos < W) (hnegW : neg < W) (hDW : D < W) :
    ∃ env' k,
      Exec procs W (writeRatOfParts posV negV dV sV mV gV bV rV) st
        ⟨env', st.heap, st.inStream,
          st.outStream ++ Code.encode (Value := ℕ) ((((pos : ℤ) - (neg : ℤ)) / (D : ℤ) : ℚ))⟩ k ∧
      k ≤ 16 * Nat.log 2 (pos + neg + D + 2) + 25 ∧
      (∀ z, z ≠ sV → z ≠ mV → z ≠ gV → z ≠ bV → z ≠ rV → env' z = st.env z) := by
  set sgn := if pos < neg then 1 else 0
  set mag := if pos < neg then neg - pos else pos - neg
  set g := Nat.gcd mag D
  have hsgnW : sgn < W := by dsimp only [sgn]; split_ifs <;> omega
  have hmagW : mag < W := by dsimp only [mag]; split_ifs <;> omega
  have hmag_le : mag ≤ pos + neg := by dsimp only [mag]; split_ifs <;> omega
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right mag hD
  have hg_ne : g ≠ 0 := Nat.ne_of_gt hg_pos
  have hgW : g < W := lt_of_le_of_lt (Nat.le_of_dvd hD (Nat.gcd_dvd_right mag D)) hDW
  let env1 := (st.env.set sV sgn).set mV mag
  have hif : Exec procs W
      (.ifThenElse (.bin .less (.var posV) (.var negV))
        (.seq (.setVar sV (.lit 1)) (.setVar mV (.bin .sub (.var negV) (.var posV))))
        (.seq (.setVar sV (.lit 0)) (.setVar mV (.bin .sub (.var posV) (.var negV)))))
      st ⟨env1, st.heap, st.inStream, st.outStream⟩ 3 := by
    by_cases hlt : pos < neg
    · have hc : evalExpr W st.env (.bin .less (.var posV) (.var negV)) = some 1 := by
        simp [evalExpr, evalBinOp, hpos, hneg, hposW, hnegW, hW, hlt]
      have hs1 : Exec procs W (.setVar sV (.lit 1)) st
          ⟨st.env.set sV 1, st.heap, st.inStream, st.outStream⟩ 1 :=
        .setVar _ (by simp [evalExpr, hW])
      have hs2 : Exec procs W (.setVar mV (.bin .sub (.var negV) (.var posV)))
          ⟨st.env.set sV 1, st.heap, st.inStream, st.outStream⟩
          ⟨(st.env.set sV 1).set mV (neg - pos), st.heap, st.inStream, st.outStream⟩ 1 := by
        refine .setVar _ ?_
        simp [evalExpr, evalBinOp, Env.set_ne _ _ h_ns, Env.set_ne _ _ h_ps,
          hpos, hneg, hposW, hnegW, show pos ≤ neg by omega]
      have heq : (st.env.set sV 1).set mV (neg - pos) = env1 := by
        simp [env1, sgn, mag, hlt]
      rw [heq] at hs2
      exact .ifTrue hc (by decide) (.seq hs1 hs2)
    · have hc : evalExpr W st.env (.bin .less (.var posV) (.var negV)) = some 0 := by
        simp [evalExpr, evalBinOp, hpos, hneg, hposW, hnegW, hW, hlt]
      have hs1 : Exec procs W (.setVar sV (.lit 0)) st
          ⟨st.env.set sV 0, st.heap, st.inStream, st.outStream⟩ 1 :=
        .setVar _ (by simp [evalExpr, show 0 < W by omega])
      have hs2 : Exec procs W (.setVar mV (.bin .sub (.var posV) (.var negV)))
          ⟨st.env.set sV 0, st.heap, st.inStream, st.outStream⟩
          ⟨(st.env.set sV 0).set mV (pos - neg), st.heap, st.inStream, st.outStream⟩ 1 := by
        refine .setVar _ ?_
        simp [evalExpr, evalBinOp, Env.set_ne _ _ h_ns, Env.set_ne _ _ h_ps,
          hpos, hneg, hposW, hnegW, show neg ≤ pos by omega]
      have heq : (st.env.set sV 0).set mV (pos - neg) = env1 := by
        simp [env1, sgn, mag, hlt]
      rw [heq] at hs2
      exact .ifFalse hc (.seq hs1 hs2)
  let env2 := env1.set gV mag
  let env3 := env2.set bV D
  have hsg : Exec procs W (.setVar gV (.var mV))
      ⟨env1, st.heap, st.inStream, st.outStream⟩
      ⟨env2, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, env1, hmagW])
  have hsb : Exec procs W (.setVar bV (.var dV))
      ⟨env2, st.heap, st.inStream, st.outStream⟩
      ⟨env3, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, env2, env1, Env.set_ne _ _ h_dg, Env.set_ne _ _ h_dm,
      Env.set_ne _ _ h_ds, hd, hDW])
  obtain ⟨env4, kg, hgcd, hkg, hg4, _, hpres4⟩ := computeGcd_exec (procs := procs) (W := W)
    h_gb h_gr h_br (a := mag) (b := D) (st := ⟨env3, st.heap, st.inStream, st.outStream⟩)
    hW (by simp [env3, env2, Env.set_ne _ _ h_gb]) (by simp [env3]) hmagW hDW
  have hs4 : env4 sV = sgn := by
    rw [hpres4 sV h_sg h_sb h_sr]
    simp [env3, env2, env1, Env.set_ne _ _ h_sb, Env.set_ne _ _ h_sg, Env.set_ne _ _ h_sm]
  have hm4 : env4 mV = mag := by
    rw [hpres4 mV h_mg h_mb h_mr]
    simp [env3, env2, env1, Env.set_ne _ _ h_mb, Env.set_ne _ _ h_mg]
  have hd4 : env4 dV = D := by
    rw [hpres4 dV h_dg h_db h_dr]
    simp [env3, env2, env1, Env.set_ne _ _ h_db, Env.set_ne _ _ h_dg,
      Env.set_ne _ _ h_dm, Env.set_ne _ _ h_ds, hd]
  have hw1 : Exec procs W (.writeOut (.var sV))
      ⟨env4, st.heap, st.inStream, st.outStream⟩
      ⟨env4, st.heap, st.inStream, st.outStream ++ [sgn]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, hs4, hsgnW])
  have hmgW : mag / g < W := lt_of_le_of_lt (Nat.div_le_self _ _) hmagW
  have hdgW : D / g < W := lt_of_le_of_lt (Nat.div_le_self _ _) hDW
  have hg4' : env4 gV = g := hg4
  have hw2 : Exec procs W (.writeOut (.bin .div (.var mV) (.var gV)))
      ⟨env4, st.heap, st.inStream, st.outStream ++ [sgn]⟩
      ⟨env4, st.heap, st.inStream, st.outStream ++ [sgn] ++ [mag / g]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, evalBinOp, hm4, hg4', hmagW, hgW])
  have hw3 : Exec procs W (.writeOut (.bin .div (.var dV) (.var gV)))
      ⟨env4, st.heap, st.inStream, st.outStream ++ [sgn] ++ [mag / g]⟩
      ⟨env4, st.heap, st.inStream, st.outStream ++ [sgn] ++ [mag / g] ++ [D / g]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, evalBinOp, hd4, hg4', hDW, hgW])
  have hout : st.outStream ++ [sgn] ++ [mag / g] ++ [D / g] =
      st.outStream ++ Code.encode (Value := ℕ) ((((pos : ℤ) - (neg : ℤ)) / (D : ℤ) : ℚ)) := by
    rw [code_rat_of_parts pos neg D hD]
    simp [List.append_assoc, sgn, mag, g]
  rw [hout] at hw3
  have hlog_mono : Nat.log 2 (mag + D + 2) ≤ Nat.log 2 (pos + neg + D + 2) :=
    Nat.log_mono_right (by omega)
  refine ⟨env4, 3 + (1 + (1 + (kg + (1 + (1 + 1))))),
    .seq hif (.seq hsg (.seq hsb (.seq hgcd (.seq hw1 (.seq hw2 hw3))))),
    by omega, fun z hz1 hz2 hz3 hz4 hz5 => ?_⟩
  rw [hpres4 z hz3 hz4 hz5]
  simp [env3, env2, env1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2,
    Env.set_ne _ _ hz3, Env.set_ne _ _ hz4]

/-- Write `Code.encode (Value := ℕ) ((num : ℚ) / (D : ℚ))` from variables `numV, dV`
(preserving them), using scratch `gV, bV, rV`. -/
def writeNatRat (numV dV gV bV rV : Var) : Stmt :=
  .seq (.setVar gV (.var numV))
    (.seq (.setVar bV (.var dV))
      (.seq (computeGcd gV bV rV)
        (.seq (.writeOut (.lit 0))
          (.seq (.writeOut (.bin .div (.var numV) (.var gV)))
            (.writeOut (.bin .div (.var dV) (.var gV)))))))

theorem writeNatRat_wf {numV dV gV bV rV : Var} :
    (writeNatRat numV dV gV bV rV).wfCalls [] := by
  simp [writeNatRat, computeGcd_wf, Stmt.wfCalls]

theorem writeNatRat_exec {procs : List Proc} {W : ℕ} {numV dV gV bV rV : Var}
    (h_ng : numV ≠ gV) (h_nb : numV ≠ bV) (h_nr : numV ≠ rV)
    (h_dg : dV ≠ gV) (h_db : dV ≠ bV) (h_dr : dV ≠ rV)
    (h_gb : gV ≠ bV) (h_gr : gV ≠ rV) (h_br : bV ≠ rV)
    {num D : ℕ} {st : State}
    (hW : 1 < W) (hD : 0 < D)
    (hnum : st.env numV = num) (hd : st.env dV = D)
    (hnumW : num < W) (hDW : D < W) :
    ∃ env' k,
      Exec procs W (writeNatRat numV dV gV bV rV) st
        ⟨env', st.heap, st.inStream,
          st.outStream ++ Code.encode (Value := ℕ) ((num : ℚ) / (D : ℚ))⟩ k ∧
      k ≤ 16 * Nat.log 2 (num + D + 2) + 22 ∧
      (∀ z, z ≠ gV → z ≠ bV → z ≠ rV → env' z = st.env z) := by
  set g := Nat.gcd num D
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right num hD
  have hg_ne : g ≠ 0 := Nat.ne_of_gt hg_pos
  have hgW : g < W := lt_of_le_of_lt (Nat.le_of_dvd hD (Nat.gcd_dvd_right num D)) hDW
  let env1 := st.env.set gV num
  let env2 := env1.set bV D
  have hsg : Exec procs W (.setVar gV (.var numV)) st
      ⟨env1, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, hnum, hnumW])
  have hsb : Exec procs W (.setVar bV (.var dV))
      ⟨env1, st.heap, st.inStream, st.outStream⟩
      ⟨env2, st.heap, st.inStream, st.outStream⟩ 1 :=
    .setVar _ (by simp [evalExpr, env1, Env.set_ne _ _ h_dg, hd, hDW])
  obtain ⟨env3, kg, hgcd, hkg, hg3, _, hpres3⟩ := computeGcd_exec (procs := procs) (W := W)
    h_gb h_gr h_br (a := num) (b := D) (st := ⟨env2, st.heap, st.inStream, st.outStream⟩)
    hW (by simp [env2, env1, Env.set_ne _ _ h_gb]) (by simp [env2]) hnumW hDW
  have hn3 : env3 numV = num := by
    rw [hpres3 numV h_ng h_nb h_nr]
    simp [env2, env1, Env.set_ne _ _ h_nb, Env.set_ne _ _ h_ng, hnum]
  have hd3 : env3 dV = D := by
    rw [hpres3 dV h_dg h_db h_dr]
    simp [env2, env1, Env.set_ne _ _ h_db, Env.set_ne _ _ h_dg, hd]
  have hw1 : Exec procs W (.writeOut (.lit 0))
      ⟨env3, st.heap, st.inStream, st.outStream⟩
      ⟨env3, st.heap, st.inStream, st.outStream ++ [0]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, show 0 < W by omega])
  have hngW : num / g < W := lt_of_le_of_lt (Nat.div_le_self _ _) hnumW
  have hdgW : D / g < W := lt_of_le_of_lt (Nat.div_le_self _ _) hDW
  have hg3' : env3 gV = g := hg3
  have hw2 : Exec procs W (.writeOut (.bin .div (.var numV) (.var gV)))
      ⟨env3, st.heap, st.inStream, st.outStream ++ [0]⟩
      ⟨env3, st.heap, st.inStream, st.outStream ++ [0] ++ [num / g]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, evalBinOp, hn3, hg3', hnumW, hgW])
  have hw3 : Exec procs W (.writeOut (.bin .div (.var dV) (.var gV)))
      ⟨env3, st.heap, st.inStream, st.outStream ++ [0] ++ [num / g]⟩
      ⟨env3, st.heap, st.inStream, st.outStream ++ [0] ++ [num / g] ++ [D / g]⟩ 1 :=
    .writeOut _ (by simp [evalExpr, evalBinOp, hd3, hg3', hDW, hgW])
  have hout : st.outStream ++ [0] ++ [num / g] ++ [D / g] =
      st.outStream ++ Code.encode (Value := ℕ) ((num : ℚ) / (D : ℚ)) := by
    rw [code_rat_of_nat_div num D hD]
    simp [List.append_assoc, g]
  rw [hout] at hw3
  refine ⟨env3, 1 + (1 + (kg + (1 + (1 + 1)))),
    .seq hsg (.seq hsb (.seq hgcd (.seq hw1 (.seq hw2 hw3)))),
    by omega, fun z hz1 hz2 hz3 => ?_⟩
  rw [hpres3 z hz1 hz2 hz3]
  simp [env2, env1, Env.set_ne _ _ hz1, Env.set_ne _ _ hz2]

end Formalgo.Algorithms.Flow.LLMUnchecked.StreamCodecs
