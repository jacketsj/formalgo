import BlockFlow.Impl.Projection.RoundedReplay
import BlockFlow.Approx.CMGRoundedGrid
import BlockFlow.Spec.RationalData

/-!
# Rational refinement of the normalized sparse projection

Keep the endpoint indices identical and the record weights related
by field cast. The actual update uses related endpoint arithmetic,
then corresponding rational and real grid floors.
-/

namespace BlockFlow.Impl.Projection

open Engine BlockFlow.Spec BlockFlow.Approx

variable {n : ℕ}

structure Edge.RatRep (a : Edge ℚ n) (b : Edge ℝ n) : Prop where
  tail : a.tail = b.tail
  head : a.head = b.head
  amount : ScalarRep a.amount b.amount

-- Sketch: Equal endpoints identify the read and write cells in
-- both accumulator vectors. Each scalar change respects casting.
theorem normalizedStep_rat {p : Fin n → ℚ} {q : Fin n → ℝ} (hp : IndexedRep ScalarRep p q)
    {a : Vector ℚ n} {b : Vector ℝ n} (hab : VectorRep ScalarRep a b)
    {e : Edge ℚ n} {f : Edge ℝ n} (he : Edge.RatRep e f) :
    RatLink (VectorRep ScalarRep) (normalizedStep p a e) (normalizedStep q b f) := by
  obtain ⟨ht, hh, hm⟩ := he
  cases e with
  | mk et eh ea =>
    cases f with
    | mk ft fh fa =>
      change et = ft at ht
      change eh = fh at hh
      subst ft; subst fh
      unfold normalizedStep
      refine (ratLink_const 2).bind fun x y hxy => ?_
      refine (ratLink_div hm hxy).bind fun w v hw => ?_
      refine (ratLink_sub (hp eh) (hp et)).bind fun d d' hd => ?_
      refine (ratLink_mul hw hd).bind fun δ δ' hδ => ?_
      refine (ratLink_add (hab et) hδ).bind fun s t hs => ?_
      have hn := hab.set et hs
      exact (ratLink_sub (hn eh) hδ).bind fun s' t' hs' => RatLink.pure (hn.set eh hs')

-- Sketch: Gather the initial related numerators, scan exactly the
-- paired records, then normalize the completed cells and apply the
-- related rounding method at each coordinate.
set_option maxHeartbeats 500000 in
theorem normalizedUpdateM_rat (r : ℚ → Method (OpRet ℚ) ℚ) (s : ℝ → Method (OpRet ℝ) ℝ)
    (hr : ∀ a b, ScalarRep a b → RatLink ScalarRep (r a) (s b))
    {d p : Fin n → ℚ} {e q : Fin n → ℝ} (hd : IndexedRep ScalarRep d e) (hp : IndexedRep ScalarRep p q)
    {xs : List (Edge ℚ n)} {ys : List (Edge ℝ n)} (hxs : List.Forall₂ Edge.RatRep xs ys) :
    RatLink (IndexedRep ScalarRep) (normalizedUpdateM r d p xs) (normalizedUpdateM s e q ys) := by
  unfold normalizedUpdateM
  refine (RatLink.gather scalarRep_default (fun v => ratLink_mul (hd v) (hp v))).bind fun a b hab => ?_
  refine (RatLink.foldlM (item := Edge.RatRep) (fun _ _ _ _ ha he => normalizedStep_rat hp ha he) hab.ofFn hxs).bind
    fun x y hxy => ?_
  exact RatLink.gather scalarRep_default (fun u => (ratLink_div (hxy u) (hd u)).bind hr)

-- Sketch: Sign initialization uses the same rational constants.
-- Fold the coupled matching histories with the update theorem.
theorem normalizedReplayM_rat (r : ℚ → Method (OpRet ℚ) ℚ) (s : ℝ → Method (OpRet ℝ) ℝ)
    (hr : ∀ a b, ScalarRep a b → RatLink ScalarRep (r a) (s b))
    {d : Fin n → ℚ} {e : Fin n → ℝ} (hd : IndexedRep ScalarRep d e)
    {xs : List (List (Edge ℚ n))} {ys : List (List (Edge ℝ n))}
    (hxs : List.Forall₂ (List.Forall₂ Edge.RatRep) xs ys) (σ : Fin n → Bool) :
    RatLink (IndexedRep ScalarRep) (normalizedReplayM r d xs σ) (normalizedReplayM s e ys σ) := by
  unfold normalizedReplayM
  refine (RatLink.gather scalarRep_default (fun u => ratLink_const (if σ u then 1 else -1))).bind fun a b hab => ?_
  exact RatLink.foldlM (item := List.Forall₂ Edge.RatRep) (fun _ _ _ _ hp hxy => normalizedUpdateM_rat r s hr hd hp hxy) hab hxs

-- Sketch: The rational grid floor casts to the real grid floor.
theorem gridRound_rat (D : ℕ) (a : ℚ) (b : ℝ) (h : ScalarRep a b) :
    RatLink ScalarRep (pure (gridFloorRat D a)) (pure (gridFloorReal D b)) :=
  RatLink.pure (gridFloor_cast D h)

end BlockFlow.Impl.Projection
