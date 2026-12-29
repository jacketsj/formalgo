import BlockFlow.Impl.CMGGame.Capacities
import BlockFlow.Spec.RationalData

/-!
# Rational auxiliary capacities of the round

The original-edge mask and the three terminal-index blocks agree
structurally. Each arm uses exactly the scalar products and sums
of its represented weights and public coefficients.
-/

namespace BlockFlow.Impl.CMGGame

open Engine BlockFlow.Spec

variable {n m : ℕ} (G : Digraph n m)

-- Sketch: Fin.addCases reads one of the four blocks. The parent
-- mask is shared; every block supplies related entries.
theorem assemble_rat {c : Fin m → ℚ} {d : Fin m → ℝ} (hc : IndexedRep ScalarRep c d)
    (parent : Fin n → Bool) {z w : _} (hz : ScalarRep z w) {a : Arms ℚ n} {b : Arms ℝ n}
    (hx : IndexedRep ScalarRep a.x b.x) (hs : IndexedRep ScalarRep a.source b.source)
    (ht : IndexedRep ScalarRep a.sink b.sink) : IndexedRep ScalarRep
      (assemble G c parent z a) (assemble G d parent w b) := by
  intro i
  refine Fin.addCases (fun e => ?_) (fun j => ?_) i
  · simp only [assemble, Fin.addCases_left]
    exact related_ite _ (hc e) hz
  · refine Fin.addCases (fun v => ?_) (fun k => ?_) j
    · simpa [assemble] using hx v
    · refine Fin.addCases (fun v => ?_) (fun v => ?_) k
      · simpa [assemble] using hs v
      · simpa only [assemble, Fin.addCases_right] using ht v

-- Sketch: The pure masks select the same source and loss branch.
theorem sourceArm_rat {φ φ' eps eps' z w u v : _} (hφ : ScalarRep φ φ')
    (hε : ScalarRep eps eps') (hz : ScalarRep z w) (hu : ScalarRep u v)
    (parent active right : Bool) : RatLink ScalarRep
      (sourceArm φ eps z u parent active right) (sourceArm φ' eps' w v parent active right) := by
  unfold sourceArm
  split
  · refine (ratLink_mul hε hu).bind fun loss loss' hh => ?_
    split
    · exact (ratLink_mul hφ hu).bind fun s t hs => ratLink_add hs hh
    · exact RatLink.pure hh
  · exact RatLink.pure hz

-- Sketch: A masked product is either the related product or the
-- already related scalar zero.
theorem maskedMul_rat (test : Bool) {a b x y z w : _}
    (ha : ScalarRep a x) (hb : ScalarRep b y) (hz : ScalarRep z w) :
    RatLink ScalarRep (if test then Method.ask (R := OpRet ℚ) (.mul a b) else pure z)
      (if test then Method.ask (R := OpRet ℝ) (.mul x y) else pure w) := by
  cases test
  · exact RatLink.pure hz
  · exact ratLink_mul ha hb

-- Sketch: Related constants compute the same scalar coefficients.
-- Each indexed gather is related, and assemble reads the same blocks.
theorem roundCaps_rat {c : Fin m → ℚ} {d : Fin m → ℝ} (hc : IndexedRep ScalarRep c d)
    (parent active right : Fin n → Bool) {φ φ' ε ε' : _}
    (hφ : ScalarRep φ φ') (hε : ScalarRep ε ε') {a : Fin n → ℚ} {b : Fin n → ℝ}
    (hweight : IndexedRep ScalarRep a b) : RatLink (IndexedRep ScalarRep)
      (roundCaps G c parent active right φ ε a) (roundCaps G d parent active right φ' ε' b) := by
  unfold roundCaps
  refine (ratLink_const 0).bind fun z w hz => ?_
  refine (ratLink_const 2).bind fun t u ht => ?_
  refine (ratLink_const 12).bind fun k l hk => ?_
  refine (ratLink_mul hε hφ).bind fun eps eps' heps => ?_
  refine (ratLink_div heps ht).bind fun γ γ' hγ => ?_
  refine (ratLink_mul hk hφ).bind fun sc sc' hsc => ?_
  refine (RatLink.gather scalarRep_default (fun v => maskedMul_rat (parent v) hγ (hweight v) hz)).bind
    fun x x' hx => ?_
  refine (RatLink.gather scalarRep_default (fun v => sourceArm_rat hφ heps hz (hweight v)
    (parent v) (active v) (right v))).bind fun s s' hs => ?_
  exact (RatLink.gather scalarRep_default (fun v => maskedMul_rat (parent v && right v)
    hsc (hweight v) hz)).bind fun t t' ht => RatLink.pure (assemble_rat G hc parent hz hx hs ht)

end BlockFlow.Impl.CMGGame
