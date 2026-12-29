import BlockFlow.Impl.CMGGame.NaturalCapsWords
import BlockFlow.Impl.CMGPrep.NaturalWeightsExact
import BlockFlow.Impl.CMGGame.Capacities

/-! The common-grid auxiliary capacities are exactly the
source method's four capacity blocks. The represented
coefficients use natural products of φ and ε numerators,
with no per-edge multiplication of rational denominators. -/

namespace BlockFlow.Impl.CMGGame.NaturalCapsWords

open Engine BlockFlow.Spec BlockFlow.Approx BlockFlow.Gen CMGPrep.NaturalDegree

variable {n m : Nat} (G : Digraph n m)

def source (D : Nat) (c : Fin m → Nat) (P : Fin n → Nat) (on a b : Fin n → Bool)
    (w o : Fin n → Nat) (p : Params) (mode : Nat) : Input :=
  (CMGPrep.NaturalWeightsWords.source G D c P on,p,mode,List.ofFn (fun v => if a v then 1 else 0),
    List.ofFn (fun v => if b v then 1 else 0),List.ofFn w,List.ofFn o)

def phi (p : Params) : ℚ := (p.1.1:ℚ)/p.1.2
def eps (p : Params) : ℚ := (p.2.1:ℚ)/p.2.2

-- Sketch: The original round uses six shared scalars
-- followed by the three gathered blocks. Each source arm
-- has an explicit formula under the shared Boolean masks.
theorem scalar_round (c : Fin m → ℚ) (on a b : Fin n → Bool) (φ ε : ℚ) (w : Fin n → ℚ) :
    evalRat (roundCaps G c on a b φ ε w) = some (assemble G c on 0
      ⟨fun v => if on v then (ε*φ/2)*w v else 0,
        fun v => if on v then (if a v && !b v then φ*w v else 0)+ε*φ*w v else 0,
        fun v => if on v && b v then 12*φ*w v else 0⟩) := by
  let x (v : Fin n) := if on v then (ε*φ/2)*w v else 0
  let s (v : Fin n) := if on v then (if a v && !b v then φ*w v else 0)+ε*φ*w v else 0
  let t (v : Fin n) := if on v && b v then 12*φ*w v else 0
  have hx : evalRat (Method.gather (fun v => if on v then Method.ask (R := OpRet ℚ) (.mul (ε*φ/2) (w v)) else pure 0))=some x := by
    apply evalRat_gather
    intro v; cases hv : on v <;> simp [x,hv,evalRat_ask,replyRat] <;> rfl
  have hs : evalRat (Method.gather (fun v => CMGGame.sourceArm φ (ε*φ) 0 (w v) (on v) (a v) (b v)))=some s := by
    apply evalRat_gather
    intro v; cases ho : on v <;> cases ha : a v <;> cases hb : b v <;> simp [CMGGame.sourceArm,s,ho,ha,hb,evalRat_bind,evalRat_ask,replyRat] <;> rfl
  have ht : evalRat (Method.gather (fun v => if on v && b v then Method.ask (R := OpRet ℚ) (.mul (12*φ) (w v)) else pure 0))=some t := by
    apply evalRat_gather
    intro v; cases ho : on v <;> cases hb : b v <;> simp [t,ho,hb,evalRat_ask,replyRat] <;> rfl
  unfold roundCaps
  simp only [evalRat_bind,evalRat_ask,replyRat,Option.bind_some]
  change (evalRat (Method.gather (fun v => if on v then Method.ask (R := OpRet ℚ) (.mul (ε*φ/2) (w v)) else pure 0))).bind _ = _
  rw [hx]
  change (evalRat (Method.gather (fun v => CMGGame.sourceArm φ (ε*φ) 0 (w v) (on v) (a v) (b v)))).bind _ = _
  rw [hs]
  change (evalRat (Method.gather (fun v => if on v && b v then Method.ask (R := OpRet ℚ) (.mul (12*φ) (w v)) else pure 0))).bind _ = _
  rw [ht]
  rfl

-- Sketch: The shared product grid reduces every possible
-- coefficient to the corresponding scalar expression.
-- These identities hold without any size or graph premise.
structure ScaleExact (D : Nat) (p : Params) : Prop where
  old : ∀ u : Nat, numValue (D*(2*p.1.2*p.2.2)) ((2*p.1.2*p.2.2)*u)=numValue D u
  hub : ∀ u : Nat, numValue (D*(2*p.1.2*p.2.2)) (p.1.1*p.2.1*u)=(eps p*phi p/2)*numValue D u
  loss : ∀ u : Nat, numValue (D*(2*p.1.2*p.2.2)) (2*p.1.1*p.2.1*u)=eps p*phi p*numValue D u
  source : ∀ u : Nat, numValue (D*(2*p.1.2*p.2.2)) (2*p.1.1*p.2.2*u)=phi p*numValue D u
  sink : ∀ u : Nat, numValue (D*(2*p.1.2*p.2.2)) (24*p.1.1*p.2.2*u)=12*phi p*numValue D u

theorem scale_exact (D : Nat) (p : Params) (hD : 0<D) (hphi : 0<p.1.2) (heps : 0<p.2.2) : ScaleExact D p := by
  have h₁ : (D:ℚ)≠0 := by exact_mod_cast hD.ne'
  have h₂ : (p.1.2:ℚ)≠0 := by exact_mod_cast hphi.ne'
  have h₃ : (p.2.2:ℚ)≠0 := by exact_mod_cast heps.ne'
  constructor <;> intro u <;> simp only [numValue,eps,phi,Nat.cast_mul,Nat.cast_ofNat] <;> field_simp <;> ring

end BlockFlow.Impl.CMGGame.NaturalCapsWords
