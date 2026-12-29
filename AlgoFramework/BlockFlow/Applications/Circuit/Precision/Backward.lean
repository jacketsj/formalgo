import BlockFlow.Applications.Circuit.Precision.Routes

/-! # Rounded normalized reverse accumulation

Each transfer is rounded to an absolute-error grid. Accumulating
transfers uses exact addition on their common grid. The pairing with
any bounded directional tangent incurs at most two local rounding
errors per gate. The reverse traversal visits shared vertices once.
-/
namespace BlockFlow.Applications.Circuit.Precision

open BlockFlow.Applications.Circuit.Reverse

variable {J n : Nat}

def AbsRounds (ε : ℝ) (round : ℝ → ℝ) : Prop :=
  ∀ x, |round x-x| ≤ ε

namespace Route

noncomputable def bump {n : Nat} (v : Vector ℝ n) (i : Fin n) (z : ℝ) : Vector ℝ n :=
  v.set i.val (v[i.val]+z)

theorem dot_bump {n : Nat} (v : Vector ℝ n) (i : Fin n) (z : ℝ) (h : Fin n → ℝ) :
    Reverse.dot (bump v i z) h = Reverse.dot v h+z*h i := by
  rw [bump,Reverse.dot_set]
  ring

noncomputable def back (round : ℝ → ℝ) (g : Route J n)
    (a : Vector ℝ n) (b : Vector ℝ J) (t : ℝ) : Vector ℝ n × Vector ℝ J :=
  match g with
  | .stop => (a,b)
  | .input j => (a,bump b j (round t))
  | .pair i j l r => (bump (bump a i (round (t*l))) j (round (t*r)),b)

-- Sketch: Successive writes preserve the pairing identity at
-- repeated predecessor indices. The difference from the ideal
-- pairing is the sum of the rounded transfer errors times their
-- directional tangents.
theorem back_pair (g : Route J n) (round : ℝ → ℝ) (ε Q : ℝ)
    (hε : 0 ≤ ε) (hQ : 0 ≤ Q) (hr : AbsRounds ε round)
    (a : Vector ℝ n) (b : Vector ℝ J) (t : ℝ)
    (v : Vector ℝ n) (x : Fin J → ℝ)
    (hv : ∀ i : Fin n, |v[i.val]| ≤ Q) (hx : ∀ j, |x j| ≤ Q) :
    let z := g.back round a b t
    |Reverse.dot z.1 (fun i => v[i.val])+Reverse.dot z.2 x-
      (Reverse.dot a (fun i => v[i.val])+Reverse.dot b x+t*g.tangent x v)| ≤ 2*ε*Q := by
  cases g with
  | stop => simp [back,tangent]; positivity
  | input j =>
    simp only [back,tangent,dot_bump]
    rw [show Reverse.dot a (fun i => v[i.val])+(Reverse.dot b x+round t*x j)-
        (Reverse.dot a (fun i => v[i.val])+Reverse.dot b x+t*x j) = (round t-t)*x j by ring,
      abs_mul]
    have h := mul_le_mul (hr t) (hx j) (abs_nonneg _) hε
    nlinarith [mul_nonneg hε hQ]
  | pair i j l r =>
    simp only [back,tangent,dot_bump]
    rw [show Reverse.dot a (fun i => v[i.val])+round (t*l)*v[i.val]+round (t*r)*v[j.val]+Reverse.dot b x-
        (Reverse.dot a (fun i => v[i.val])+Reverse.dot b x+t*(l*v[i.val]+r*v[j.val])) =
        (round (t*l)-t*l)*v[i.val]+(round (t*r)-t*r)*v[j.val] by ring]
    calc
      _ ≤ |(round (t*l)-t*l)*v[i.val]|+|(round (t*r)-t*r)*v[j.val]| := abs_add_le _ _
      _ ≤ ε*Q+ε*Q := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_mul (hr _) (hv i) (abs_nonneg _) hε)
          (mul_le_mul (hr _) (hv j) (abs_nonneg _) hε)
      _ = _ := by ring

end Route

namespace Routes

noncomputable def backward (round : ℝ → ℝ) :
    {n : Nat} → Routes J n → Vector ℝ n → Vector ℝ J → Vector ℝ J
  | _, .empty, _, b => b
  | _, .snoc (n := n) p g, a, b =>
    let z := g.back round a.pop b a[n]
    backward round p z.1 z.2

-- Sketch: Charge the current gate's rounded transfers using
-- back_pair, then apply the reverse induction on the preceding
-- table. Dot-pop isolates exactly the consumed adjoint.
theorem backward_pair (p : Routes J n) (round : ℝ → ℝ) (ε Q : ℝ)
    (hε : 0 ≤ ε) (hQ : 0 ≤ Q) (hr : AbsRounds ε round)
    (a : Vector ℝ n) (b : Vector ℝ J) (x : Fin J → ℝ)
    (hv : ∀ i : Fin n, |(tangents x p)[i.val]| ≤ Q) (hx : ∀ j, |x j| ≤ Q) :
    |Reverse.dot (backward round p a b) x-
      (Reverse.dot a (fun i => (tangents x p)[i.val])+Reverse.dot b x)| ≤ 2*n*ε*Q := by
  induction p generalizing b with
  | empty =>
    simp [backward,Reverse.dot]
  | @snoc n p g ih =>
    let v := tangents x p
    let z := g.back round a.pop b a[n]
    have hv' : ∀ i : Fin n, |v[i.val]| ≤ Q := by
      intro i
      simpa [v,tangents,Vector.getElem_push_lt i.isLt] using hv i.castSucc
    have hb := ih z.1 z.2 hv'
    have hg := g.back_pair round ε Q hε hQ hr a.pop b a[n] v x hv' hx
    have hd : Reverse.dot a (fun i => (tangents x (.snoc p g))[i.val]) =
        Reverse.dot a.pop (fun i => v[i.val])+a[n]*g.tangent x v := by
      rw [Reverse.dot_pop]
      simp only [tangents,Fin.val_castSucc,Fin.val_last,Vector.getElem_push_eq]
      congr 1
      apply congrArg (Reverse.dot a.pop)
      funext i
      exact Vector.getElem_push_lt i.isLt
    simp only [backward]
    rw [hd]
    have hbefore :
        Reverse.dot a.pop (fun i => v[i.val])+a[n]*g.tangent x v+Reverse.dot b x =
          Reverse.dot a.pop (fun i => v[i.val])+Reverse.dot b x+a[n]*g.tangent x v := by ring
    rw [hbefore]
    let A := Reverse.dot (backward round p z.1 z.2) x
    let B := Reverse.dot z.1 (fun i => v[i.val])+Reverse.dot z.2 x
    let C := Reverse.dot a.pop (fun i => v[i.val])+Reverse.dot b x+a[n]*g.tangent x v
    change |A-C| ≤ _
    change |A-B| ≤ _ at hb
    change |B-C| ≤ _ at hg
    calc
      |A-C| ≤ |A-B|+|B-C| := by
        rw [show A-C=(A-B)+(B-C) by ring]
        exact abs_add_le _ _
      _ ≤ 2*(n : ℝ)*ε*Q+2*ε*Q := add_le_add hb hg
      _ = _ := by push_cast; ring

end Routes
end BlockFlow.Applications.Circuit.Precision
