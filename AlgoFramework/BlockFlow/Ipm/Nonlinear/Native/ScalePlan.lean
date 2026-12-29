import BlockFlow.Ipm.Nonlinear.Native.Column
import BlockFlow.Ipm.Nonlinear.Setup.Scale

/-! # Indexed arithmetic for the input data scale

The edge pass accumulates the five-way maximum of the edge's
shifted capacity, coefficient, reciprocal coefficient and the two
reciprocal slacks. The final small expression combines this sum
with the supplied objective and numerical inputs. All comparisons
are native less instructions, returning zero or one.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Scale

open Engine NativeReal IndexedExpr IndexLoop

/-- Field expression for a maximum using the native comparison bit.
The expression has no data-dependent control graph. -/
def maximum (a b : IndexedExpr) : IndexedExpr :=
  .app .add a (.app .mul (.app .sub b a) (.app .less a b))

theorem computes_max {t : Memory} {R : ℕ → Prop} {a b : IndexedExpr} {x y : ℝ}
    (ha : Computes t R a x) (hb : Computes t R b y) : Computes t R (maximum a b) (max x y) := by
  have h := ha.add ((hb.sub ha).mul (Computes.app .less ha hb))
  have he : x+(y-x)*evalOp .less x y = max x y := by
    unfold evalOp
    by_cases hlt : x < y
    · rw [if_pos hlt,max_eq_right hlt.le]; ring
    · rw [if_neg hlt,max_eq_left (le_of_not_gt hlt)]; ring
  exact he ▸ h

def reciprocal (a : IndexedExpr) : IndexedExpr := .app .div (.lit 1) a

theorem computes_reciprocal {t : Memory} {R : ℕ → Prop} {a : IndexedExpr} {x : ℝ}
    (h : Computes t R a x) : Computes t R (reciprocal a) x⁻¹ := by
  have h' := Computes.app .div (.lit 1) h
  simpa only [reciprocal,evalOp,one_div] using h'

abbrev output (base : ℕ) : Segment := ⟨base,1⟩

def lo (r : ℕ) : IndexedExpr := column r (r+3)
def hi (r : ℕ) : IndexedExpr := column r (r+4)
def coeff (r : ℕ) : IndexedExpr := column r (r+5)
def flow (r : ℕ) : IndexedExpr := column r (r+6)

def edge (r : ℕ) : IndexedExpr :=
  maximum (maximum (.app .sub (hi r) (lo r)) (maximum (coeff r) (reciprocal (coeff r))))
    (maximum (reciprocal (.app .sub (flow r) (lo r))) (reciprocal (.app .sub (hi r) (flow r))))

def pointer (r : ℕ) : IndexedExpr := .reg (r+7)

def value (r : ℕ) : IndexedExpr := .app .add (.fetch (pointer r)) (edge r)

/-- The edge scan and final combining expression reuse the same
fixed scratch interval above the fourteen control cells. -/
def plan (r : ℕ) : Scatter.Plan where
  cursor := r
  temp := r+14
  capacity := 32
  pointer := pointer r
  value := value r
  gap := by omega
  fitsP := by simp [pointer,space]
  fitsV := by simp [value,pointer,edge,maximum,reciprocal,lo,hi,coeff,flow,column,space]

def edgeCode (r : ℕ) : Code := (plan r).initialize (r+7) (r+8)

/-- The supplied scalar objective is read through its own pointer,
which can reference the output of the native circuit interpreter. -/
def combine (r : ℕ) : IndexedExpr :=
  maximum (.lit 2)
    (maximum (maximum (maximum (.app .add (.reg (r+9)) (.reg (r+1))) (.reg (r+10)))
      (maximum (reciprocal (.reg (r+11))) (reciprocal (.reg (r+12)))))
      (maximum (.fetch (.reg (r+13))) (.fetch (pointer r))))

def combineCode (r : ℕ) : Code := IndexedExpr.assign (r+14) (pointer r) (combine r)

theorem combine_fits (r : ℕ) : 1+(combine r).space ≤ (plan r).capacity := by
  simp [plan,combine,maximum,reciprocal,pointer,space]

def code (r : ℕ) : Code := (edgeCode r).thenDo (combineCode r)

/-- Exact count of the native scan (including clearing) and final
assignment. The two expression sizes are fixed constants. -/
def fee (r m : ℕ) : ℕ := ((plan r).cost+2)*m+9+(pointer r).work+(combine r).work+1

private theorem maximum_work (a b : IndexedExpr) :
    (maximum a b).work = 3*a.work+2*b.work+4 := by
  simp only [maximum,work]
  omega

private theorem reciprocal_work (a : IndexedExpr) :
    (reciprocal a).work = a.work+2 := by simp [reciprocal,work]; omega

private theorem edge_work (r : ℕ) : (edge r).work = 383 := by
  simp only [edge,maximum_work,reciprocal_work,lo,hi,coeff,flow,column,work]

private theorem combine_work (r : ℕ) : (combine r).work = 593 := by
  simp only [combine,maximum_work,reciprocal_work,pointer,work]

theorem fee_eq (r m : ℕ) : fee r m = 390*m+604 := by
  simp only [fee,Scatter.Plan.cost,plan,value,pointer,work,edge_work,combine_work]

end BlockFlow.Ipm.Nonlinear.Native.Scale
