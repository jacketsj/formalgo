import Mathlib.Tactic

/-! The scalar inequalities behind the fair-pair sparse budget.
Keep every input dimension and coefficient abstract. These
inequalities are independent of the physical routing compiler
and are instantiated by its exact meter definitions separately. -/
namespace BlockFlow.Impl.Fair.PairWords.SparseArithmetic

-- Ring normalization expands only these fixed-degree price polynomials.
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def span (n m L V E : Nat) := n+m+L+V+E+1

theorem rebuild_le (n m L V E j b : Nat) (hj : j≤b) :
    (j+1)*(5*(n+V)+18)+28*(n+V)+20*n+15*m+3*(V+E)+26*L+181 ≤
      300*(b+1)*span n m L V E := by
  have h := Nat.mul_le_mul_right (5*(n+V)+18) (Nat.add_le_add_right hj 1)
  calc
    _ ≤ (b+1)*(5*(n+V)+18)+28*(n+V)+20*n+15*m+3*(V+E)+26*L+181 := by omega
    _ ≤ _ := by unfold span; ring_nf; omega

theorem volume_le (n m L V E : Nat) :
    m+n+(L+1)+2*(n+V)+1 ≤ 3*span n m L V E := by unfold span; omega

theorem route_le {Z B V E W k b : Nat}
    (hb : B≤300*(b+1)*Z) (hv : V≤3*Z) (he : E≤Z) (hW : W≤b) (hk : k≤b) :
    B+(400*(W+1)*(V+E)+1200*(k+1)*(W+1)*V) ≤ 5500*(b+1)^2*Z := by
  have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 400 (Nat.add_le_add_right hW 1))
    (show V+E≤4*Z by omega)
  have h2 := Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul_left 1200 (Nat.add_le_add_right hk 1)) (Nat.add_le_add_right hW 1)) hv
  calc
    _ ≤ 300*(b+1)*Z+(400*(b+1)*(4*Z)+1200*(b+1)*(b+1)*(3*Z)) := by omega
    _ ≤ _ := by ring_nf; omega

private theorem outer_prepare_le (n m L V E W b : Nat) (hW : W≤b) :
    1+(24*(W+1)+3*n+78)+1+(7*(n+3*m+2*L+V+E)+43)+1 ≤
      200*(b+1)*span n m L V E := by
  have h := Nat.mul_le_mul_left 24 (Nat.add_le_add_right hW 1)
  calc
    _ ≤ 1+(24*(b+1)+3*n+78)+1+(7*(n+3*m+2*L+V+E)+43)+1 := by omega
    _ ≤ _ := by unfold span; ring_nf; omega

private theorem outer_advance_le (n m L V E W b : Nat) (hW : W≤b) :
    1+max (24*(W+1)+77+m*(24*(W+1)+75))
      (6*n+2*m*(24*(W+1)+75)+22) ≤ 250*(b+1)*span n m L V E := by
  have h := Nat.mul_le_mul_left 24 (Nat.add_le_add_right hW 1)
  have h1 := Nat.mul_le_mul_left m (Nat.add_le_add_right h 75)
  have h2 := Nat.mul_le_mul_left (2*m) (Nat.add_le_add_right h 75)
  have ha : 24*(W+1)+77+m*(24*(W+1)+75) ≤ 249*(b+1)*span n m L V E := by
    calc
      _ ≤ 24*(b+1)+77+m*(24*(b+1)+75) := by omega
      _ ≤ _ := by unfold span; ring_nf; omega
  have hb : 6*n+2*m*(24*(W+1)+75)+22 ≤ 249*(b+1)*span n m L V E := by
    calc
      _ ≤ 6*n+2*m*(24*(b+1)+75)+22 := by omega
      _ ≤ _ := by unfold span; ring_nf; omega
  have hc := max_le ha hb
  have hs : 1≤(b+1)*span n m L V E := by
    apply Nat.succ_le_of_lt
    unfold span
    positivity
  rw [show 250*(b+1)*span n m L V E=249*(b+1)*span n m L V E+(b+1)*span n m L V E by ring]
  omega

/-- One complete outer step, with its actual setup, copies,
route and post-response scans. -/
theorem outer_step_le (n m L V E W route b : Nat) (hW : W≤b)
    (hr : route≤5500*(b+1)^2*span n m L V E) :
    let prep := 1+(24*(W+1)+3*n+78)+1+(7*(n+3*m+2*L+V+E)+43)+1
    let advance := 1+max (24*(W+1)+77+m*(24*(W+1)+75))
      (6*n+2*m*(24*(W+1)+75)+22)
    (m*(120*(W+1)+401)+42)+(1+max 1 (prep+(route+1+advance+1))) ≤
      10000*(b+1)^2*span n m L V E := by
  intro prep advance
  have hp : prep≤200*(b+1)*span n m L V E := outer_prepare_le n m L V E W b hW
  have ha : advance≤250*(b+1)*span n m L V E := outer_advance_le n m L V E W b hW
  have h := Nat.mul_le_mul_left 120 (Nat.add_le_add_right hW 1)
  have h1 := Nat.mul_le_mul_left m (Nat.add_le_add_right h 401)
  have hbase : m*(120*(W+1)+401)+42≤600*(b+1)*span n m L V E := by
    calc
      _ ≤ m*(120*(b+1)+401)+42 := by omega
      _ ≤ _ := by unfold span; ring_nf; omega
  have hmax : max 1 (prep+(route+1+advance+1))≤prep+route+advance+3 := by omega
  calc
    _ ≤ 600*(b+1)*span n m L V E+200*(b+1)*span n m L V E+
        5500*(b+1)^2*span n m L V E+250*(b+1)*span n m L V E+4 := by omega
    _ ≤ _ := by unfold span; ring_nf; omega

private theorem correction_prepare_le (n m L V E W b : Nat) (hW : W≤b) :
    let t := 24*(W+1)+75
    1+(m+1+(2*m+3)+1+(m*t+3)+1)+1+(7*(2*n+m+2*L+V+E)+38)+1+(m+1+(2*m+3))+1 ≤
      200*(b+1)*span n m L V E := by
  intro t
  have ht : t≤24*(b+1)+75 := by unfold t; omega
  have h := Nat.mul_le_mul_left m ht
  calc
    _ ≤ 1+(m+1+(2*m+3)+1+(m*(24*(b+1)+75)+3)+1)+1+
        (7*(2*n+m+2*L+V+E)+38)+1+(m+1+(2*m+3))+1 := by omega
    _ ≤ _ := by unfold span; ring_nf; omega

private theorem correction_update_le (n m L V E W g b : Nat) (hW : W≤b) (hg : g≤b) :
    let t := 24*(W+1)+75
    let u := 24*(g+1)+75
    2+(3*(m+n)+2*m*u+n*t+18)+1+(m*t+3)+1+(t+1) ≤
      600*(b+1)*span n m L V E := by
  intro t u
  have ht : t≤24*(b+1)+75 := by unfold t; omega
  have hu : u≤24*(b+1)+75 := by unfold u; omega
  have h1 := Nat.mul_le_mul_left (2*m) hu
  have h2 := Nat.mul_le_mul_left n ht
  have h3 := Nat.mul_le_mul_left m ht
  calc
    _ ≤ 2+(3*(m+n)+2*m*(24*(b+1)+75)+n*(24*(b+1)+75)+18)+
        1+(m*(24*(b+1)+75)+3)+1+(24*(b+1)+75+1) := by omega
    _ ≤ _ := by unfold span; ring_nf; omega

/-- One complete correction step, at its actual endpoint guard
width and the common routing cap. -/
theorem correction_step_le (n m L V E W g route b : Nat) (hW : W≤b) (hg : g≤b)
    (hr : route≤5500*(b+1)^2*span n m L V E) :
    let t := 24*(W+1)+75
    let u := 24*(g+1)+75
    let prep := 1+(m+1+(2*m+3)+1+(m*t+3)+1)+1+(7*(2*n+m+2*L+V+E)+38)+1+(m+1+(2*m+3))+1
    let upd := 2+(3*(m+n)+2*m*u+n*t+18)+1+(m*t+3)+1+(t+1)
    prep+route+(1+max (upd+1) 1)≤10000*(b+1)^2*span n m L V E := by
  intro t u prep upd
  have hp : prep≤200*(b+1)*span n m L V E := correction_prepare_le n m L V E W b hW
  have hu : upd≤600*(b+1)*span n m L V E := correction_update_le n m L V E W g b hW hg
  have hmax : max (upd+1) 1=upd+1 := max_eq_left (by omega)
  rw [hmax]
  calc
    _ ≤ 200*(b+1)*span n m L V E+5500*(b+1)^2*span n m L V E+
        600*(b+1)*span n m L V E+2 := by omega
    _ ≤ _ := by unfold span; ring_nf; omega

/-- Finalization uses one balance scan, three guarded scalar
actions and local vertex/edge allocations. -/
theorem finalize_prepare_le (n m L V E W b : Nat) (hW : W≤b) :
    let t := 24*(W+1)+75
    let f := 24*(W+1)+74
    (n+1+(2*n+3)+1+2+((2*m+n)*t+8*m+6*n+28))+
      (1+(1+(f+f)+1+f+1))+(n+1+(m+1+(2*m+3)))+1 ≤
      1000*(b+1)*span n m L V E := by
  intro t f
  have ht : t≤24*(b+1)+75 := by unfold t; omega
  have hf : f≤24*(b+1)+74 := by unfold f; omega
  have hprod := Nat.mul_le_mul_left (2*m+n) ht
  calc
    _ ≤ (n+1+(2*n+3)+1+2+((2*m+n)*(24*(b+1)+75)+8*m+6*n+28))+
        (1+(1+((24*(b+1)+74)+(24*(b+1)+74))+1+(24*(b+1)+74)+1))+
        (n+1+(m+1+(2*m+3)))+1 := by omega
    _ ≤ _ := by unfold span; ring_nf; omega

theorem finalize_leaf_le (n m L V E W b : Nat) (hW : W≤b) :
    let t := 24*(W+1)+75
    1+(1+(3*m+n*(t+1)+8)+1+(m*t+3)+1) ≤
      300*(b+1)*span n m L V E := by
  intro t
  have ht : t≤24*(b+1)+75 := by unfold t; omega
  have h1 := Nat.mul_le_mul_left n (Nat.add_le_add_right ht 1)
  have h2 := Nat.mul_le_mul_left m ht
  calc
    _ ≤ 1+(1+(3*m+n*(24*(b+1)+75+1)+8)+1+(m*(24*(b+1)+75)+3)+1) := by omega
    _ ≤ _ := by unfold span; ring_nf; omega

theorem finalize_rescale_le (n m L V E W b : Nat) (hW : W≤b) :
    let t := 24*(W+1)+75
    let f := 24*(W+1)+74
    f+f+f+1+(m*t+3)+1+(m+1+(2*m+3)+1+(m*t+3)+1)+1 ≤
      1000*(b+1)*span n m L V E := by
  intro t f
  have ht : t≤24*(b+1)+75 := by unfold t; omega
  have hf : f≤24*(b+1)+74 := by unfold f; omega
  have h1 := Nat.mul_le_mul_left m ht
  calc
    _ ≤ (24*(b+1)+74)+(24*(b+1)+74)+(24*(b+1)+74)+1+
        (m*(24*(b+1)+75)+3)+1+(m+1+(2*m+3)+1+(m*(24*(b+1)+75)+3)+1)+1 := by omega
    _ ≤ _ := by unfold span; ring_nf; omega

theorem final_le {Z d b prep step leaf rescale : Nat} (hZ : 1≤Z) (hd : d≤b)
    (hp : prep≤1000*(b+1)*Z) (hs : step≤10000*(b+1)^2*Z)
    (hl : leaf≤300*(b+1)*Z) (hr : rescale≤1000*(b+1)*Z) :
    prep+(d*(step+3)+1+leaf+(1+(1+rescale+1)))≤15000*(b+1)^3*Z := by
  have hstep := Nat.mul_le_mul hd (Nat.add_le_add_right hs 3)
  calc
    _ ≤ 1000*(b+1)*Z+b*(10000*(b+1)^2*Z+3)+1+300*(b+1)*Z+
        (1+(1+1000*(b+1)*Z+1)) := by omega
    _ ≤ _ := by
      have hb : b≤b*Z := Nat.le_mul_of_pos_right _ (by omega)
      have hb2 : b*b≤b*b*Z := Nat.le_mul_of_pos_right _ (by omega)
      ring_nf at hb hb2 ⊢
      omega

theorem pair_budget_le {n m L V E W B l v N b step final : Nat}
    (hW : W≤b) (hB : B≤b) (hl : l≤b) (hv : v≤b) (hN : N≤b)
    (hs : step≤10000*(b+1)^2*span n m L V E)
    (hf : final≤15000*(b+1)^3*span n m L V E) :
    1+(100*W+4*B+10*max l v+400)+1+
      ((N*(step+3)+1000*(n+m+1)*(W+l+1)+1)+(final+1))+
      (7*(m+2*L+V+E)+32)+2 ≤ 50000*(b+1)^3*span n m L V E := by
  have hm : max l v≤b := max_le hl hv
  have hstep := Nat.mul_le_mul hN (Nat.add_le_add_right hs 3)
  have hfront := Nat.mul_le_mul_left (1000*(n+m+1)) (show W+l+1≤2*b+1 by omega)
  calc
    _ ≤ 1+(100*b+4*b+10*b+400)+1+
        ((b*(10000*(b+1)^2*span n m L V E+3)+1000*(n+m+1)*(2*b+1)+1)+
          (15000*(b+1)^3*span n m L V E+1))+(7*(m+2*L+V+E)+32)+2 := by omega
    _ ≤ _ := by unfold span; ring_nf; omega

end BlockFlow.Impl.Fair.PairWords.SparseArithmetic
