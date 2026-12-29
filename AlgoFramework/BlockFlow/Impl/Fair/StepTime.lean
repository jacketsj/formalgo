import BlockFlow.Impl.Fair.StepPrice

/-! # Cut-independent price of a full physical step

Charge at most one extra occurrence per vertex and edge. Transpose
deduplication can only decrease the number of emitted memberships.
-/

namespace BlockFlow.Impl.Fair.StepWords
open Engine Engine.RationalWords BlockFlow.Spec BlockFlow.Gen WeightLoop
open MachineKit.Control

variable {n m L D d w l r : ℕ} (p : Data n m L) (a : IterationData ℚ n m)

namespace Data

def rebuild :=
  let v := n+p.rows.vertexSize
  ((n*(L+1+1)+(L+1)).log2+1)*(5*v+18)+28*v+
    20*n+15*m+3*(p.rows.vertexSize+p.rows.edgeSize)+26*L+181

def volume := m+n+(L+1)+2*(n+p.rows.vertexSize)+1

def routeCap := p.rebuild +
  (400*(p.W+1)*(p.volume+(m+p.rows.edgeSize)) +
    1200*(p.k+1)*(p.W+1)*p.volume)

def stepCap := p.fixedPrice p.routeCap

theorem rebuild_le :
    DynamicRoute.rebuild p.graph p.rows a.cut ≤ p.rebuild := by
  have h := extend_vertexSize p.graph p.rows a.cut
  unfold DynamicRoute.rebuild rebuild
  dsimp only
  gcongr

theorem volume_le : Solve.volume (p.job a).job ≤ p.volume := by
  have hv := extend_vertexSize p.graph p.rows a.cut
  have hm : Buckets.size (p.rows.extend p.graph a.cut).members ≤
      (p.rows.extend p.graph a.cut).vertexSize := Buckets.size_transpose_le _
  simp only [volume,Solve.volume,job,RoutingWords.Data.job,RoutingWords.extend]
  omega

end Data

theorem Live.time_le {p : Data n m L} {a : IterationData ℚ n m}
    (h : Live p a D d w l) (v : Valid p l r) :
    work (p.input a) ≤ p.stepCap := by
  have ht := DynamicRoute.time_le p.graph p.rows a.cut (p.demand a) (p.box a)
    p.base p.eta (p.D*2) p.B p.W p.k (h.solver v)
  have hr : DynamicRoute.work (p.request a) ≤ total DynamicRoute.work (p.request a) :=
    (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
  have he : (p.job a).rows.edgeSize ≤ m + p.rows.edgeSize :=
    extend_edgeSize p.graph p.rows a.cut
  have hu : RoutingWords.setupSize (p.job a) ≤ p.volume+(m+p.rows.edgeSize) :=
    Nat.add_le_add (p.volume_le a) he
  have hb : DynamicRoute.work (p.request a) ≤ p.routeCap := by
    refine (hr.trans ht).trans (Nat.add_le_add (p.rebuild_le a)
      (Nat.add_le_add (Nat.mul_le_mul_left _ hu) (Nat.mul_le_mul_left _ (p.volume_le a))))
  rw [h.price v,Data.stepCap]
  unfold Data.fixedPrice
  omega

end BlockFlow.Impl.Fair.StepWords
