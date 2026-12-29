import BlockFlow.Impl.Level.WordRecursiveCost
import BlockFlow.Impl.Level.WordSourceReplay
import BlockFlow.Impl.Level.WordControllerRegion

/-! Near-linear work of the actual complete physical level.
For a uniform compact node price, the number of original
vertices and edges enters only through their total incidence
mass. The previous family overlap, key logarithm and public
depth are separate factors. -/
namespace BlockFlow.Impl.Level.WordController

open Engine MachineKit.Control BlockFlow.Gen BlockFlow.Gen.IncidentPack
open BlockFlow.Impl.PackedGraph BlockFlow.Approx.Level BlockFlow.Impl.CMGGame

variable {n m L : Nat} {G : Digraph n m} {cuts : List (Finset (Fin n))}
variable {raw : WordVisit.NodeInput → WordVisit.NodeOutput} {node : Level.NodeCall (Ret ℚ) ℚ n m}

def levelAllowance (n m u L H A : Nat) : Nat :=
  6*n+H+14+sourceUnitPrice n u L A*(1+(3*H+1)*(n+2*m))

theorem work_source_le (p : Algorithm raw) {x : Level.Input ℚ G cuts L}
    (hx : x.inc=Incidence.make G) {c : WordVisit.Control} (hn : NodeReplay raw node x c)
    (hl : WordVisit.NodeLive raw) {A : Nat} (hp : NodePriced p x c A)
    (hc : 2^LocalSetupWords.depth c ≤ LocalSetupWords.cap c) (xs : List Nat) (i : Nat) :
    work p (levelWords x c xs i) ≤ levelAllowance n m cuts.length L (LocalSetupWords.depth c) A := by
  let d := LocalSetupWords.depth c
  let seed := List.replicate n 0
  let u := levelWords x c xs i
  have h := recursiveCharge_source_le p hx hn hp d (List.finRange n) (List.nodup_finRange n)
    (Scratch.empty n) xs i seed 0 1 (by decide) (by rw [one_mul]; exact hc)
  have he : dataWords x c xs i (Scratch.empty n) seed=(u,(seed,seed),seed) := by
    unfold dataWords
    rw [root_scratch]
    rfl
  rw [he,ParentWords.finRange_values] at h
  simp only [Level.mass,List.toFinset_finRange,vertexFee_sum] at h
  have hw := work_le_recursiveCharge p hl u
  change work p u ≤ initWork u+recursiveCharge p d (u,(seed,seed),seed) (List.range n) 0 1+2 at hw
  have hi : initWork u=6*n+d+12 := rfl
  rw [hi] at hw
  change work p u ≤ 6*n+d+14+sourceUnitPrice n cuts.length L A*(1+(3*d+1)*(n+2*m))
  omega

/-- The verified callable region has this same exact meter. -/
theorem region_source_le (r : VerifiedRegion raw) {x : Level.Input ℚ G cuts L}
    (hx : x.inc=Incidence.make G) {c : WordVisit.Control} (hn : NodeReplay raw node x c)
    (hl : WordVisit.NodeLive raw) {A : Nat} (hp : NodePriced r.plan x c A)
    (hc : 2^LocalSetupWords.depth c ≤ LocalSetupWords.cap c) (xs : List Nat) (i : Nat) :
    (region r hl).plan.cost (levelWords x c xs i) ≤
      levelAllowance n m cuts.length L (LocalSetupWords.depth c) A := by
  change work r.plan (levelWords x c xs i) ≤ _
  exact work_source_le r.plan hx hn hl hp hc xs i

theorem sourceUnitPrice_mono (n : Nat) {u u' L L' A A' : Nat}
    (hu : u≤u') (hL : L≤L') (hA : A≤A') :
    sourceUnitPrice n u L A ≤ sourceUnitPrice n u' L' A' := by
  have hk : NaturalPackedParent.keyPrice n u ≤ NaturalPackedParent.keyPrice n u' := by
    unfold NaturalPackedParent.keyPrice
    rw [Nat.log2_eq_log_two,Nat.log2_eq_log_two]
    exact Nat.add_le_add_right (Nat.log_mono_right
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right hu 1))) _
  unfold sourceUnitPrice NaturalPackedParent.localCoefficient
  gcongr

theorem levelAllowance_mono (n m : Nat) {u u' L L' H H' A A' : Nat}
    (hu : u≤u') (hL : L≤L') (hH : H≤H') (hA : A≤A') :
    levelAllowance n m u L H A ≤ levelAllowance n m u' L' H' A' := by
  have hk := sourceUnitPrice_mono n hu hL hA
  unfold levelAllowance
  gcongr

end BlockFlow.Impl.Level.WordController
