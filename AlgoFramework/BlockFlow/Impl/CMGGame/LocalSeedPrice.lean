import BlockFlow.Impl.CMGGame.LocalSeedExact
import BlockFlow.Impl.CMGGame.LocalScalePrice
import BlockFlow.Impl.CMGPrep.RationalWeightsBound

/-! The actual local history allocation is proportional to its
round bound times its sparse stride. Degree preparation and the
single canonical reduction of padded degrees are linear in local
edges/vertices and the magnitude bit allowance. -/

namespace BlockFlow.Impl.CMGGame.LocalSeedWords
open Engine Engine.RationalWords BlockFlow.Gen BlockFlow.Spec
open BlockFlow.Impl.CMGPrep NaturalDegree LocalSetupWords

variable {n m : Nat} (G : Digraph n m) (ctl : Control) (u : Fin m → Nat)
    (P : Fin n → Nat) (on : Fin n → Bool) (sh : Shared)

-- Sketch: The exact padded degree scan retains the original grid
-- and uniform magnitude. Convert its common-grid cells once, then
-- allocate the fixed-stride history for all public rounds.
theorem seed_sparse (b M : Nat) (hD : 0<LocalSetupWords.D ctl)
    (hc : ∀ e, GridBound (LocalSetupWords.D ctl) M (numValue (LocalSetupWords.D ctl) (u e)))
    (hb : LocalSetupWords.D ctl*degreeMass m M≤2^b) (hn : n+3≤2^b) :
    work (sourceInput G ctl u P on sh)≤1000*(b+T ctl+1)*(n+m+1) := by
  let D := LocalSetupWords.D ctl
  let I := sourceInput G ctl u P on sh
  let ys := (NaturalWeightsWords.output (NaturalWeightsWords.source G D u P on)).2.2.1
  obtain ⟨p,hp,_,hrows,_⟩ := NaturalWeightsWords.weights_exact G D hD u P on
  have hpad := (weightsM_bound G (numValue D ∘ u) P on hc hD).2 p hp
  have hlen : ys.length=n := by simpa using congrArg List.length hrows
  have hDb : D≤2^b := (Nat.le_mul_of_pos_right _ (by unfold degreeMass; omega)).trans hb
  have hy : ∀ y∈ys,y≤2^b := by
    intro y hy
    have hm : numValue D y∈ys.map (numValue D) := List.mem_map.mpr ⟨y,hy,rfl⟩
    change ys.map (numValue D)=List.ofFn p.padded at hrows
    rw [hrows] at hm
    obtain ⟨v,hv⟩ := List.mem_ofFn.mp hm
    have hh : |numValue D y|≤degreeMass m M := by rw [← hv]; exact (hpad.padded v).2
    exact (NaturalCapsWords.numerator_le hD hh).trans hb
  have hprice := NaturalCapsWords.capWork_sparse D b ys hDb hy (by rwa [hlen])
  rw [hlen] at hprice
  change 6*m+10*n+30+NaturalCapsWords.capWork (D,ys)+
    (T ctl+(m+2*n)*T ctl+3)+4*n+10≤_
  calc
    _ ≤ 6*m+10*n+30+((36*(b+1)+64)*n+3)+(T ctl+(m+2*n)*T ctl+3)+4*n+10 := by omega
    _ ≤ _ := by
      generalize T ctl=t
      nlinarith only [Nat.zero_le n,Nat.zero_le m,Nat.zero_le b,Nat.zero_le t,Nat.zero_le (b*n),Nat.zero_le (b*m),Nat.zero_le (t*n),Nat.zero_le (t*m)]

end BlockFlow.Impl.CMGGame.LocalSeedWords
