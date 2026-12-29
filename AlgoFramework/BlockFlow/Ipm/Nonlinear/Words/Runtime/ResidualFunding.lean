import BlockFlow.Ipm.Nonlinear.Words.Runtime.CombinedWords
import BlockFlow.Ipm.Nonlinear.Words.Runtime.PrimalWords.Live
import BlockFlow.Ipm.Nonlinear.Words.Runtime.CallSetup

/-! # Funding the installed residual provider
The F evaluation pays its supplied price. The combined scan then
pays the verified sparse work and final array concatenation, with a
constant allowance for framing the evaluation and its result. The
widths concern the actual F estimate and represented live state. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Impl.Finite
open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Rbcd.SaddleSystem Finset

variable {S : SaddleSystem} {D K n : Nat} {t : Trial S D K}
    {q : Precision t} {a : Layout} {z : Mutable} {pt : PriceTable}

namespace CombinedWords

/-- Source count of the two scans, including the copied residual
array and both constant frame operations. -/
def sparseFee (S : SaddleSystem) (nnz L U V : Nat) : Nat :=
  2*nnz+S.N*(4*L+4*U+35)+S.p*(4*L+4*V+30)+18

theorem work_canonical (ha : Config q n a) (hp : pt.Rep t n)
    (hz : Retained q n a (CacheRep q n) z) (hl : Live S n a z)
    (fs : List Parts) {A : ℝ} (hF : ∀ c : Fin S.N, |value n (Storage.read fs c.val)|≤A) :
    work ((PrimalTable.canonical S n,n,truncateReal n S.mu,z,fs),pt) ≤
      sparseFee S (PrimalTable.canonical S n).2.length (ResidualWords.LiveCost.levelBits q)
        (PrimalWords.LiveCost.rawBits q n A) (ResidualWords.LiveCost.rawBits q n) := by
  have hu := PrimalWords.LiveCost.work_canonical ha hz hl fs hF
  have hv := ResidualWords.LiveCost.work_live ha hp hz hl
  rw [work_eq]
  have hcount : PrimalWords.count (PrimalTable.canonical S n,n,truncateReal n S.mu,z,fs)=S.N :=
    (PrimalTable.canonical_rep S n).length
  have hprice : ResidualWords.count (pt,n,z)=S.p := hp.cols
  change PrimalWords.work (PrimalTable.canonical S n,n,truncateReal n S.mu,z,fs)+ResidualWords.work (pt,n,z)+
    3*(PrimalWords.count (PrimalTable.canonical S n,n,truncateReal n S.mu,z,fs)+ResidualWords.count (pt,n,z))+8≤_
  rw [hcount,hprice]
  unfold sparseFee
  calc
    _ ≤ (2*(PrimalTable.canonical S n).2.length+S.N*(4*ResidualWords.LiveCost.levelBits q+4*PrimalWords.LiveCost.rawBits q n A+32)+5)+
      (S.p*(4*ResidualWords.LiveCost.levelBits q+4*ResidualWords.LiveCost.rawBits q n+27)+5)+3*(S.N+S.p)+8 := by omega
    _ = _ := by ring

theorem sparseFee_mono (S : SaddleSystem) {nnz N L B U C V E : Nat}
    (hn : nnz≤N) (hl : L≤B) (hu : U≤C) (hv : V≤E) :
    sparseFee S nnz L U V≤ sparseFee S N B C E := by
  unfold sparseFee
  have hp := Nat.mul_le_mul_left S.N (show 4*L+4*U+35≤4*B+4*C+35 by omega)
  have hq := Nat.mul_le_mul_left S.p (show 4*L+4*V+30≤4*B+4*E+30 by omega)
  omega

end CombinedWords

namespace Setup

noncomputable def residualInput (t : Trial S D K) (n : Nat) (f : FinalCheck.Provider) (z : Mutable) : CombinedWords.Input :=
  ((PrimalTable.canonical S n,n,truncateReal n S.mu,z,f z),PriceTable.ofGrid t n)

/-- Installed residual billing is the evaluation charge followed by
actual combined word work, plus two constant frame events. -/
noncomputable def charges (t : Trial S D K) (n : Nat) (f : FinalCheck.Provider)
    (blockWork : Mutable → Nat → Nat) (fWork : Mutable → Nat) : Charges :=
  ⟨blockWork,fun z => fWork z+CombinedWords.work (residualInput t n f z)+2⟩

theorem residualInput_eq (t : Trial S D K) (n : Nat) (f : FinalCheck.Provider)
    (block : BlockHandler) (z : Mutable) :
    CombinedWords.output (residualInput t n f z) =
      (program t n (PrimalTable.canonical S n) block f).residuals z := rfl

variable {block : BlockHandler} {f : FinalCheck.Provider}
    {blockWork : Mutable → Nat → Nat} {fWork : Mutable → Nat}
    (hi : Installed t (program t n (PrimalTable.canonical S n) block f))

-- The bounds N,L,U,V can be chosen from any public width envelope.
-- The explicit F estimate bound A is separate from its work bound F.
theorem residual_funded {F N L U V : Nat} {A : ℝ}
    (hn : (PrimalTable.canonical S n).2.length≤N)
    (hL : ResidualWords.LiveCost.levelBits hi.precision≤L)
    (hU : PrimalWords.LiveCost.rawBits hi.precision n A≤U)
    (hV : ResidualWords.LiveCost.rawBits hi.precision n≤V)
    (hF : ∀ z, hi.ready z → z.1.2.2<(program t n (PrimalTable.canonical S n) block f).layout.stop →
      ∀ c : Fin S.N, |value n (Storage.read (f z) c.val)|≤A)
    (hwork : ∀ z, hi.ready z → z.1.2.2<(program t n (PrimalTable.canonical S n) block f).layout.stop → fWork z≤F)
    {z : Mutable} (hz : hi.ready z)
    (hl : z.1.2.2<(program t n (PrimalTable.canonical S n) block f).layout.stop) :
    (charges t n f blockWork fWork).residuals z≤F+CombinedWords.sparseFee S N L U V+2 := by
  have hw := CombinedWords.work_canonical hi.config hi.table hz.1 ⟨hz.2,hl⟩ (f z) (hF z hz hl)
  have hm := CombinedWords.sparseFee_mono S hn hL hU hV
  change CombinedWords.work (residualInput t n f z)≤_ at hw
  have hf := hwork z hz hl
  change fWork z+CombinedWords.work (residualInput t n f z)+2≤_
  exact Nat.add_le_add_right (Nat.add_le_add hf (hw.trans hm)) _

/-- Combine the independent block-provider allowance with the
charged complete residual calculation. -/
theorem funded {B F N L U V : Nat} {A : ℝ}
    (hn : (PrimalTable.canonical S n).2.length≤N)
    (hL : ResidualWords.LiveCost.levelBits hi.precision≤L)
    (hU : PrimalWords.LiveCost.rawBits hi.precision n A≤U)
    (hV : ResidualWords.LiveCost.rawBits hi.precision n≤V)
    (hF : ∀ z, hi.ready z → z.1.2.2<(program t n (PrimalTable.canonical S n) block f).layout.stop →
      ∀ c : Fin S.N, |value n (Storage.read (f z) c.val)|≤A)
    (hwork : ∀ z, hi.ready z → z.1.2.2<(program t n (PrimalTable.canonical S n) block f).layout.stop → fWork z≤F)
    (hb : ∀ z, hi.ready z → z.1.2.2<(program t n (PrimalTable.canonical S n) block f).layout.stop →
      ∀ l : Fin (S.p+S.q), S.p≤l.val →
      ((handlers (PriceTable.ofGrid t n) n block).chargedAct (installedFees (PriceTable.ofGrid t n) n blockWork)
        (layout t n) S.p S.q z l).2≤B) :
    Funded hi (charges t n f blockWork fWork) B (F+CombinedWords.sparseFee S N L U V+2) :=
  ⟨hb,fun _ hz hl => residual_funded hi hn hL hU hV hF hwork hz hl⟩

end Setup
end BlockFlow.Ipm.Nonlinear.Words.Runtime
