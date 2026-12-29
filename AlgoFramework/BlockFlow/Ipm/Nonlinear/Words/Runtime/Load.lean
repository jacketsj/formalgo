import BlockFlow.Ipm.Nonlinear.Words.Runtime.Selector
import Engine.NaturalMassTreeLoad

/-! # Initialize a represented sampler from integer masses -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Impl.Finite

variable {S : SaddleSystem} {z : Mutable} {n : ℕ}

open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Rbcd.SaddleSystem
variable {D K : ℕ} {t : Trial S D K}

open Engine.NaturalMassTree BlockFlow.Gen.NaturalSampler

theorem top_load {a : Layout} {q : Precision t} (hn : 0 < n)
    (hp : a.N = 2 ^ a.h) (hfit : S.p + S.q + S.p ≤ a.N)
    (ws : List ℕ) (hlen : ws.length = S.p + S.q + S.p)
    (hm : ∀ l : Fin (S.p + S.q + S.p),
      ((Storage.read ws l.val : ℕ) : ℝ) / (n:ℝ)^2 = q.mag.system.leafWeight 0 0 l) :
    ∃ w, Sampler.TopTreeRep q.mag.system ((n:ℝ)^2) w 0 0
      (a.h,a.N,load (a.h,a.N,ws)) := by
  let w := fun l : Fin (S.p + S.q + S.p) => Storage.read ws l.val
  have hw := load_valid (a.h,a.N,ws) hp (hlen.symm ▸ hfit)
  have he : Engine.NaturalMassTree.read ws = padded w := by
    funext l
    unfold Engine.NaturalMassTree.read padded
    rw [List.getD_eq_getElem?_getD]
    split
    · rfl
    · rw [List.getElem?_eq_none (by omega)]
      rfl
  rw [he] at hw
  refine ⟨w,by positivity,hp,hfit,?_,hm,hw⟩
  exact (load_length (a.h,a.N,ws)).symm.le

end BlockFlow.Ipm.Nonlinear.Words.Runtime
