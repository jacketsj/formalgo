import BlockFlow.Ipm.Nonlinear.Words.Runtime.Charged

/-! # Total source work for any supplied sequence of attempts -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime
open Engine Engine.FixedGrid Engine.FixedGrid.Storage
open BlockFlow.Rbcd BlockFlow.Rbcd.Budget BlockFlow.Ipm.Driver BlockFlow.Impl.Finite

variable {S : SaddleSystem} {z : Mutable} {n : ℕ}

open BlockFlow.Ipm.Nonlinear.Cap.Stored BlockFlow.Rbcd.SaddleSystem
variable {D K : ℕ} {t : Trial S D K}

variable {p : Program} {c : Charges}

noncomputable abbrev Installed.precision (h : Installed t p) := t.grid p.grid h.sampling

abbrev Installed.ready (h : Installed t p) :=
  Valid h.precision p.grid p.layout (CacheRep h.precision p.grid)

structure Funded (h : Installed t p) (c : Charges) (B R : ℕ) : Prop where
  block : ∀ z, h.ready z → z.1.2.2 < p.layout.stop → ∀ l : Fin (S.p+S.q), S.p ≤ l.val →
    ((handlers p.table p.grid p.block).chargedAct (p.fees c) p.layout S.p S.q z l).2 ≤ B
  residual : ∀ z, h.ready z → z.1.2.2 < p.layout.stop → c.residuals z ≤ R

noncomputable def Installed.attemptWork (h : Installed t p) (B R : ℕ) :=
  Reset.work p.initial +
  K*(tickFee p.layout + priceFee h.precision p.table p.layout) + p.fuel*B +
  R + S.N + S.p + 12

variable {B R : ℕ} {h : Installed t p}

theorem Funded.check (hc : Funded h c B R) (hz : h.ready z) :
    p.checkCost c z ≤ R + S.N + S.p + 6 := by
  unfold Program.checkCost
  split
  · omega
  · rename_i hs
    have hl := lt_of_not_ge hs
    have hr := hc.residual z hz hl
    have he := (h.residuals z hz.1 ⟨hz.2,hl⟩).length
    have hu := Check.bool_cost (p.threshold,p.residuals z)
    change Check.boolPlan.cost (p.threshold,p.residuals z) ≤ (p.residuals z).length+4+1 at hu
    omega

theorem Funded.attempt (hc : Funded h c B R) (g : Fin K → Draw D) :
    (p.chargedAttempt c g).2 + 2 ≤ h.attemptWork B R := by
  let f := handlers p.table p.grid p.block
  have hf := handlers_correct t h.sampling h.prediction h.table h.config h.block
  obtain ⟨hx,hz⟩ := h.initial.reset h.config.positive
  have hi : h.ready (Reset.reset p.initial) := ⟨hx,by rw [hz]; exact S.lo_neg⟩
  have hw := f.chargedRun_cost (p.fees c) p.layout S.p S.q
    (priceFee h.precision p.table p.layout) B h.ready
    (fun _ hy hl l => hf.keep_valid h.config hy hl l)
    (fun _ hy hl l hp => installed_price_cost h.config hy.1 hl p.table p.block c.block l hp)
    hc.block (List.ofFn g) (Reset.reset p.initial) p.fuel hi
  rw [List.length_ofFn] at hw
  have hreset := Reset.plan_cost p.initial
  unfold Program.chargedAttempt Installed.attemptWork
  rw [h.prices,h.blocks]
  dsimp only
  unfold f at hw
  split
  · omega
  · rename_i y he
    rw [Handlers.chargedRun_eq] at he
    have htest := hc.check (hf.run_valid h.config hi _ _ he)
    omega

theorem Funded.total (hc : Funded h c B R) (gs : List (Fin K → Draw D)) :
    (p.charged c gs).2 ≤ gs.length * h.attemptWork B R + 1 := by
  induction gs with
  | nil => simp [Program.charged]
  | cons g gs ih =>
    have ha := hc.attempt g
    rw [Program.charged,List.length_cons,Nat.add_mul,one_mul]
    dsimp only
    split <;> omega

end BlockFlow.Ipm.Nonlinear.Words.Runtime
