import Engine.Completion

/-! Input-dependent bounds on every finite execution prefix. Fees can be
compared, combined and amortized without choosing a deterministic path. -/

namespace Engine.Dynamics
variable {I S O : Type*}

def Budget (d : Dynamics S O) (init : I → S) (fee : S → S → Nat) (cap : I → Nat) : Prop :=
  ∀ ⦃i t k⦄, d.Path fee (init i) t k → k ≤ cap i

variable {d e : Dynamics S O} {init : I → S} {f g : S → S → Nat} {cap total : I → Nat}

/-- Restrict a bound on all starting states to the chosen inputs. -/
theorem Bounded.fromInit {cap : S → Nat} (h : d.Bounded f cap) (init : I → S) :
    d.Budget init f (fun i => cap (init i)) :=
  fun _ _ _ p => h p

namespace Path

/-- The two charges are measured on the very same path. -/
private theorem splitAdd {s t : S} {k : Nat}
    (p : d.Path (fun x y => f x y + g x y) s t k) :
    ∃ i j, d.Path f s t i ∧ d.Path g s t j ∧ k = i + j := by
  induction p with
  | nil => exact ⟨0, 0, .nil _, .nil _, rfl⟩
  | @cons s t u n move _ ih =>
    obtain ⟨i, j, pf, pg, hk⟩ := ih
    exact ⟨f s t + i, g s t + j, .cons move pf, .cons move pg, by omega⟩

private theorem unscale {s t : S} {k : Nat} (c : Nat)
    (p : d.Path (fun x y => c * f x y) s t k) :
    ∃ n, d.Path f s t n ∧ k = c * n := by
  induction p with
  | nil => exact ⟨0, .nil _, by simp⟩
  | @cons s t u n move _ ih =>
    obtain ⟨m, path, rfl⟩ := ih
    exact ⟨f s t + m, .cons move path, by rw [Nat.mul_add]⟩

/-- Reprice a path while accounting for potential on its two endpoints.
The local comparison is required only along reachable edges. -/
private theorem reprice {s t start : S} {k : Nat}
    (p : d.Path g s t k) (reach : d.Reach start s) (credit : S → Nat)
    (localStep : ∀ x y, d.Reach start x → d.step x y →
      g x y + credit y ≤ f x y + credit x) :
    ∃ j, d.Path f s t j ∧ k + credit t ≤ j + credit s := by
  induction p with
  | nil => exact ⟨0, .nil _, Nat.le_refl _⟩
  | @cons s t u n move _ ih =>
    obtain ⟨j, path, htail⟩ := ih (reach.tail move)
    have hlocal := localStep s t reach move
    exact ⟨f s t + j, .cons move path, by omega⟩

end Path

namespace Budget

theorem refine (h : d.Budget init f cap) (sub : e.Refines d) : e.Budget init f cap :=
  fun _ _ _ p => h (p.refine sub)

theorem weaken (h : d.Budget init f cap) (le : ∀ i, cap i ≤ total i) :
    d.Budget init f total :=
  fun i _ _ p => Nat.le_trans (h p) (le i)

theorem add (h : d.Budget init f cap) (next : d.Budget init g total) :
    d.Budget init (fun s t => f s t + g s t) (fun i => cap i + total i) := by
  intro i t k p
  obtain ⟨j, l, pf, pg, rfl⟩ := Path.splitAdd p
  exact Nat.add_le_add (h pf) (next pg)

theorem scale (h : d.Budget init f cap) (c : Nat) :
    d.Budget init (fun s t => c * f s t) (fun i => c * cap i) := by
  intro i t k p
  obtain ⟨j, pf, rfl⟩ := Path.unscale c p
  exact Nat.mul_le_mul_left c (h pf)

/-- Change the fee while conserving the potential carried along the path.
The initial potential pays for the difference between the two fees. -/
theorem amortize (h : d.Budget init f cap) (φ : I → S → Nat)
    (localStep : ∀ i s t, d.Reach (init i) s → d.step s t →
      g s t + φ i t ≤ f s t + φ i s) :
    d.Budget init g (fun i => cap i + φ i (init i)) := by
  intro i t k p
  obtain ⟨j, path, hj⟩ := Path.reprice p .refl (φ i) (localStep i)
  have hc := h path
  change k ≤ cap i + φ i (init i)
  omega

theorem mono (h : d.Budget init f cap)
    (le : ∀ i s t, d.Reach (init i) s → d.step s t → g s t ≤ f s t) :
    d.Budget init g cap := by
  simpa only [Nat.add_zero] using h.amortize (fun _ _ => 0)
    (fun i s t reach move => by simpa only [Nat.add_zero] using le i s t reach move)

end Budget

namespace Tracks
variable {P : I → Nat → S → Prop} {tracked : S → S → Nat}

/-- A tracked prefix assertion can justify a potential decrease for a
different additive fee, not only for the original tracking measure. -/
theorem budget (h : d.Tracks init P tracked) (fee : S → S → Nat) (credit : I → S → Nat)
    (drop : ∀ i n s t, P i n s → d.step s t → fee s t + credit i t ≤ credit i s) :
    d.Budget init fee (fun i => credit i (init i)) := by
  intro i t k p
  have pay : ∀ {s t k}, d.Path fee s t k → ∀ {j}, d.Path tracked (init i) s j →
      k + credit i t ≤ credit i s := by
    intro s t k path
    induction path with
    | nil => intro _ _; simp
    | @cons s t u n move _ ih =>
      intro j prior
      have localPay := drop i j s t (h prior) move
      have next : d.Path tracked (init i) t (j + tracked s t) :=
        prior.append (.cons move (.nil _))
      have tailPay := ih next
      omega
  have hp := pay p (.nil _)
  change k ≤ credit i (init i)
  omega

theorem rounds (h : d.Tracks init P) (rank : I → S → Nat)
    (drop : ∀ i n s t, P i n s → d.step s t → rank i t < rank i s) :
    d.Budget init (fun _ _ => 1) (fun i => rank i (init i)) :=
  h.byRankFrom rank drop

end Tracks
end Engine.Dynamics
