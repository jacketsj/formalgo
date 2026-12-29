import BlockFlow.Impl.Services.TicketReady
import BlockFlow.Impl.Runtime.DispatchWork

/-!
# Structural ticket guarantee for the numerical runtime

Ticket preparation retains the exact ordered hierarchy member
lists. Specialize the all-path weighted-family bound to the static
runtime incidence weights. The known number of rows and sampled
retry tapes then supplies the unconditional runtime ticket contract.
-/

namespace BlockFlow.Impl.Services

open Engine BlockFlow.Approx.Level BlockFlow.Impl.Runtime BlockFlow.Impl.Hierarchy

variable {V : Type} [Inhabited V] {J K : ℕ}

/-- Convert the represented ticket's original family and generated
retry-list facts to the actual numerical runtime volume allowance. -/
-- Sketch: The family is assembled unchanged into the ticket. Sum
-- the runtime's degree weights using its sparse static layout.
theorem TicketReady.fits {a limit : ℕ} {t : Scope} {r : Online.Request V} {x : Ticket V}
    (hx : TicketReady a limit t r x) (b : Context V r.n r.m J K) (hs : b.Sparse) :
    x.Fits b (levelCountBound (Online.bound r.ell))
      (levelCountBound (Online.bound r.ell)*(r.n+r.m)) ((a+15)*r.ell) := by
  obtain ⟨f,d,gs,rfl,hf,hgs,_⟩ := hx
  intro hv
  obtain ⟨_,_,hcount,_,hw⟩ := hf
  have hsum : ∑ u, b.cutWeight u ≤ 2*r.n+5*r.m := by
    have he := b.cutWeight_sum
    have hi := hs.1
    omega
  refine ⟨hcount,?_,hgs.le⟩
  change familyWeight b.cutWeight f ≤ levelCountBound (Online.bound r.ell)*(2*r.n+5*r.m)
  exact (hw b.cutWeight).trans (Nat.mul_le_mul_left _ hsum)

end BlockFlow.Impl.Services
