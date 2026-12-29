import MachineKit.SliceIncrementRules

/-! When an initializer is bounded by live data, allocation itself
pays for the new length. Later writes may therefore start with a bound
on the complete new vector, including the as yet untouched suffix. -/
namespace MachineKit.Control.SliceIncrement
open Engine

variable {A : Type} [Layout A]

def fresh (keep live : A → A) (len init : A → Nat) (ok : Protected live init) :
    SliceIncrement keep live (fun z => (live z.1, z.2)) (Kernel.allocate len init) where
  delta := .linear 1
  sound := by
    intro m n x y k hm hmn hl _ hr
    obtain ⟨rfl, rfl⟩ := hr
    have hi := SizeOK.nat_iff.mp (ok.sound (hm.trans_le hmn) hl)
    refine SizeOK.pair_iff.mpr ⟨hl.widen (Nat.le_add_right _ _), ?_⟩
    refine SizeOK.list_iff.mpr ⟨by simp [Envelope.linear]; omega, ?_⟩
    intro v hv
    rw [(List.mem_replicate.mp hv).2]
    exact hi.trans_le (Nat.le_add_right _ _)

def freshRows (keep live : A → A) (len : A → Nat) :
    SliceIncrement keep live (fun z => (live z.1, z.2)) (Kernel.allocateRows Nat len) :=
  fresh keep live len (fun _ => 0) (Protected.zero live)

end MachineKit.Control.SliceIncrement
