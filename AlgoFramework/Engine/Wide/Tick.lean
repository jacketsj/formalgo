import Engine.Wide.TransitionWork

/-! # A single represented transition

The source image gives both the actual arithmetic request and
the index of the only changed word. Even an indirect read uses
a capped address. The register itself remains available in full.
-/
namespace Engine.Wide.VM

abbrev frame (n z p L T : Nat) (q xs : List Nat) : State :=
  ((n,z,p,L,T,q),xs)

variable {L T n p : Nat} {q xs : List Nat} {f g : Nat → Nat}

theorem arguments_eq (h : Bank.Rep L (slots T) f xs) (hf : Fits L f)
    (r : Row) (hr : fetch q p = r) (hl : left r < slots T)
    (hs : source T r (min T (f (left r))) < slots T) :
    let a := f (left r)
    let b := f (source T r (min T a))
    arguments (frame n 0 p L T q xs) =
      ((tag r,literal r,L,Bits.encode L a,Bits.encode L b),
        xs,target T r (min T a),r,(n,0,p,L,T,q)) := by
  simp only [arguments,frame,issue,instruction,program,pc,width,hr,Bank.read_rep h _ hl,
    pointer,extent,Bank.decodeCapped,Bits.decode_encode (hf _),second,Bank.read_rep h _ hs,
    operands]

def Priced (a : Arithmetic) (K d : Nat) : Prop :=
  ∀ op c L u v, u < 2^L → v < 2^L → (op = 2 → v ≤ u) → calculate op c u v < 2^L →
    a.code.plan.cost (op,c,L,Bits.encode L u,Bits.encode L v) ≤ K*(L+1)^d

def fee (K d L : Nat) := 10*L+27+K*(L+1)^d

variable {z p' K d : Nat} {a : Arithmetic}

-- Sketch: Rewrite the two indexed reads before invoking the
-- arithmetic contract. Its result is the exact slice consumed
-- by the represented write, and its flag selects the next PC.
theorem tick (hp : Priced a K d) (h : Bank.Rep L (slots T) f xs)
    (hf : Fits L f) (he : Effect L T (fetch q p) f z p' g) :
    ∃ ys, step a (frame (n+1) 0 p L T q xs) = frame n z p' L T q ys ∧
      Bank.Rep L (slots T) g ys ∧
      (stepCode a).plan.cost (frame (n+1) 0 p L T q xs) ≤ fee K d L := by
  let r := fetch q p
  obtain ⟨hl,hs,ht,hu,hv,hz,hpc,hg⟩ := he
  let u := f (left r)
  let v := f (source T r (min T u))
  let i := target T r (min T u)
  let w := calculate (tag r) (literal r) u v
  have han := arguments_eq (n := n+1) h hf r (show fetch q p = r from rfl) hl hs
  have h₁ : u < 2^L := hf _
  have h₂ : v < 2^L := hf _
  have hc := a.exact_result (tag r) (literal r) L u v h₁ h₂ hu hv
  have hc' := hp (tag r) (literal r) L u v h₁ h₂ hu hv
  refine ⟨Bank.write (L,i,Bits.encode L w,xs),?_,?_,?_⟩
  · unfold step
    rw [han]
    dsimp only
    rw [hc,← hz,← hpc]
    rfl
  · rw [← hg]
    exact Bank.write_rep h ht w
  · rw [step_cost,han]
    exact Nat.add_le_add_left hc' _

end Engine.Wide.VM
