import MachineKit.VerifiedCountdown
import MachineKit.VerifiedMoving

/-! # Assemble compiled regions against a specified kernel

A callback client can have its own verified path charge and
iteration invariant. Carry just the mobile implementation of
each kernel until the client supplies its final cost proof.
-/

namespace MachineKit.Control
open Engine

structure KernelRegion {A B : Type} [Layout A] [Layout B] (p : Kernel A B) where
  limit : Nat
  code : Mobile p limit

namespace KernelRegion
variable {A B C : Type} [Layout A] [Layout B] [Layout C]
    {p : Kernel A B} {q : Kernel B C}

def ofMobile {l : Nat} (c : Mobile p l) : KernelRegion p := ⟨l,c⟩

def thenDo (a : KernelRegion p) (b : KernelRegion q) : KernelRegion (p.thenDo q) :=
  ⟨max a.limit b.limit,(a.code.raiseLimit (le_max_left _ _)).thenDo
    (b.code.raiseLimit (le_max_right _ _))⟩

def first (a : KernelRegion p) (D : Type) [Layout D] [Formalgo.Code D Nat] :
    KernelRegion (p.first D) := ⟨a.limit,a.code.first D⟩

def branch {g : A → Prop} {r : Kernel A B} (t : CheckedProbe g)
    (a : KernelRegion p) (b : KernelRegion r) : KernelRegion (Kernel.branch g p r) :=
  ⟨max t.limit (max a.limit b.limit),Mobile.branch
    (t.code.raiseLimit (le_max_left _ _))
    (a.code.raiseLimit ((le_max_left _ _).trans (le_max_right _ _)))
    (b.code.raiseLimit ((le_max_right _ _).trans (le_max_right _ _)))⟩

def expand {r : Kernel A B} {k : Nat} (a : KernelRegion p)
    (e : Kernel.Expansion r p k) : KernelRegion r :=
  ⟨a.limit,a.code.expandSource e⟩

def loop {g : A → Prop} {body : Kernel A A} (t : CheckedProbe g)
    (a : KernelRegion body) (inv : IterationBound body) :
    KernelRegion (Kernel.loop g body) :=
  ⟨max t.limit a.limit,Mobile.loopBound (t.code.raiseLimit (le_max_left _ _))
    (a.code.raiseLimit (le_max_right _ _)) inv⟩

def verified [Formalgo.Code A Nat] {f : A → B}
    (a : KernelRegion p) (fee : A → Nat) (hg : Growth fee)
    (h : p.Solves (fun x y => y=f x) fee) : VerifiedRegion f :=
  ⟨⟨p,fee,h⟩,hg,a.limit,a.code⟩

end KernelRegion
end MachineKit.Control
