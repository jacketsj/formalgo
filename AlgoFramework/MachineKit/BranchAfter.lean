import MachineKit.KernelRegion

/-! # Branch after reading a represented row

A caller can fetch a row with its own moving implementation,
test fields in the unpacked row, then discard just the fetched
copy before entering the selected arm. The two extra actions
fit a uniform factor on the original branch cost.
-/

namespace MachineKit.Control.KernelRegion
open Engine

variable {A B D : Type} (read : A → D) (test : D → Prop)

def fetch (x : A) := (read x,x)

def inspect (p q : Kernel A B) :=
  (Kernel.act (fetch read)).thenDo (Kernel.branch (fun z : D × A => test z.1)
    ((Kernel.act Prod.snd).thenDo p) ((Kernel.act Prod.snd).thenDo q))

-- Sketch: Insert the fetch and projection around the same
-- branch test. Both arms receive the unchanged input.
theorem inspect_expands (p q : Kernel A B) :
    Kernel.Expansion (Kernel.branch (fun x => test (read x)) p q) (inspect read test p q) 3 where
  run := by
    intro x y k h
    rcases h with ⟨hg,i,hp,rfl⟩ | ⟨hg,i,hq,rfl⟩
    · refine ⟨1+(1+(1+i)),⟨fetch read x,1,1+(1+i),⟨rfl,rfl⟩,?_,rfl⟩,by omega⟩
      exact Or.inl ⟨hg,1+i,⟨x,1,i,⟨rfl,rfl⟩,hp,rfl⟩,rfl⟩
    · refine ⟨1+(1+(1+i)),⟨fetch read x,1,1+(1+i),⟨rfl,rfl⟩,?_,rfl⟩,by omega⟩
      exact Or.inr ⟨hg,1+i,⟨x,1,i,⟨rfl,rfl⟩,hq,rfl⟩,rfl⟩

def branchAfter [Layout A] [Layout B] [Layout D] {p q : Kernel A B}
    (load : KernelRegion (Kernel.act (fetch read)))
    (probe : CheckedProbe (fun z : D × A => test z.1))
    (drop : KernelRegion (Kernel.act (Prod.snd : D × A → A)))
    (a : KernelRegion p) (b : KernelRegion q) :
    KernelRegion (Kernel.branch (fun x => test (read x)) p q) :=
  (load.thenDo (.branch probe (drop.thenDo a) (drop.thenDo b))).expand
    (inspect_expands read test p q)

end MachineKit.Control.KernelRegion
