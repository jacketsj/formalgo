import MachineKit.QuoteInvariantLoop
import Engine.Call
import MachineKit.SizeLaws

/-! Regression for the explicit-invariant controller compiler.
The second state coordinate grows linearly; the accumulator grows
quadratically, by the current coordinate's magnitude on every call. -/

namespace InvariantLoopTest

open Engine MachineKit.Control Formalgo Formalgo.Lib.IR

abbrev State := Nat × Nat × Nat

def next (x : State) : State := (x.1-1,x.2.1+1,x.2.2+x.2.1+1)

def active (x : State) : Prop := 0 < x.1
instance : DecidablePred active := fun x => inferInstanceAs (Decidable (0 < x.1))

def body := Kernel.call next (fun _ => 1)

def actual : Algorithm next := Algorithm.act next

theorem implementation : Kernel.Expansion body actual.kernel 1 := by
  constructor
  intro x y k h
  obtain ⟨rfl,rfl⟩ := h
  exact ⟨1,⟨rfl,rfl⟩,by simp⟩

def initial (x : Nat × Nat) : State := (x.1,x.2,0)
def answer (x : State) : Nat := x.2.2

def result (x : Nat × Nat) : Nat := answer (next^[x.1] (initial x))

def work (x : Nat × Nat) : Nat := 3*x.1+3

private theorem loop_run (n a b : Nat) :
    (Kernel.loop active body).run (n,a,b) (next^[n] (n,a,b)) (3*n+1) := by
  induction n generalizing a b with
  | zero =>
    change (Kernel.loop active body).run (0,a,b) (0,a,b) 1
    exact Kernel.Repeat.stop (by simp [active])
  | succ n ih =>
    have h := ih (a+1) (b+a+1)
    have hstep : body.run (n+1,a,b) (n,a+1,b+a+1) 2 := by simp [body,Kernel.call,next]
    rw [Function.iterate_succ_apply]
    change (Kernel.loop active body).run (n+1,a,b) (next^[n] (n,a+1,b+a+1)) _
    rw [show 3*(n+1)+1=1+2+(3*n+1) by omega]
    exact Kernel.Repeat.step (by simp [active]) hstep h

theorem solves : (invariantController initial active body answer).Solves
    (fun x y => y=result x) work := by
  intro x
  have h : (Kernel.loop active body).Meets (initial x) (fun y => y = next^[x.1] (initial x))
      (3*x.1+1) := ⟨_,_,loop_run x.1 x.2 0,rfl,le_rfl⟩
  have he := (h.prepare initial).map (goal := fun y => y=result x) answer
    (fun y hy => by unfold result; rw [hy])
  exact he.weaken (fun _ h => h) (by unfold work; omega)

def quadraticEnvelope : Envelope where
  eval m i := (m+i+1)^2
  mono hm hi := Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add hm hi) 1) _
  covers m i := by
    have hm : m+i+1 ≤ (m+i+1)^2 := by
      simpa using Nat.pow_le_pow_right (show 1≤m+i+1 by omega) (show 1≤2 by decide)
    omega
  small := by
    intro A _ f g hf hg
    letI := hf
    letI := hg
    infer_instance

def loopBound : IterationBound body where
  cap := quadraticEnvelope
  inv m i x := x.1 < m ∧ x.2.1 < m+i+1 ∧ x.2.2 < (m+i+1)^2
  start := by
    intro m x hx
    have h₁ := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp hx).1
    have h₂ := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hx).2).1
    have h₃ := SizeOK.nat_iff.mp (SizeOK.pair_iff.mp (SizeOK.pair_iff.mp hx).2).2
    change x.1 < m at h₁
    change x.2.1 < m at h₂
    change x.2.2 < m at h₃
    refine ⟨h₁,by omega,?_⟩
    nlinarith
  step := by
    intro m k x y j hx hr
    obtain ⟨rfl,rfl⟩ := hr
    obtain ⟨ha,hb,hc⟩ := hx
    change x.1-1 < m ∧ x.2.1+1 < m+(k+1)+1 ∧ x.2.2+x.2.1+1 < (m+(k+1)+1)^2
    exact ⟨by omega,by omega,by nlinarith⟩
  fits := by
    intro m k x hm hx
    obtain ⟨ha,hb,hc⟩ := hx
    apply SizeOK.pair_iff.mpr
    refine ⟨SizeOK.nat_iff.mpr ?_,SizeOK.pair_iff.mpr ⟨SizeOK.nat_iff.mpr ?_,SizeOK.nat_iff.mpr hc⟩⟩
    · change x.1 < (m+k+1)^2
      nlinarith
    · change x.2.1 < (m+k+1)^2
      nlinarith

instance : Growth work := by unfold work; infer_instance

attribute [charge_atom] work

build_word compiled from (compile_invariant_loop(solves,implementation,loopBound))

#machine_check compiled

example : result (3,4)=18 := by decide

end InvariantLoopTest
