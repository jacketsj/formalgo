import BlockFlow.Ipm.Nonlinear.Native.Sampler.DescendStep

/-!
# Compute padded tree geometry on the real RAM

Starting with two padded leaves and one level, double the leaf
count and increment the level until the original count fits
strictly below it. This is exactly the existing STLeafStart
convention, including an empty tree. No mathematical logarithm
or power is supplied to the running program.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Geometry
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode NativeReal.RegisterProgram
open BlockFlow.Impl

structure Ready (s : State) (B S n k : Nat) : Prop where
  base : s 0=(B:ℝ)
  source : s 4=(S:ℝ)
  count : s 3=(n:ℝ)
  width : s 1=((2^k:Nat):ℝ)
  level : s 2=(k:ℝ)
  one : s 5=1
  two : s 6=2
  flag : s 8=if n<2^k then 1 else 0

def init : Lines :=
  [.literal 1 2, .literal 2 1, .literal 5 1, .literal 6 2, .binary 8 .less 3 1]

def grow : Lines :=
  [.binary 1 .mul 1 6, .binary 2 .add 2 5, .binary 8 .less 3 1]

def loop : LocalCode.Block := LocalCode.loop (8:Fin 16) 5 (emit grow)

def code : LocalCode.Block := LocalCode.seq (emit init) loop

-- Sketch: Start with two leaves and one level, then evaluate
-- the native comparison against the declared original count.
theorem initialized (s : State) (B S n : Nat)
    (hb : s 0=(B:ℝ)) (hs : s 4=(S:ℝ)) (hn : s 3=(n:ℝ)) :
    Ready (run init s) B S n 1 := by
  have hlt : (n:ℝ)<2 ↔ n<2 := by exact_mod_cast Iff.rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp +decide [init,Descend.read_step,Step.target,Step.value,evalOp,hb,hs,hn,hlt]

-- Sketch: Three native instructions double the exact leaf count,
-- advance the level, and calculate the next stopping flag.
theorem grown {s : State} {B S n k : Nat} (h : Ready s B S n k) :
    Ready (run grow s) B S n (k+1) := by
  have hlt : (n:ℝ)<(2:ℝ)^k*2 ↔ n<2^(k+1) := by
    rw [pow_succ]
    exact_mod_cast Iff.rfl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp +decide [grow,Descend.read_step,Step.target,Step.value,evalOp,
      h.base,h.source,h.count,h.width,h.level,h.one,h.two,
      hlt,Nat.cast_add,pow_succ]

-- Sketch: Before the existing prescribed level, the power of
-- two is at most n. The empty case has prescribed level one
-- and thus cannot occur under the strict inequality.
theorem width_before {n k : Nat} (hk : 1≤k) (hlt : k<STLevels n) : 2^k≤n := by
  have hn : n≠0 := by
    intro he
    subst n
    simp [STLevels] at hlt
    omega
  have hlevel : k≤Nat.log 2 n := by unfold STLevels at hlt; omega
  exact (Nat.pow_le_pow_right (by decide : 0<2) hlevel).trans (Nat.pow_log_le_self 2 hn)

-- Sketch: The stopping flag is false exactly before the required
-- padded geometry, and true at that geometry. Each growth body
-- has three instructions and each test one.
theorem loop_runs {s : State} {B S n k : Nat} (j : Nat) (hk : 1≤k)
    (hlevel : k+j=STLevels n) (h : Ready s B S n k) :
    ∃ v, Runs loop s v (4*j+1) ∧ Ready v B S n (STLevels n) := by
  induction j generalizing k s with
  | zero =>
    have he : k=STLevels n := by omega
    subst k
    have hf : s 8=s 5 := by rw [h.flag,h.one]; exact if_pos (n_lt_STLeafStart n)
    exact ⟨s,stop _ _ _ hf,h⟩
  | succ j ih =>
    have hf : s 8≠s 5 := by
      rw [h.flag,h.one,if_neg (not_lt.mpr (width_before hk (by omega)))]
      norm_num
    obtain ⟨v,hv,hout⟩ := ih (k:=k+1) (by omega) (by omega) (grown h)
    refine ⟨v,?_,hout⟩
    simpa only [loop,show grow.length=3 by rfl,show 3+(4*j+1)+1=4*(j+1)+1 by omega]
      using more hf (emit_runs grow s) hv

-- Sketch: The actual initialization and bounded doubling loop
-- compute both geometry fields from the declared count. The
-- resulting region is independent of the runtime tree size.
theorem code_runs (s : State) (B S n : Nat)
    (hb : s 0=(B:ℝ)) (hs : s 4=(S:ℝ)) (hn : s 3=(n:ℝ)) :
    ∃ v, Runs code s v (4*(STLevels n-1)+6) ∧ Ready v B S n (STLevels n) := by
  have hL : 1≤STLevels n := by unfold STLevels; omega
  obtain ⟨v,hv,hout⟩ := loop_runs (STLevels n-1) (by decide) (by omega)
    (initialized s B S n hb hs hn)
  refine ⟨v,?_,hout⟩
  simpa only [code,show init.length=5 by rfl,show 5+(4*(STLevels n-1)+1)=4*(STLevels n-1)+6 by omega]
    using (emit_runs init s).seq hv

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Geometry
