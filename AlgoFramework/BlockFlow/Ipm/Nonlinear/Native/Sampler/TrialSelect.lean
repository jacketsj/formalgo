import BlockFlow.Ipm.Nonlinear.Native.Sampler.Selection

/-!
# Actual tape-to-axis sampler call

A separate sixteen-cell bit bank reads the next paired word
from the shared tape. Three native copies deliver its two words
and denominator to the selector. The complete native subroutine
returns the original sel2 axis and retains the physically
advanced tape cursor. All writes lie in a forty-eight-cell
workspace.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Selection
open Formalgo Engine Engine.NativeReal BlockFlow.Impl
open BlockFlow.Ipm.Nonlinear.Cache BlockFlow.Rbcd SaddleSystem

/-- Retained deterministic controls of the two-level sampler. -/
structure StaticInputs (s : Control) (Btop p q table : Nat) (B : ℝ) : Prop where
  tree : s 0=(Btop:ℝ)
  leaf : s 1=(STLeafStart (p+q+p):ℝ)
  levels : s 2=(STLevels (p+q+p):ℝ)
  rate : s 3=B
  prices : s 7=(p:ℝ)
  blocks : s 8=(q:ℝ)
  columns : s 9=(table:ℝ)

/-- Transfer only the actual decoded pair and denominator. -/
def deliver (r : Nat) : Engine.NativeReal.Code :=
  ((copy (r+4) (r+36)).thenDo (copy (r+5) (r+43))).thenDo (copy (r+6) (r+35))

def trialSelect (r : Nat) : Engine.NativeReal.Code :=
  (((Digits.pair (r+32)).thenDo (deliver r)).thenDo (select r))

-- Sketch: The three direct copies have disjoint destinations,
-- each in the outer selector. Their bit-bank sources are left
-- untouched, including the separately advanced tape cursor.
theorem deliver_runs (r : Nat) (t : Memory) (D x y : ℝ)
    (hD : t.read (r+36)=D) (hx : t.read (r+43)=x) (hy : t.read (r+35)=y) :
    ∃ u, (deliver r).Runs sem t u 3 ∧ u.read (r+4)=D ∧
      u.read (r+5)=x ∧ u.read (r+6)=y ∧
      PreservesOutside t u (fun a => a=r+4 ∨ a=r+5 ∨ a=r+6) := by
  let t₁ := t.write (r+4) D
  have h₁ : (copy (r+4) (r+36)).Runs sem t t₁ 1 := by
    simpa only [t₁,hD] using copy_runs t (r+4) (r+36)
  have hx' : t₁.read (r+43)=x := by simp [t₁,Tape.write,show r+43≠r+4 by omega,hx]
  let t₂ := t₁.write (r+5) x
  have h₂ : (copy (r+5) (r+43)).Runs sem t₁ t₂ 1 := by
    simpa only [t₂,hx'] using copy_runs t₁ (r+5) (r+43)
  have hy' : t₂.read (r+35)=y := by
    simp [t₂,t₁,Tape.write,show r+35≠r+4 by omega,show r+35≠r+5 by omega,hy]
  let u := t₂.write (r+6) y
  have h₃ : (copy (r+6) (r+35)).Runs sem t₂ u 1 := by
    simpa only [u,hy'] using copy_runs t₂ (r+6) (r+35)
  refine ⟨u,(h₁.thenDo h₂).thenDo h₃,?_,?_,?_,?_⟩
  · simp [u,t₂,t₁,Tape.write,show r+4≠r+5 by omega,show r+4≠r+6 by omega]
  · simp [u,t₂,Tape.write,show r+5≠r+6 by omega]
  · simp [u,Tape.write]
  · intro a ha
    simp [u,t₂,t₁,Tape.write,show a≠r+4 from fun h => ha (.inl h),
      show a≠r+5 from fun h => ha (.inr (.inl h)),show a≠r+6 from fun h => ha (.inr (.inr h))]

-- Sketch: Decode the actual reserved bit pair, deliver it with
-- three copies, then apply the physical two-level sampler and
-- the checked sel2 law. The bit-bank cursor survives every
-- subsequent selector write.
theorem trialSelect_spec (r : Nat) {S : SaddleSystem} {b K i lenTape cap Btop Btape : Nat}
    (a : Columns S.p) (data : Data ℝ S.N S.p S.q)
    (cols : Fin S.p → ColumnTree ℝ S.q)
    (st : BlockFlow.Ipm.Nonlinear.Cache.State ℝ S.N S.p S.q) {rvec vvec}
    (B : ℝ) (xs : List Nat) (j : Fin K) (s : Control) (bits : Sampler.State) (t : Memory)
    (hd : data.Rep S) (hc : ∀ j, (cols j).Rep S j) (hst : st.Rep S rvec vvec)
    (hRate : 0<B) (h : StaticInputs s Btop S.p S.q a.table B)
    (hB : r+48≤Btop) (ho : ColumnsOutside (r+16) a) (hT : r+48≤Btape)
    (ht : (workspace r).Rep s t) (hbits : (registers (r+32)).Rep bits t)
    (hb : bits 0=(Btape:ℝ)) (hcursor : bits 1=((i+j.val*(2*b):Nat):ℝ))
    (hw : bits 10=(b:ℝ)) (hfit : i+K*2*b≤lenTape)
    (htape : Digits.TapeRep Btape lenTape xs t)
    (hrep : HeapRep Btop (S.p+S.q+S.p) st.tree.tree t)
    (hcols : ColumnsRep a cols data.colTotal t) (hcap : ∀ j, (cols j).len≤cap) :
    let x := BlockFlow.Ipm.Nonlinear.Tape.trialAt xs i b K j
    ∃ u n, (trialSelect r).Runs sem t u n ∧
      n≤16*b+9*(STLevels (S.p+S.q+S.p)+STLevels cap)+122 ∧
      u.read (r+12)=(Descend.pickWord (S.sel2 B (2^b) rvec vvec x):ℝ) ∧
      u.read (r+33)=((i+(j.val+1)*(2*b):Nat):ℝ) ∧
      PreservesOutside t u (fun a => r≤a ∧ a<r+48) := by
  let x := BlockFlow.Ipm.Nonlinear.Tape.trialAt xs i b K j
  obtain ⟨v,hv,hcur,hx,hy,hden,hframe⟩ :=
    Digits.trialPair_runs (r+32) j hb hcursor hw (by omega) hfit hbits htape
  have hcur' : v.read (r+33)=((i+(j.val+1)*(2*b):Nat):ℝ) := hcur
  obtain ⟨w,hw',hD,hx',hy',hrest⟩ := deliver_runs r v ((2^b:Nat):ℝ) (x.1.val:ℝ) (x.2.val:ℝ)
    hden hx hy
  let sw : Control := fun k => w.read (r+k.val)
  have hstate : (workspace r).Rep sw w := fun _ => rfl
  have houter (k : Fin 32) (hk₄ : k≠4) (hk₅ : k≠5) (hk₆ : k≠6) : sw k=s k := by
    have hk := k.isLt
    have hsub : ¬(registers (r+32)).contains (r+k.val) := by
      change ¬(r+32≤r+k.val ∧ r+k.val<r+32+16)
      omega
    have hne : ¬(r+k.val=r+4 ∨ r+k.val=r+5 ∨ r+k.val=r+6) := by
      rintro (he | he | he)
      · exact hk₄ (Fin.ext (by change k.val=4; omega))
      · exact hk₅ (Fin.ext (by change k.val=5; omega))
      · exact hk₆ (Fin.ext (by change k.val=6; omega))
    exact (hrest _ hne).trans ((hframe _ hsub).trans (ht k))
  have hin : Inputs sw Btop S.p S.q (2^b) a.table B x :=
    ⟨(houter 0 (by decide) (by decide) (by decide)).trans h.tree,
      (houter 1 (by decide) (by decide) (by decide)).trans h.leaf,
      (houter 2 (by decide) (by decide) (by decide)).trans h.levels,
      (houter 3 (by decide) (by decide) (by decide)).trans h.rate,hD,hx',hy',
      (houter 7 (by decide) (by decide) (by decide)).trans h.prices,
      (houter 8 (by decide) (by decide) (by decide)).trans h.blocks,
      (houter 9 (by decide) (by decide) (by decide)).trans h.columns⟩
  have hframeV : PreservesOutside t v (workspace (r+16)).contains := hframe.mono (inner_subset (r+16))
  have hframeW : PreservesOutside v w (workspace r).contains := hrest.mono (by
    rintro k (he | he | he) <;> change r≤k ∧ k<r+32 <;> omega)
  have ho' : ColumnsOutside r a :=
    ⟨by have := ho.table; omega,fun j => by have := ho.tree j; omega,
      fun j => by have := ho.keys j; omega⟩
  have hrepW := heap_frame (heap_frame hrep (by omega) hframeV) (by omega) hframeW
  have hcolsW := (hcols.frame ho hframeV).frame ho' hframeW
  letI : NeZero (2^b) := ⟨by positivity⟩
  obtain ⟨u,n,hu,hcost,hval,hfinal⟩ := select_spec (cap:=cap) r a data cols st B x sw w
    hd hc hst hRate hin (by omega) ho' hstate hrepW hcolsW hcap
  refine ⟨u,16*b+15+3+n,(hv.thenDo hw').thenDo hu,by omega,hval,?_,?_⟩
  · exact (hfinal _ (outside r _ (by omega))).trans
      ((hframeW _ (outside r _ (by omega))).trans hcur')
  · intro k hk
    have h₁ : ¬(workspace r).contains k := by
      intro h
      apply hk
      change r≤k ∧ k<r+32 at h
      omega
    have h₂ : ¬(registers (r+32)).contains k := by
      intro h
      apply hk
      change r+32≤k ∧ k<r+32+16 at h
      omega
    exact (hfinal k h₁).trans ((hframeW k h₁).trans (hframe k h₂))

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Selection
