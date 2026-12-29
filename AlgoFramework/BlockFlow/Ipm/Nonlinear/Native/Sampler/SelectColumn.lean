import BlockFlow.Ipm.Nonlinear.Native.Sampler.SelectKey

/-!
# Native compact column draw and key translation

The selected descriptor has already been loaded from actual
memory into the inner workspace. Its real total is tested before
a compact draw. Only that column's heap and key array are read.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Selection
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode NativeReal.RegisterProgram
open BlockFlow.Impl BlockFlow.Spec BlockFlow.Ipm.Nonlinear.Cache

/-- The physical row values returned by the six-word descriptor
load, together with the retained second random word. -/
structure ColInputs {q D : Nat} (s : Control) (p B K : Nat)
    (c : ColumnTree ℝ q) (T : ℝ) (x : Fin D) : Prop where
  base : s 16=(B:ℝ)
  leaf : s 17=(STLeafStart c.len:ℝ)
  levels : s 18=(STLevels c.len:ℝ)
  len : s 19=(c.len:ℝ)
  total : s 20=T
  keys : s 21=(K:ℝ)
  denom : s 4=(D:ℝ)
  word : s 6=(x.val:ℝ)
  prices : s 7=(p:ℝ)

/-- Retain the key base and total outside the inner draw bank,
then compute its actual threshold and the total's positivity. -/
def prepareColumn : Lines :=
  [.move 14 21, .move 15 20, .move 20 18, .move 27 19,
   .literal 21 1, .binary 19 .add 6 21, .binary 19 .mul 19 15,
   .binary 19 .div 19 4, .literal 12 0, .literal 13 0, .binary 13 .less 13 15]

def finishColumn (r : Nat) : Engine.NativeReal.Code :=
  CodeFragment.choose (equal (r+28) (r+12)) (CodeFragment.skip _) (keyLookup r)

def column (r : Nat) : Engine.NativeReal.Code :=
  (emit prepareColumn r).thenDo
    (CodeFragment.choose (equal (r+13) (r+21))
      ((Descend.draw (r+16)).thenDo (finishColumn r)) (CodeFragment.skip _))

/-- The mathematical result of the one compact draw, including
its original key and combined axis number. -/
noncomputable def colPick {q D : Nat} (p : Nat) (c : ColumnTree ℝ q) (T : ℝ) (x : Fin D) :
    Option (Fin (p+q)) :=
  if 0<T then
    (drawSpec c.tree.weights (((x.val:ℝ)+1)*T/D)).map (fun k => Fin.natAdd p (c.keys.get k))
  else none

-- Sketch: The nine persistent prepared fields and the positivity
-- flag are obtained by constant-size local bank arithmetic.
theorem col_prepared {q D : Nat} {s : Control} {p B K : Nat}
    {c : ColumnTree ℝ q} {T : ℝ} {x : Fin D} (h : ColInputs s p B K c T x) :
    let v := run prepareColumn s
    let i := inner v
    i 0=(B:ℝ) ∧ i 1=(STLeafStart c.len:ℝ) ∧ i 4=(STLevels c.len:ℝ) ∧ i 11=(c.len:ℝ) ∧
      i 3=(((x.val:ℝ)+1)*T/D) ∧ v 7=(p:ℝ) ∧ v 14=(K:ℝ) ∧ v 12=0 ∧
      v 21=1 ∧ v 13=(if 0<T then 1 else 0) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp +decide [prepareColumn,inner,read_step,Step.target,Step.value,NativeReal.evalOp,
      h.base,h.leaf,h.levels,h.len,h.total,h.keys,h.denom,h.word,h.prices]

-- Sketch: A missing local leaf leaves the old zero flag intact.
-- Otherwise execute the actual key lookup and return the original
-- combined axis. Both branches include the tested instruction.
theorem finishColumn_runs (r p K : Nat) {q : Nat} (c : ColumnTree ℝ q)
    (pick : Option (Fin c.len)) (s : Control) (t : Memory)
    (hpick : s 28=(Descend.pickWord pick:ℝ)) (hz : s 12=0)
    (hp : s 7=(p:ℝ)) (hk : s 14=(K:ℝ)) (hK : r+32≤K)
    (ht : (workspace r).Rep s t) (hkeys : ∀ j : Fin c.len, t.read (K+j.val)=((c.keys.get j).val:ℝ)) :
    ∃ u k, (finishColumn r).Runs sem t u k ∧ k≤7 ∧
      u.read (r+12)=(Descend.pickWord (pick.map (fun j => Fin.natAdd p (c.keys.get j))):ℝ) ∧
      PreservesOutside t u (workspace r).contains := by
  cases pick with
  | none =>
    have he : sem.exec (equal (r+28) (r+12)) t=(some true,t) := by
      apply equal_true
      rw [show t.read (r+28)=s 28 from ht (28:Fin 32),
        show t.read (r+12)=s 12 from ht (12:Fin 32),hpick,hz]
      simp [Descend.pickWord]
    exact ⟨t,1,(CodeFragment.runs_skip sem t).choose_true he,by decide,
      (ht (12:Fin 32)).trans (by simp [hz,Descend.pickWord]),fun _ _ => rfl⟩
  | some j =>
    have he : sem.exec (equal (r+28) (r+12)) t=(some false,t) := by
      apply equal_false
      rw [show t.read (r+28)=s 28 from ht (28:Fin 32),
        show t.read (r+12)=s 12 from ht (12:Fin 32),hpick,hz]
      simp [Descend.pickWord]
      positivity
    obtain ⟨u,hu,hout,hframe⟩ := keyLookup_runs r K p q j (c.keys.get j) s t hk
      (by simpa [Descend.pickWord] using hpick) hp ht hK (hkeys j)
    exact ⟨u,7,hu.choose_false he,by decide,by simpa [Descend.pickWord] using hout,hframe⟩

-- Sketch: Prepare the inner draw state and test the actual total.
-- A positive total invokes one logarithmic compact draw followed
-- by the indexed key translation. The zero branch returns its
-- initialized absent flag. No column array is modified.
theorem column_runs (r : Nat) {q D : Nat} {p B K : Nat} (c : ColumnTree ℝ q)
    (T : ℝ) (x : Fin D) (s : Control) (t : Memory)
    (h : ColInputs s p B K c T x) (hB : r+32≤B) (hK : r+32≤K)
    (ht : (workspace r).Rep s t) (hrep : HeapRep B c.len c.tree.tree t)
    (hinv : STTreeInv c.len c.tree.weights c.tree.tree) (hw : ∀ k, 0 ≤ c.tree.weights k)
    (hkeys : ∀ j : Fin c.len, t.read (K+j.val)=((c.keys.get j).val:ℝ)) :
    ∃ u n, (column r).Runs sem t u n ∧ n≤9*STLevels c.len+35 ∧
      u.read (r+12)=(Descend.pickWord (colPick p c T x):ℝ) ∧
      PreservesOutside t u (workspace r).contains := by
  obtain ⟨v,hv,hstate,hframe⟩ := emit_runs prepareColumn s r t ht
  obtain ⟨hb,hl,hk,hn,hu,hp,hkey,hzero,hone,hflag⟩ := col_prepared h
  by_cases hT : 0<T
  · have htst : sem.exec (equal (r+13) (r+21)) v=(some true,v) := by
      apply equal_true
      rw [show v.read (r+13)=(run prepareColumn s) 13 from hstate (13:Fin 32),
        show v.read (r+21)=(run prepareColumn s) 21 from hstate (21:Fin 32),
        hflag,if_pos hT,hone]
    obtain ⟨w,hdraw,hout,_,hrest⟩ := Descend.draw_runs (r+16) B c.len
      (((x.val:ℝ)+1)*T/D) (inner (run prepareColumn s)) v c.tree.tree c.tree.weights
      hb hl hu hk hn (by omega) (inner_rep hstate) (heap_frame hrep hB hframe) hinv hw
    let sw : Control := fun j => w.read (r+j.val)
    have hsw : (workspace r).Rep sw w := fun _ => rfl
    have houter (j : Nat) (hj : j<16) :
        w.read (r+j)=v.read (r+j) := hrest _ (by
      change ¬(r+16≤r+j ∧ r+j<r+16+16)
      omega)
    have hkeep : PreservesOutside v w (workspace r).contains :=
      hrest.mono (inner_subset r)
    have hkeys' (j : Fin c.len) : w.read (K+j.val)=((c.keys.get j).val:ℝ) :=
      (hkeep _ (outside r _ (by omega))).trans ((hframe _ (outside r _ (by omega))).trans (hkeys j))
    obtain ⟨u,k,hfinish,hcost,hval,hfinal⟩ := finishColumn_runs r p K c
      (drawSpec c.tree.weights (((x.val:ℝ)+1)*T/D)) sw w
      (by exact hout) ((houter 12 (by decide)).trans ((hstate (12:Fin 32)).trans hzero))
      ((houter 7 (by decide)).trans ((hstate (7:Fin 32)).trans hp))
      ((houter 14 (by decide)).trans ((hstate (14:Fin 32)).trans hkey))
      hK hsw hkeys'
    refine ⟨u,11+(9*STLevels c.len+16+k+1),?_,by omega,?_,
      fun a ha => (hfinal a ha).trans ((hkeep a ha).trans (hframe a ha))⟩
    · exact hv.thenDo ((hdraw.thenDo hfinish).choose_true htst)
    · simpa only [colPick,if_pos hT] using hval
  · have htst : sem.exec (equal (r+13) (r+21)) v=(some false,v) := by
      apply equal_false
      rw [show v.read (r+13)=(run prepareColumn s) 13 from hstate (13:Fin 32),
        show v.read (r+21)=(run prepareColumn s) 21 from hstate (21:Fin 32),
        hflag,if_neg hT,hone]
      norm_num
    refine ⟨v,12,hv.thenDo ((CodeFragment.runs_skip sem v).choose_false htst),by omega,?_,hframe⟩
    exact (hstate (12:Fin 32)).trans (by simp [hzero,colPick,hT,Descend.pickWord])

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Selection
