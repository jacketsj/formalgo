import BlockFlow.Ipm.Nonlinear.Native.Sampler.SelectModel

/-!
# Actual dispatch between direct axes and one compact column

The top result is compared with the combined price/block prefix.
An in-prefix result is returned immediately. An out-of-prefix
result gives the exact compact column index; the corresponding
six-word record is read and that one tree is traversed.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Selection
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode NativeReal.RegisterProgram
open BlockFlow.Impl BlockFlow.Ipm.Nonlinear.Cache

/-- Compare the top option word against the combined axis count
and form the candidate compact column index. The latter is used
as an address only after the positive column branch. -/
def classify : Lines :=
  [.binary 10 .add 7 8, .binary 11 .less 10 28, .move 12 28,
   .literal 13 1, .binary 10 .add 10 13, .binary 10 .sub 28 10]

def dispatch (r : Nat) : Engine.NativeReal.Code :=
  (emit classify r).thenDo
    (CodeFragment.choose (equal (r+11) (r+13))
      ((readRow r).thenDo (column r)) (CodeFragment.skip _))

-- Sketch: The option encoding places every direct axis at most
-- p+q. The remaining encoded words are p+q+j+1, from which
-- exact scalar subtraction recovers the original column index.
theorem classified {s : Control} {p q word : Nat}
    (hp : s 7=(p:ℝ)) (hq : s 8=(q:ℝ)) (hw : s 28=(word:ℝ)) :
    let v := run classify s
    v 11=(if p+q<word then 1 else 0) ∧ v 12=(word:ℝ) ∧
      v 13=1 ∧ v 10=(word:ℝ)-(p+q+1:Nat) := by
  have hlt : (p:ℝ)+q<word ↔ p+q<word := by exact_mod_cast Iff.rfl
  refine ⟨?_,?_,?_,?_⟩ <;>
    simp +decide [classify,read_step,Step.target,Step.value,evalOp,hp,hq,hw,hlt,Nat.cast_add]

-- Sketch: None and the direct axes have unchanged option words
-- under the mathematical dispatch.
theorem model_direct {p q D : Nat} (cols : Fin p → ColumnTree ℝ q)
    (totals : Fin p → ℝ) (x : Fin D) (pick : Option (Fin (p+q+p)))
    (h : Descend.pickWord pick≤p+q) :
    Descend.pickWord (model cols totals x pick)=Descend.pickWord pick := by
  cases pick with
  | none => rfl
  | some l =>
    have hl : l.val<p+q := by simpa [Descend.pickWord] using h
    simp [model,hl,Descend.pickWord]

-- Sketch: A top option word strictly above the combined direct
-- prefix necessarily identifies one valid column.
theorem model_column {p q D : Nat} (cols : Fin p → ColumnTree ℝ q)
    (totals : Fin p → ℝ) (x : Fin D) (pick : Option (Fin (p+q+p)))
    (h : p+q<Descend.pickWord pick) :
    ∃ j : Fin p, Descend.pickWord pick=p+q+j.val+1 ∧
      model cols totals x pick=colPick p (cols j) (totals j) x := by
  cases pick with
  | none => simp [Descend.pickWord] at h
  | some l =>
    have hl : p+q≤l.val := by
      change p+q<l.val+1 at h
      omega
    let j : Fin p := ⟨l.val-(p+q),by have := l.isLt; omega⟩
    refine ⟨j,?_,?_⟩
    · change l.val+1=p+q+(l.val-(p+q))+1
      omega
    · simp [model,show ¬l.val<p+q by omega,j]

-- Sketch: The classification writes only the four temporary
-- control slots; the original rate/word/table controls survive.
theorem classify_keeps (s : Control) (j : Fin 32) (hj : j.val<10) :
    run classify s j=s j := by
  have h10 : j≠10 := by intro h; have := congrArg Fin.val h; omega
  have h11 : j≠11 := by intro h; have := congrArg Fin.val h; omega
  have h12 : j≠12 := by intro h; have := congrArg Fin.val h; omega
  have h13 : j≠13 := by intro h; have := congrArg Fin.val h; omega
  simp [classify,read_step,Step.target,h10,h11,h12,h13]

-- Sketch: Execute the actual classification and branch test.
-- On a column branch, read exactly the selected compact record,
-- then use the verified physical column draw. Its cost is
-- controlled by the maximum compact column length.
theorem dispatch_runs (r : Nat) {p q D cap : Nat} (a : Columns p)
    (cols : Fin p → ColumnTree ℝ q) (totals : Fin p → ℝ) (x : Fin D)
    (pick : Option (Fin (p+q+p))) (s : Control) (t : Memory)
    (hword : s 28=(Descend.pickWord pick:ℝ))
    (hp : s 7=(p:ℝ)) (hq : s 8=(q:ℝ)) (hd : s 4=(D:ℝ)) (hx : s 6=(x.val:ℝ))
    (ha : s 9=(a.table:ℝ)) (ht : (workspace r).Rep s t)
    (ho : ColumnsOutside r a) (hrep : ColumnsRep a cols totals t)
    (hi : ∀ j, STTreeInv (cols j).len (cols j).tree.weights (cols j).tree.tree)
    (hw : ∀ j k, 0 ≤ (cols j).tree.weights k) (hcap : ∀ j, (cols j).len≤cap) :
    ∃ u n, (dispatch r).Runs sem t u n ∧ n≤9*STLevels cap+79 ∧
      u.read (r+12)=(Descend.pickWord (model cols totals x pick):ℝ) ∧
      PreservesOutside t u (workspace r).contains := by
  obtain ⟨v,hv,hstate,hframe⟩ := emit_runs classify s r t ht
  obtain ⟨hflag,hresult,hone,hindex⟩ := classified hp hq hword
  by_cases hcol : p+q<Descend.pickWord pick
  · have htest : sem.exec (equal (r+11) (r+13)) v=(some true,v) := by
      apply equal_true
      rw [show v.read (r+11)=(run classify s) 11 from hstate (11:Fin 32),
        show v.read (r+13)=(run classify s) 13 from hstate (13:Fin 32),
        hflag,if_pos hcol,hone]
    obtain ⟨j,hj,hmodel⟩ := model_column cols totals x pick hcol
    have hslot : (run classify s) 10=(j.val:ℝ) := by
      rw [hindex,hj]
      push_cast
      ring
    have hap : (run classify s) 9=(a.table:ℝ) :=
      (classify_keeps s 9 (by decide)).trans ha
    obtain ⟨w,hrow,hvals,hkeep,hrowframe⟩ := readRow_runs r a j (run classify s) v hap hslot hstate ho.table
    have hrepV := hrep.frame ho hframe
    have hrepW := hrepV.frame ho hrowframe
    obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := hrepV.row j
    let sw : Control := fun k => w.read (r+k.val)
    have hsw : (workspace r).Rep sw w := fun _ => rfl
    have hinput : ColInputs sw p (a.tree j) (a.keys j) (cols j) (totals j) x := by
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · exact (by simpa [sw] using (hvals 0 (by decide)).trans h₀)
      · exact (hvals 1 (by decide)).trans h₁
      · exact (hvals 2 (by decide)).trans h₂
      · exact (hvals 3 (by decide)).trans h₃
      · exact (hvals 4 (by decide)).trans h₄
      · exact (hvals 5 (by decide)).trans h₅
      · exact (hkeep 4 (by decide)).trans ((classify_keeps s 4 (by decide)).trans hd)
      · exact (hkeep 6 (by decide)).trans ((classify_keeps s 6 (by decide)).trans hx)
      · exact (hkeep 7 (by decide)).trans ((classify_keeps s 7 (by decide)).trans hp)
    obtain ⟨u,n,hu,hwork,hout,hfinal⟩ := column_runs r (cols j) (totals j) x sw w
      hinput (ho.tree j) (ho.keys j) hsw (hrepW.heap j) (hi j) (hw j) (hrepW.key j)
    refine ⟨u,6+(37+n+1),hv.thenDo ((hrow.thenDo hu).choose_true htest),?_,?_,
      fun k hk => (hfinal k hk).trans ((hrowframe k hk).trans (hframe k hk))⟩
    · have hL : STLevels (cols j).len≤STLevels cap := by
        unfold STLevels
        exact Nat.add_le_add_right (Nat.log_mono_right (hcap j)) _
      omega
    · rwa [hmodel]
  · have htest : sem.exec (equal (r+11) (r+13)) v=(some false,v) := by
      apply equal_false
      rw [show v.read (r+11)=(run classify s) 11 from hstate (11:Fin 32),
        show v.read (r+13)=(run classify s) 13 from hstate (13:Fin 32),
        hflag,if_neg hcol,hone]
      norm_num
    refine ⟨v,7,hv.thenDo ((CodeFragment.runs_skip sem v).choose_false htest),by omega,?_,hframe⟩
    rw [model_direct cols totals x pick (by omega)]
    exact (hstate (12:Fin 32)).trans hresult

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Selection
