import BlockFlow.Ipm.Nonlinear.Native.Sampler.BitStep

/-!
# Streaming paired sampler words and physical tape cursor

Each word reads precisely its public number of bit cells. The
pair retains the first word and denominator and advances the
same cursor by twice the width. This agrees with the indexed
trial decoder for every represented tape and allows skipping a
reserved suffix by a caller's scalar cursor update.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Sampler.Digits
open Formalgo Engine Engine.NativeReal NativeReal.LocalCode NativeReal.RegisterProgram
open BlockFlow.Gen BinaryReplay

def scan : LocalCode.Block := fun r =>
  CodeFragment.repeatUntil (equal (r+2) (r+7)) (step r)

-- Sketch: One native read advances the logical cursor and the
-- two radix-two accumulators. Induct on the fuel, noting that
-- the tape array stays unchanged and the original range fits.
theorem scan_runs (r : Nat) {B i k a D b len : Nat} {saved : ℝ}
    {s : State} {xs : List Nat} {t : Memory}
    (hs : Ready s B i k a D b saved) (hB : r+16≤B) (hi : i+k≤len)
    (ht : (registers r).Rep s t) (hrep : TapeRep B len xs t) :
    ∃ v u, (scan r).Runs sem t u (8*k+1) ∧ (registers r).Rep v u ∧
      Ready v B (i+k) 0 (pull xs i k a) (D*2^k) b saved ∧
      PreservesOutside t u (registers r).contains := by
  induction k generalizing i a D s t with
  | zero =>
    have hf : sem.exec (equal (r+2) (r+7)) t=(some true,t) := by
      apply equal_true
      rw [show t.read (r+2)=s 2 from ht (2:Fin 16),
        show t.read (r+7)=s 7 from ht (7:Fin 16),hs.fuel,hs.zero]
      norm_num
    exact ⟨s,t,CodeFragment.until_stop hf,ht,by simpa [pull] using hs,fun _ _ => rfl⟩
  | succ k ih =>
    have hf : sem.exec (equal (r+2) (r+7)) t=(some false,t) := by
      apply equal_false
      rw [show t.read (r+2)=s 2 from ht (2:Fin 16),
        show t.read (r+7)=s 7 from ht (7:Fin 16),hs.fuel,hs.zero]
      exact_mod_cast (show k+1≠0 by omega)
    obtain ⟨v,u,hu,hstate,hready,hframe⟩ := step_runs r hs hB (by omega) ht hrep
    obtain ⟨z,q,hq,hz,hout,hrest⟩ := ih hready (by omega) hstate (hrep.frame hframe hB)
    refine ⟨z,q,?_,hz,?_,fun j hj => (hrest j hj).trans (hframe j hj)⟩
    · simpa only [scan,show 7+(8*k+1)+1=8*(k+1)+1 by omega] using CodeFragment.until_step hf hu hq
    · rw [show i+(k+1)=i+1+k by omega,show D*2^(k+1)=(2*D)*2^k by ring]
      exact hout

/-- The public word width is retained in slot 10. Initialize
the current word's counter and two accumulating values. -/
def initWord : Lines :=
  [.move 2 10, .literal 3 0, .literal 4 1, .literal 5 1, .literal 6 2, .literal 7 0]

def word : LocalCode.Block := LocalCode.seq (emit initWord) scan

-- Sketch: The six initialization writes preserve the array base,
-- cursor, width and retained first word.
theorem initialized (s : State) (B i b : Nat) (saved : ℝ)
    (hb : s 0=(B:ℝ)) (hi : s 1=(i:ℝ)) (hw : s 10=(b:ℝ)) (hs : s 11=saved) :
    Ready (run initWord s) B i b 0 1 b saved := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
    simp +decide [initWord,Descend.read_step,Step.target,Step.value,hb,hi,hw,hs]

-- Sketch: An arbitrary width-b word reads exactly b physical bit
-- cells, represents its natural value and 2^b, and preserves the
-- other word of the pair.
theorem word_runs (r : Nat) {B i b len : Nat} {saved : ℝ}
    {s : State} {xs : List Nat} {t : Memory}
    (hb : s 0=(B:ℝ)) (hi : s 1=(i:ℝ)) (hw : s 10=(b:ℝ)) (hs : s 11=saved)
    (hB : r+16≤B) (hfit : i+b≤len)
    (ht : (registers r).Rep s t) (hrep : TapeRep B len xs t) :
    ∃ v u, (word r).Runs sem t u (8*b+7) ∧ (registers r).Rep v u ∧
      Ready v B (i+b) 0 (pull xs i b 0) (2^b) b saved ∧
      PreservesOutside t u (registers r).contains := by
  obtain ⟨q,hq,hstate,hframe⟩ := emit_runs initWord s r t ht
  obtain ⟨v,u,hu,hval,hready,hrest⟩ :=
    scan_runs r (initialized s B i b saved hb hi hw hs) hB hfit hstate (hrep.frame hframe hB)
  refine ⟨v,u,?_,hval,by simpa only [one_mul] using hready,fun j hj =>
    (hrest j hj).trans (hframe j hj)⟩
  simpa only [word,LocalCode.seq,show initWord.length=6 by rfl,
    show 6+(8*b+1)=8*b+7 by omega] using hq.thenDo hu

/-- Read a pair and retain the first result in slot 11. The
second result is in slot 3, denominator in slot 4, and final
shared-tape cursor in slot 1. -/
def pair : LocalCode.Block :=
  LocalCode.seq (LocalCode.seq word (emit ([.move 11 3] : Lines))) word

-- Sketch: Two complete word scans share the same cursor, with
-- one intervening actual register copy. The second scan preserves
-- the first word, so their complete physical output is the
-- original pair of fixed-width tape values.
theorem pair_runs (r : Nat) {B i b len : Nat} {s : State} {xs : List Nat} {t : Memory}
    (hb : s 0=(B:ℝ)) (hi : s 1=(i:ℝ)) (hw : s 10=(b:ℝ))
    (hB : r+16≤B) (hfit : i+2*b≤len)
    (ht : (registers r).Rep s t) (hrep : TapeRep B len xs t) :
    ∃ u, (pair r).Runs sem t u (16*b+15) ∧
      u.read (r+1)=((i+2*b:Nat):ℝ) ∧ u.read (r+11)=(pull xs i b 0:ℝ) ∧
      u.read (r+3)=(pull xs (i+b) b 0:ℝ) ∧ u.read (r+4)=((2^b:Nat):ℝ) ∧
      PreservesOutside t u (registers r).contains := by
  obtain ⟨v,q,hq,hstate,hready,hframe⟩ := word_runs r hb hi hw rfl hB (by omega) ht hrep
  let hold : Lines := [.move 11 3]
  obtain ⟨z,hz,hzstate,hrest⟩ := emit_runs hold v r q hstate
  have hbase : (run hold v) 0=(B:ℝ) := by
    simp +decide [hold,Descend.read_step,Step.target,Step.value,hready.base]
  have hcursor : (run hold v) 1=((i+b:Nat):ℝ) := by
    simp +decide [hold,Descend.read_step,Step.target,Step.value,hready.cursor]
  have hwidth : (run hold v) 10=(b:ℝ) := by
    simp +decide [hold,Descend.read_step,Step.target,Step.value,hready.width]
  have hsaved : (run hold v) 11=(pull xs i b 0:ℝ) := by
    simp +decide [hold,Descend.read_step,Step.target,Step.value,hready.accum]
  obtain ⟨v',u,hu,hval,hout,hfinal⟩ := word_runs r hbase hcursor hwidth hsaved hB
    (by omega) hzstate ((hrep.frame hframe hB).frame hrest hB)
  refine ⟨u,?_,?_,(hval (11:Fin 16)).trans hout.first,
    (hval (3:Fin 16)).trans hout.accum,(hval (4:Fin 16)).trans hout.denom,
    fun j hj => (hfinal j hj).trans ((hrest j hj).trans (hframe j hj))⟩
  · simpa only [pair,LocalCode.seq,show hold.length=1 by rfl,
      show (8*b+7)+1+(8*b+7)=16*b+15 by omega,hold] using (hq.thenDo hz).thenDo hu
  · exact (hval (1:Fin 16)).trans (by simpa only [show i+b+b=i+2*b by omega] using hout.cursor)

-- Sketch: Substitute the actual trial entry's two word values and
-- contiguous starting offset into the native pair theorem.
theorem trialPair_runs (r : Nat) {B i b K len : Nat} {s : State} {xs : List Nat} {t : Memory}
    (j : Fin K)
    (hb : s 0=(B:ℝ)) (hi : s 1=((i+j.val*(2*b):Nat):ℝ)) (hw : s 10=(b:ℝ))
    (hB : r+16≤B) (hfit : i+K*2*b≤len)
    (ht : (registers r).Rep s t) (hrep : TapeRep B len xs t) :
    let x := BlockFlow.Ipm.Nonlinear.Tape.trialAt xs i b K j
    ∃ u, (pair r).Runs sem t u (16*b+15) ∧
      u.read (r+1)=((i+(j.val+1)*(2*b):Nat):ℝ) ∧
      u.read (r+11)=(x.1.val:ℝ) ∧ u.read (r+3)=(x.2.val:ℝ) ∧
      u.read (r+4)=((2^b:Nat):ℝ) ∧
      PreservesOutside t u (registers r).contains := by
  have hbound : i+j.val*(2*b)+2*b≤len := by
    calc
      _ = i+(j.val+1)*(2*b) := by ring
      _ ≤ i+K*(2*b) := Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
      _ ≤ len := by rwa [← Nat.mul_assoc]
  obtain ⟨u,hu,hcursor,hfst,hsnd,hden,hframe⟩ := pair_runs r hb hi hw hB hbound ht hrep
  have he := pair_value xs i b K j
  refine ⟨u,hu,?_,?_,?_,hden,hframe⟩
  · simpa only [show i+j.val*(2*b)+2*b=i+(j.val+1)*(2*b) by ring] using hcursor
  · have h : (BlockFlow.Ipm.Nonlinear.Tape.trialAt xs i b K j).1.val =
        pull xs (i+j.val*(2*b)) b 0 := congrArg Prod.fst he
    exact hfst.trans (by exact_mod_cast h.symm)
  · have h : (BlockFlow.Ipm.Nonlinear.Tape.trialAt xs i b K j).2.val =
        pull xs (i+j.val*(2*b)+b) b 0 := congrArg Prod.snd he
    exact hsnd.trans (by exact_mod_cast h.symm)

end BlockFlow.Ipm.Nonlinear.Native.Sampler.Digits
