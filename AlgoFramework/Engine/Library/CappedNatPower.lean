import Engine.Algorithm
import Engine.ExpansionControl
import MachineKit.QuoteInvariantProgram
import Mathlib.Tactic

/-! Capped exponentiation of arbitrary natural bases. Repeated
squaring halves the remaining exponent each iteration. The two
arithmetic registers are clipped at the supplied cap, so the live
word envelope is independent of the exponent's numeric magnitude.
Products need only twice that many operand bits. -/
namespace Engine.Library.CappedNatPower
open Engine MachineKit.Control

/-- Base, exponent, cap. -/
abbrev Input := Nat × Nat × Nat
def output (x : Input) := min x.2.2 (x.1^x.2.1)

theorem clip_mul_left (c a b : Nat) : min c (min c a*b)=min c (a*b) := by
  by_cases h : a ≤ c
  · rw [min_eq_right h]
  · rw [show min c a=c from min_eq_left (by omega)]
    by_cases hb : b=0
    · simp [hb]
    · have h1 : c ≤ c*b := by simpa using Nat.mul_le_mul_left c (by omega : 1 ≤ b)
      have h2 : c ≤ a*b := h1.trans (Nat.mul_le_mul_right b (by omega))
      rw [min_eq_left h1,min_eq_left h2]

theorem clip_mul_right (c a b : Nat) : min c (a*min c b)=min c (a*b) := by
  simpa only [Nat.mul_comm] using clip_mul_left c b a

theorem clip_mul (c a b : Nat) : min c (min c a*min c b)=min c (a*b) := by
  rw [clip_mul_left,clip_mul_right]

theorem clip_pow (c a e : Nat) : min c ((min c a)^e)=min c (a^e) := by
  induction e with
  | zero => rfl
  | succ e ih =>
    rw [pow_succ,pow_succ,clip_mul_right,← clip_mul_left c ((min c a)^e) a,ih,
      clip_mul_left]

theorem clip_mul_pow (c a b e : Nat) : min c (a*(min c b)^e)=min c (a*b^e) := by
  rw [← clip_mul_right c a ((min c b)^e),clip_pow,clip_mul_right]

/-- Cap, remaining exponent, current squared base, current result. -/
abbrev State := Nat × Nat × Nat × Nat
def start (x : Input) : State :=
  (x.2.2,x.2.1,min x.2.2 x.1,min x.2.2 1)
def guard (s : State) : Prop := 0 < s.2.1
def next (s : State) : State :=
  (s.1,s.2.1/2,min s.1 (s.2.2.1*s.2.2.1),
    if s.2.1%2=0 then s.2.2.2 else min s.1 (s.2.2.2*s.2.2.1))
def value (s : State) := min s.1 (s.2.2.2*s.2.2.1^s.2.1)
def rank (e : Nat) := if e=0 then 0 else e.log2+1

private theorem rank_half {e : Nat} (he : 0 < e) : rank (e/2 ) < rank e := by
  have he' : e≠0 := by omega
  by_cases hz : e/2=0
  · simp [rank,hz,he']
  · have hshift : e >>> 1≠0 := by rw [Nat.shiftRight_eq_div_pow,pow_one]; exact hz
    have hh := Nat.log2_eq_succ_log2_shiftRight hshift
    rw [Nat.shiftRight_eq_div_pow,pow_one] at hh
    simp [rank,hz,he',hh]

private theorem next_value (s : State) : value (next s)=value s := by
  rcases s with ⟨c,e,b,a⟩
  unfold next value
  dsimp only
  rw [clip_mul_pow]
  have he : e=2*(e/2)+e%2 := by omega
  by_cases h : e%2=0
  · rw [if_pos h,← pow_two,← pow_mul]
    congr 3
    omega
  · have h1 : e%2=1 := by omega
    rw [if_neg h,clip_mul_left,← pow_two,← pow_mul]
    have hs : b*b^(2*(e/2))=b^e := by
      rw [← pow_succ',show 2*(e/2)+1=e by omega]
    rw [Nat.mul_assoc,hs]

private theorem initial (x : Input) : value (start x)=output x := by
  unfold value start output
  dsimp only
  rw [clip_mul_left,clip_mul_pow,one_mul]

private def inv (x : Input) (s : State) : Prop :=
  s.2.2.2 ≤ s.1 ∧ value s=output x

def kernel : Kernel Input Nat :=
  ((Kernel.loop guard (Kernel.act next)).prepare start).map (fun s => s.2.2.2)
def work (x : Input) : Nat := 2*(x.2.1.log2+1)+3

theorem solves : kernel.Solves (fun x y => y=output x) work := by
  intro x
  have hi : inv x (start x) := ⟨min_le_left _ _,initial x⟩
  have hn (s : State) (h : inv x s) (g : guard s) :
      inv x (next s) ∧ rank (next s).2.1<rank s.2.1 := by
    refine ⟨⟨?_,(next_value s).trans h.2⟩,rank_half g⟩
    unfold next
    split
    · exact h.1
    · exact min_le_left _ _
  have hrun := Kernel.meets_rank_loop (g := guard) next (inv x) (fun s => rank s.2.1) hn hi
  refine ((hrun.prepare start).map (fun s => s.2.2.2) ?_).weaken (fun _ h => h) ?_
  · intro s h
    obtain ⟨hs,hg⟩ := h
    have he : s.2.1=0 := by unfold guard at hg; omega
    have hv := hs.2
    unfold value at hv
    rw [he,pow_zero,mul_one,min_eq_right hs.1] at hv
    exact hv
  · change 1+(2*rank x.2.1+1)+1 ≤ _
    unfold work rank
    split <;> omega

def plan : Algorithm output := ⟨kernel,work,solves⟩

theorem output_le (x : Input) : output x ≤ x.2.2 := min_le_left _ _
theorem output_exact (x : Input) (h : x.1^x.2.1 ≤ x.2.2) : output x=x.1^x.2.1 :=
  min_eq_right h

private theorem live {M : Nat} {s : State} (hs : SizeOK M s) : SizeOK M (next s) := by
  obtain ⟨hc,h⟩ := SizeOK.pair_iff.mp hs
  obtain ⟨he,h⟩ := SizeOK.pair_iff.mp h
  obtain ⟨hb,ha⟩ := SizeOK.pair_iff.mp h
  have hc' := SizeOK.nat_iff.mp hc
  have he' := SizeOK.nat_iff.mp he
  refine SizeOK.pair_iff.mpr ⟨hc,SizeOK.pair_iff.mpr ⟨
    SizeOK.nat_iff.mpr ((Nat.div_le_self _ _).trans_lt he'),SizeOK.pair_iff.mpr ⟨
      SizeOK.nat_iff.mpr ((min_le_left _ _).trans_lt hc'),?_⟩⟩⟩
  split
  · exact ha
  · exact SizeOK.nat_iff.mpr ((min_le_left _ _).trans_lt hc')

def bound : IterationBound (Kernel.act next) where
  cap := .linear 0
  inv M _ s := SizeOK M s
  start h := h
  step h hr := by obtain ⟨rfl,rfl⟩ := hr; exact live h
  fits _ h := by simpa only [Envelope.linear,Nat.zero_mul,Nat.add_zero] using h

instance : Growth work := by unfold work; infer_instance
noncomputable def tree : InvariantProgram kernel :=
  .thenDo (.thenDo (.infer _) (.loop guard bound (.infer _))) (.infer _)
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

end Engine.Library.CappedNatPower
