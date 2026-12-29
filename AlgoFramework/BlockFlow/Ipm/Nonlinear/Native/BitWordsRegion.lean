import MachineKit.RealExpanded.Expose
import Engine.BitWordsWord
import Engine.BitWordsPairs
import Engine.WordMetric

/-!
# Real RAM execution of the actual paired tape loader

The installed tape's fixed-width binary loader already has a
portable certificate. Execute that exact program in shared real
memory, charging its natural serialization and both nested loops.
For a canonical bit slice, the input logarithm is bounded by its
word width and logarithmic word count.
-/
namespace Engine.BitWords
open Formalgo Formalgo.Lib.IR MachineKit.Control Engine.NativeReal

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
expose_portable native from compiled

-- Sketch: The three scalar headers and the list length each occupy
-- one natural cell; every input bit is one further cell.
theorem input_length (x : Input) : (Code.encode (Value:=Nat) x).length = 4+x.2.2.2.length := by
  rcases x with ⟨k,b,D,xs⟩
  change ([k] ++ ([b] ++ ([D] ++ (xs.length::xs.flatMap (fun a => [a]))))).length = _
  simp [List.length_flatMap]
  omega

-- Sketch: All bit values are at most one. The code's three scalar
-- fields, length and payload therefore fit their summed magnitude.
theorem canonical_metric (k b : Nat) (f : Fin (k*b) → Fin 2) :
    inputMetric (k,b,2^b,encode f) ≤ k+b+2^b+k*b+4 := by
  let M := k+b+2^b+k*b+4
  have hD : 1 ≤ (2:Nat)^b := Nat.one_le_pow _ _ (by decide)
  have henc : (encode f).length = k*b := by simp [encode]
  have hbit : ∀ a ∈ encode f, a ≤ M := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    have h := (f i).isLt
    unfold M
    omega
  have hl : (encode f).length ≤ M := by rw [henc]; unfold M; omega
  have hf : WordMetric.Fits M (k,b,2^b,encode f) :=
    WordMetric.prod (WordMetric.nat (by unfold M; omega)) (WordMetric.prod
      (WordMetric.nat (by unfold M; omega)) (WordMetric.prod
        (WordMetric.nat (by unfold M; omega)) (WordMetric.list hl (fun a ha => WordMetric.nat (hbit a ha)))))
  apply WordMetric.metric_le hf
  rw [input_length]
  change 4+(encode f).length ≤ M
  rw [henc]
  unfold M
  omega

-- Sketch: A product of powers covering width, word count and
-- bit count dominates each of the summed magnitude terms. Four
-- further exponent bits pay for the sum and constant overhead.
theorem canonical_metric_bits (k b : Nat) (f : Fin (k*b) → Fin 2) :
    inputMetric (k,b,2^b,encode f)+2 ≤ 2^(b+Nat.clog 2 (k+1)+Nat.clog 2 (b+1)+4) := by
  let u := Nat.clog 2 (k+1)
  let v := Nat.clog 2 (b+1)
  let M := 2^(b+u+v)
  have hk : k ≤ 2^u := (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) (k+1))
  have hb : b ≤ 2^v := (Nat.le_succ _).trans (Nat.le_pow_clog (by decide) (b+1))
  have hk' : k ≤ M := hk.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hb' : b ≤ M := hb.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hD : 2^b ≤ M := Nat.pow_le_pow_right (by decide) (by omega)
  have hp : k*b ≤ M := calc
    _ ≤ 2^u*2^v := Nat.mul_le_mul hk hb
    _ = 2^(u+v) := (pow_add _ _ _).symm
    _ ≤ M := Nat.pow_le_pow_right (by decide) (by omega)
  have hM : 1 ≤ M := Nat.one_le_pow _ _ (by decide)
  calc
    _ ≤ k+b+2^b+k*b+6 := by linarith [canonical_metric k b f]
    _ ≤ 16*M := by omega
    _ = _ := by
      change 16*2^(b+u+v) = 2^(b+u+v+4)
      rw [pow_add _ (b+u+v) 4]
      ring

-- Sketch: The exact loader charge is affine in the total number
-- of digits and words. The certificate also pays for its encoded
-- input, including the zero-width and zero-word cases.
theorem canonical_total (k b : Nat) (f : Fin (k*b) → Fin 2) :
    MachineKit.Control.total work (k,b,2^b,encode f)+1 ≤ 16*(k*(b+1)+1) := by
  unfold MachineKit.Control.total MachineKit.Control.words
  rw [input_length]
  simp only [encode,List.length_ofFn,work]
  calc
    _ = 3*k*b+11*k+11 := by ring
    _ ≤ 16*k*b+16*k+16 := by nlinarith [Nat.zero_le (k*b)]
    _ = _ := by ring

/-- The actual fixed-width word loader, in native real instructions. -/
noncomputable def realRegion : Engine.NativeReal.Code :=
  MachineKit.RealExpanded.region (MachineKit.Portable.flat native.program) 0

-- Sketch: The actual recovered certificate returns the same loaded
-- natural words. Bound its input magnitude by the width plus
-- logarithmic number of words, then multiply its actual work.
theorem canonical_real : ∃ C : Nat, ∀ (k b : Nat) (f : Fin (k*b) → Fin 2) (B : Nat) (t : Memory),
    let x : Input := (k,b,2^b,encode f)
    MachineKit.RealExpanded.Rep B (MachineKit.Wide.initial (Code.encode (Value:=Nat) x)) t →
    ∃ s u n, realRegion.Runs sem t u n ∧
      n ≤ C*(k*(b+1)+1)*(b+Nat.clog 2 (k+1)+1) ∧
      MachineKit.RealExpanded.Rep B s u ∧
      PreservesOutside t u (MachineKit.RealExpanded.structuralCell B) ∧
      (∀ j (hj : j < (Code.encode (Value:=Nat) (build x)).length),
        s.tape (3+3*(Code.encode (Value:=Nat) x).length+3*j+1) =
          (Code.encode (Value:=Nat) (build x))[j]) := by
  obtain ⟨_,C,hC⟩ := MachineKit.RealExpanded.certificate_region native.certificate
  refine ⟨128*C,?_⟩
  intro k b f B t x ht
  obtain ⟨y,s,u,n,_,_,hy,hr,hn,_,hrep,hframe,_,hout⟩ := hC x B t ht
  change y = build x at hy
  subst y
  refine ⟨s,u,n,hr,?_,hrep,hframe,hout⟩
  have hlog : Nat.clog 2 (inputMetric x+2) ≤ b+Nat.clog 2 (k+1)+Nat.clog 2 (b+1)+4 :=
    Nat.clog_le_of_le_pow (canonical_metric_bits k b f)
  have hsmall : Nat.clog 2 (b+1) ≤ b+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hl : Nat.clog 2 (inputMetric x+2)+1 ≤ 8*(b+Nat.clog 2 (k+1)+1) := by omega
  have htotal := canonical_total k b f
  calc
    _ ≤ _ := hn
    _ ≤ C*(16*(k*(b+1)+1))*(8*(b+Nat.clog 2 (k+1)+1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left C htotal) hl
    _ = _ := by ring

end Engine.BitWords
