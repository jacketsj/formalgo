import BlockFlow.Ipm.Nonlinear.Native.ValidationCertificate
import BlockFlow.Ipm.Nonlinear.Native.ValidationSize

/-!
# Actual validated hierarchy guard in shared real RAM storage

Execute the original compiled sparse cut validation from its
represented natural packet. The output flag is an actual real
cell containing zero or one. The input magnitude and length obey
the public hierarchy's all-draw family envelope, giving a
near-linear native time bound with one additional logarithm for
natural quotient. The protected real payload remains unchanged.
-/
namespace BlockFlow.Ipm.Nonlinear.Reachable.Validation
open Formalgo Formalgo.Lib.IR Engine Engine.NativeReal
open BlockFlow.Impl BlockFlow.Impl.Sampling Driver Gen Approx.Level
open BlockFlow.Ipm.Nonlinear.Execution.Validated

-- Sketch: Both row count and payload volume follow the all-draw
-- layer envelope. One extra power of two bounds the factor 112,
-- and the original split graph dimension is at most cutSize.
theorem guard_metric_bits {I : BlockInstance} (d : Problem I)
    (f : Option (Family (I.n+I.m)))
    (hf : ∀ g, f=some g → g.count ≤ levelCountBound (cutSize d.R)*(I.n+I.m) ∧
      Buckets.size g.rows ≤ levelCountBound (cutSize d.R)*(I.n+I.m)) :
    inputMetric (familyPack (cutOverlap d.R) f)+2 ≤ 2^(50*scaleBits d.R) := by
  let e := scaleBits d.R
  let N := I.n+I.m
  let L := levelCountBound (cutSize d.R)
  let Z := 2^(36*e+7)
  have he : 1 ≤ e := scaleBits_pos d.data.two_le
  have hn : N ≤ cutSize d.R := by
    have h := d.size.trans (by linarith [cutSize_ge d.data.two_le])
    exact_mod_cast h
  have hl : L ≤ 112*e := cutOverlap_le d.data.two_le
  have hL : L ≤ 2^(e+7) := calc
    _ ≤ 112*e := hl
    _ ≤ 128*2^e := Nat.mul_le_mul (by decide) Nat.lt_two_pow_self.le
    _ = _ := by rw [pow_add]; norm_num; ring
  have hnZ : N ≤ Z := hn.trans (by
    unfold cutSize Z e
    exact Nat.pow_le_pow_right (by decide) (by omega))
  have hlZ : L ≤ Z := hL.trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hprod : L*N ≤ Z := by
    calc
      _ ≤ 2^(e+7)*2^(35*e) := Nat.mul_le_mul hL hn
      _ = _ := by rw [← pow_add]; unfold Z; congr 1; omega
  have hrows : (memberRows f).length ≤ L*N := by
    cases f with
    | none => simp [memberRows]
    | some g => simpa [memberRows] using (hf g rfl).1
  have hvol : ((memberRows f).map List.length).sum ≤ L*N := by
    cases f with
    | none => simp [memberRows]
    | some g => simpa [memberRows,family_volume] using (hf g rfl).2
  have hm := family_metric (cutOverlap d.R) f
  have hZ : 2 ≤ Z := by
    unfold Z
    simpa only [pow_one] using (Nat.pow_le_pow_right (by decide : 0 < (2:Nat))
      (show 1 ≤ 36*e+7 by omega))
  calc
    _ ≤ N+L+(memberRows f).length+((memberRows f).map List.length).sum+6 := by
      change inputMetric (familyPack (cutOverlap d.R) f)+2 ≤ _
      change inputMetric (familyPack (cutOverlap d.R) f) ≤
        N+L+(memberRows f).length+((memberRows f).map List.length).sum+4 at hm
      omega
    _ ≤ 8*Z := by linarith [hrows.trans hprod,hvol.trans hprod]
    _ = 2^(36*e+10) := by
      unfold Z
      rw [show (8:Nat)=2^3 by decide,← pow_add]
      congr 1
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

-- Sketch: Apply the ceiling logarithm directly to the uniform
-- power bound, with no computation of a logarithm in the program.
theorem guard_log_le {I : BlockInstance} (d : Problem I)
    (f : Option (Family (I.n+I.m)))
    (hf : ∀ g, f=some g → g.count ≤ levelCountBound (cutSize d.R)*(I.n+I.m) ∧
      Buckets.size g.rows ≤ levelCountBound (cutSize d.R)*(I.n+I.m)) :
    Nat.clog 2 (inputMetric (familyPack (cutOverlap d.R) f)+2) ≤ 50*scaleBits d.R :=
  Nat.clog_le_of_le_pow (guard_metric_bits d f hf)

/-- The actual natural guard program embedded as a callable real region. -/
noncomputable def realGuardRegion : Engine.NativeReal.Code :=
  MachineKit.RealExpanded.region (MachineKit.Portable.flat realGuard.program) 0

/-- Location of the returned Boolean payload after the original
natural input packet, for a caller's chosen runtime base. -/
def guardResultAddr (B : Nat) (x : Input) :=
  MachineKit.RealExpanded.tapeAddr B (3+3*(Code.encode (Value:=Nat) x).length+1)

local instance : Code Bool Nat := Engine.Domain.code MachineKit.Variant.boolean Nat

-- Sketch: The Boolean codec is the existing one-cell natural tag.
private theorem bool_length (b : Bool) : (Code.encode (Value:=Nat) b).length = 1 := by cases b <;> rfl
private theorem bool_word (b : Bool) : (Code.encode (Value:=Nat) b)[0]'(by rw [bool_length]; decide) = (if b then 1 else 0) := by
  cases b <;> rfl

-- Sketch: Reuse the certificate of the actual word-compiled guard.
-- Its returned packet's first payload is the identical Boolean
-- decision, decoded as a real zero/one cell. All real memory
-- outside the natural channels retains its original values.
theorem realGuard_runs : ∃ K C : Nat, ∀ (x : Input) (B : Nat) (t : Memory),
    MachineKit.RealExpanded.Rep B (MachineKit.Wide.initial (Code.encode (Value:=Nat) x)) t →
    ∃ f u n, realGuardRegion.Runs sem t u n ∧
      n ≤ C*(MachineKit.Control.total work x+1)*(Nat.clog 2 (inputMetric x+2)+1) ∧
      u.read (guardResultAddr B x) = (if output x then (1:ℝ) else 0) ∧
      MachineKit.RealExpanded.Rep B f u ∧
      PreservesOutside t u (MachineKit.RealExpanded.structuralCell B) := by
  obtain ⟨K,C,h⟩ := MachineKit.RealExpanded.certificate_region realGuard.certificate
  refine ⟨K,C,?_⟩
  intro x B t ht
  obtain ⟨y,f,u,n,_,_,hy,hr,hn,_,hrep,hframe,_,hout⟩ := h x B t ht
  change y = output x at hy
  subst y
  have hv := hout 0 (by rw [bool_length]; decide)
  have hval : f.tape (3+3*(Code.encode (Value:=Nat) x).length+1) =
      (if output x then 1 else 0) := by
    simp only [Nat.mul_zero,Nat.add_zero] at hv
    exact hv.trans (bool_word (output x))
  refine ⟨f,u,n,hr,hn,?_,hrep,hframe⟩
  unfold guardResultAddr
  rw [hrep.tape,hval]
  cases output x <;> simp

-- Sketch: The public family bounds control the validated source
-- cost and logarithmic native overhead. Their product is linear
-- in the original edge count and quadratic in the scale bits.
theorem familyGuard_real : ∃ C : Nat, ∀ {I : BlockInstance} (d : Problem I)
    (f : Option (Family (I.n+I.m)))
    (hf : ∀ g, f=some g → g.count ≤ levelCountBound (cutSize d.R)*(I.n+I.m) ∧
      Buckets.size g.rows ≤ levelCountBound (cutSize d.R)*(I.n+I.m))
    (B : Nat) (t : Memory),
    let x := familyPack (cutOverlap d.R) f
    MachineKit.RealExpanded.Rep B (MachineKit.Wide.initial (Code.encode (Value:=Nat) x)) t →
    ∃ u n, realGuardRegion.Runs sem t u n ∧
      n ≤ C*(I.m+1)*(scaleBits d.R+1)^2 ∧
      u.read (guardResultAddr B x) = (if (guardPlan (cutOverlap d.R) f).value then (1:ℝ) else 0) ∧
      PreservesOutside t u (MachineKit.RealExpanded.structuralCell B) := by
  obtain ⟨_,C,hC⟩ := realGuard_runs
  refine ⟨C*2*6416*51,?_⟩
  intro I d f hf B t x ht
  obtain ⟨s,u,n,hr,hwork,hvalue,_,hframe⟩ := hC x B t ht
  have htotal := family_total_le (cutOverlap d.R) (cutSize d.R) f hf
  have hsize := validationFee_le d
  have hlog := guard_log_le d f hf
  have hg : (guardPlan (cutOverlap d.R) f).value = output x := by
    simp only [guardPlan,Charged.thenDo_value,Charged.pay_value,familyPackPlan_value,x]
  refine ⟨u,n,hr,?_,?_,hframe⟩
  · have hb : MachineKit.Control.total work x+1 ≤ 2*(6416*(I.m+1)*(scaleBits d.R+1)) :=
      htotal.trans (Nat.mul_le_mul_left 2 hsize)
    have hl : Nat.clog 2 (inputMetric x+2)+1 ≤ 51*(scaleBits d.R+1) := by
      change Nat.clog 2 (inputMetric (familyPack (cutOverlap d.R) f)+2)+1 ≤ _
      omega
    calc
      _ ≤ _ := hwork
      _ ≤ (C*(2*(6416*(I.m+1)*(scaleBits d.R+1))))*(51*(scaleBits d.R+1)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left C hb) hl
      _ = _ := by ring
  · rw [hg]
    exact hvalue

end BlockFlow.Ipm.Nonlinear.Reachable.Validation
