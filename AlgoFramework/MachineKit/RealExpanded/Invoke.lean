import MachineKit.RealExpanded.CallFrame
import MachineKit.RealExpanded.CallCertificate

/-!
# Callable structural algorithm in shared real memory

The original certified natural compiler program runs between the
native packet adapters. A bounded output copy materializes its
encoded result in the caller's contiguous region, then actual
stride-four clearing makes both natural channels reusable. All
other real data and descriptor fields survive the entire call.
-/
namespace MachineKit.RealExpanded
open Formalgo Formalgo.Lib.IR Engine Engine.NativeReal
open MachineKit.Portable

/-- A static real RAM region for invoking the original Portable
program through the caller descriptor at address r. -/
noncomputable def invoke (p : Prog) (r : Nat) : Engine.NativeReal.Code :=
  ((((prepareCall r).thenDo importPackets).thenDo (region (flat p) 0)).thenDo
    (exportPackets r)).thenDo (resetCall r)

variable {I O : Type} [Formalgo.Code I Nat] [Formalgo.Code O Nat]

/-- Full physical round trip for any certified structural algorithm.

The retained reservation N must dominate the certificate's uniform
allocation bound. The verified encoded output occupies the initial
part of the destination array. The adapter reads the whole reserved
prefix, so it needs no mathematical output length at runtime.
The descriptor and every other real payload cell remain available
for subsequent calls. The input and output arrays can overlap. -/
-- Sketch: Copy the descriptor controls, physically import the
-- contiguous encoded input, apply the genuine compiled region,
-- physically export the encoded output prefix, then clear both
-- natural channels. The write sets compose to exactly the allowed
-- caller frame and destination reservation.
theorem invoke_certificate {p : Prog} {spec : IOSpec I O} {budget : I → Nat}
    (c : Certificate p spec budget) :
    ∃ K C : Nat, ∀ (x : I) (r B S D N : Nat) (t : Memory),
      CallFrame r B S (Formalgo.Code.encode (Value:=Nat) x).length D N t →
      K*(budget x+1) ≤ N →
      (∀ j (hj : j<(Formalgo.Code.encode (Value:=Nat) x).length),
        t.read (S+j)=((Formalgo.Code.encode (Value:=Nat) x)[j]:ℝ)) →
      (∀ j, t.read (memAddr B j)=0 ∧ t.read (tapeAddr B j)=0) →
      ∃ (y : O) (u : Memory) (n : Nat),
        spec.valid x y ∧
        (invoke p r).Runs sem t u n ∧
        n ≤ C*(budget x+1)*(Nat.clog 2 (inputMetric x+2)+1)+19*N+50 ∧
        (Formalgo.Code.encode (Value:=Nat) y).length ≤ N ∧
        (∀ j (hj : j<(Formalgo.Code.encode (Value:=Nat) y).length),
          u.read (D+j)=((Formalgo.Code.encode (Value:=Nat) y)[j]:ℝ)) ∧
        (∀ j, u.read (memAddr B j)=0 ∧ u.read (tapeAddr B j)=0) ∧
        PreservesOutside t u (callCell B D N) ∧
        CallFrame r B S (Formalgo.Code.encode (Value:=Nat) x).length D N u := by
  obtain ⟨K,C,hcall⟩ := certificate_call c
  refine ⟨K,C,?_⟩
  intro x r B S D N t hframe hN hsource hblank
  let xs := Formalgo.Code.encode (Value:=Nat) x
  have hB : 25≤B := by have := hframe.descriptorLo; have := hframe.descriptorHi; omega
  have hdB := hframe.destHi
  obtain ⟨v,hv,hsrc,hlen,hprep⟩ := prepareCall_runs hframe
  have hprep' : PreservesOutside t v (structuralCell B) := hprep.mono (fun _ h => .inl h)
  have hframeV := hframe.preserve (hprep'.mono (fun _ h => .inl h))
  have hsourceV (j : Nat) (hj : j<xs.length) : v.read (S+j)=(xs[j]:ℝ) :=
    (hprep _ (by have := hframe.sourceLo; omega)).trans (hsource j hj)
  have hmemV (i : Nat) : v.read (memAddr B i)=0 :=
    (hprep _ (by unfold memAddr; omega)).trans (hblank i).1
  have htapeV (i : Nat) : v.read (tapeAddr B i)=0 :=
    (hprep _ (by unfold tapeAddr; omega)).trans (hblank i).2
  obtain ⟨w,hw,hrepW,himport⟩ := import_initial S B xs v hsrc hlen hframeV.base
    hframeV.sourceLo hframeV.sourceHi hsourceV htapeV hmemV
  have hframeW := hframeV.preserve (himport.mono (fun _ h => .inl h))
  obtain ⟨y,f,z,k,hvalid,hz,hcost,hrepZ,hstruct,hsize,hsuffix,hout⟩ := hcall x B w hrepW
  have hframeZ := hframeW.preserve (hstruct.mono (fun _ h => .inl h))
  obtain ⟨q,hq,hcopy,hexport⟩ := export_trace r B xs.length D N z hframeZ.descriptorLo
    hframeZ.base hframeZ.inputLength hframeZ.dest hframeZ.capacity hframeZ.destLo hframeZ.destHi
  have hframeQ := hframeZ.preserve (hexport.mono (fun _ h =>
    h.elim (fun h => .inl (.inl h.2)) Or.inr))
  have hsuffixQ (j : Nat) (hj : N≤j) : q.read (memAddr B j)=0 ∧ q.read (tapeAddr B j)=0 := by
    obtain ⟨hm,ht⟩ := hsuffix j (hN.trans hj)
    constructor
    · exact (hexport _ (by unfold memAddr; omega)).trans hm
    · exact (hexport _ (by unfold tapeAddr; omega)).trans ht
  obtain ⟨u,hu,hblankU,hreset⟩ := resetCall_runs hframeQ hsuffixQ
  let n := 2+(8*xs.length+23)+k+(5*N+10)+(6*N+15)
  have hlenX : xs.length≤N := by dsimp only [xs]; omega
  have hlenY : (Formalgo.Code.encode (Value:=Nat) y).length≤N := by omega
  have hkeep : PreservesOutside t u (callCell B D N) := by
    intro a ha
    have hs : ¬structuralCell B a := fun h => ha (.inl h)
    have he : ¬((16≤a ∧ a<24) ∨ (D≤a ∧ a<D+N)) := by
      rintro (h | h)
      · exact ha (.inl (.inl h.2))
      · exact ha (.inr h)
    exact (hreset a hs).trans ((hexport a he).trans ((hstruct a hs).trans
      ((himport a hs).trans (hprep' a hs))))
  refine ⟨y,u,n,hvalid,((((hv.thenDo hw).thenDo hz).thenDo hq).thenDo hu),
    ?_,hlenY,?_,hblankU,hkeep,hframe.preserve hkeep⟩
  · dsimp only [n]
    omega
  · intro j hj
    have hn : j<N := hj.trans_le hlenY
    have hd : ¬structuralCell B (D+j) := interval_outside
      (by have := hframe.destLo; omega) (by omega)
    rw [hreset _ hd,hcopy j hn,hrepZ.tape,hout j hj]

end MachineKit.RealExpanded
