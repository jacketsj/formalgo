import Engine.FlagRetryOwned
import Engine.FlagRetrySeed
import Engine.FlagRetryInvariant
import Engine.FlagRetryAdapter.Concrete
import MachineKit.MobileOutput
import MachineKit.VerifiedRegion

/-!
# Machine code for the owned controller over supplied regions

Each region implements one kernel of `FlagRetry.ownedPlan`. The
supplied regions enter through `Mobile.first`; routing uses `Wire`.
-/

namespace Engine.FlagRetry.Glue
open MachineKit.Control SlicedRetry

variable {P A : Type} [Layout P] [Layout A] [Inhabited A] [Formalgo.Code P Nat]

noncomputable def moreProbe :=
  compile_checked_probe(fun z : State P A => z.2 < z.1.1.2.1)

noncomputable def doneProbe :=
  compile_checked_probe(fun z : State P A => z.1.2.2 = 1)

noncomputable def preserveCode : KernelRegion (Kernel.act (preserve (P := P) (A := A))) :=
  onSnd incr (Input P × A × Nat)

def returnWire :
    Wire (fun y : (A × Nat) × Saved P => ((y.2.1, y.1), y.2.2)) :=
  let w := Wire.id ((A × Nat) × Saved P)
  (w.snd.fst.pair w.fst).pair w.snd.snd

noncomputable def advanceCode : KernelRegion (Kernel.act (advance (P := P) (A := A))) :=
  comp (f := fun y : (A × Nat) × Saved P => ((y.2.1, y.1), y.2.2))
    (g := fun x : (Input P × A × Nat) × Nat => (x.1, x.2 + 1))
    (returnWire.region (by unfold returnWire; wire_nodup)) (onSnd incr (Input P × A × Nat))

def gatherWire : Wire (fun z : State P A =>
    (z.1.1.1, (z.1.1.2.1, z.1.1.2.2, z.2))) :=
  let w := Wire.id (State P A)
  w.fst.fst.fst.pair (w.fst.fst.snd.fst.pair (w.fst.fst.snd.snd.pair w.snd))

def argumentWire : Wire (fun y : (P × P) × (Nat × (((Nat × List Nat) × Nat) × List Nat)) =>
    ((y.1.2, y.2.2.2), (y.1.1, y.2.1, y.2.2.1.1), y.2.2.1.2)) :=
  let w := Wire.id ((P × P) × (Nat × (((Nat × List Nat) × Nat) × List Nat)))
  (w.fst.snd.pair w.snd.snd.snd).pair
    ((w.fst.fst.pair (w.snd.fst.pair w.snd.snd.fst.fst)).pair w.snd.snd.fst.snd)

noncomputable def fetchCode (copy : VerifiedRegion (fun p : P => (p, p))) :
    KernelRegion (fetch copy.plan (A := A)).kernel :=
  let gather := (gatherWire (P := P) (A := A)).region (by unfold gatherWire; wire_nodup)
  let split := KernelRegion.ofMobile (copy.code.first (Nat × (Nat × List Nat) × Nat))
  let fill := second (second sliceCode (fillRows_positive _ _) Nat)
    (positive_second (fillRows_positive _ _) Nat) (P × P)
  let arrange := (argumentWire (P := P)).region (by unfold argumentWire; wire_nodup)
  (gather.thenDo (split.thenDo fill)).thenDo arrange

variable {f : P × List Nat → A × Nat}

noncomputable def nextCode (copy : VerifiedRegion (fun p : P => (p, p)))
    (a : VerifiedRegion f) : KernelRegion (ownedNextPlan copy.plan f a.plan).kernel :=
  .branch doneProbe preserveCode
    (((fetchCode copy).thenDo (.ofMobile (a.code.first (Saved P)))).thenDo advanceCode)

def zeroWire : Wire (fun y : Input P × A => ((y.1, y.2, (0 : Nat)), (0 : Nat))) :=
  let w := Wire.id (Input P × A)
  (w.fst.pair (w.snd.pair (Wire.zero _))).pair (Wire.zero _)

def resultWire : Wire (fun z : State P A => z.1.2) := (Wire.id (State P A)).fst.snd

/-- The initializer, the guarded loop and the final projection. -/
noncomputable def ownedCode [Loader P] [Layout.MetricBound P]
    (copy : VerifiedRegion (fun p : P => (p, p))) (a : VerifiedRegion f)
    (init : VerifiedRegion (fun x : Input P => (x, (default : A))))
    {c : Nat} (hinit : ∀ x, init.plan.cost x ≤ c) :
    KernelRegion (ownedPlan copy.plan f a.plan).kernel :=
  letI := a.growth
  let bound : OutputBound f := Classical.choice (a.code.outputBound a.plan.correct)
  let zeros := (zeroWire (P := P) (A := A)).region (by unfold zeroWire; wire_nodup)
  let enter := ((KernelRegion.ofMobile init.code).thenDo zeros).expand
    (seedExpansion init.plan hinit)
  let body := (nextCode copy a).expand (ownedExpansion copy.plan f a.plan)
  let loop := KernelRegion.loop moreProbe body
    (iterationBound bound (ownedNextPlan copy.plan f a.plan).cost)
  let leave := (resultWire (P := P) (A := A)).region (by unfold resultWire; wire_nodup)
  (enter.thenDo loop).thenDo leave

/-! ## Copying a reservation -/

def lengthWire : Wire (fun x : (P × Nat × Nat) × (Nat × List Nat) => ((x.1.2.1, x.1.2.2), x)) :=
  let w := Wire.id ((P × Nat × Nat) × (Nat × List Nat))
  (w.fst.snd.fst.pair w.fst.snd.snd).pair w

def fillWire : Wire (fun w : Nat × (P × Nat × Nat) × (Nat × List Nat) =>
    (w.2.1, (w.1, w.2.2.1, w.2.2.2))) :=
  let w := Wire.id (Nat × (P × Nat × Nat) × (Nat × List Nat))
  w.snd.fst.pair (w.fst.pair (w.snd.snd.fst.pair w.snd.snd.snd))

def cursorWire : Wire (fun z : (P × Nat × Nat) × ((Nat × Nat × List Nat) × List Nat) =>
    ((z.2.1.2.1, z.2.1.1), ((z.1.1, z.1.2.1, z.1.2.2, z.2.2), z.2.1.2.2))) :=
  let w := Wire.id ((P × Nat × Nat) × ((Nat × Nat × List Nat) × List Nat))
  (w.snd.fst.snd.fst.pair w.snd.fst.fst).pair
    ((w.fst.fst.pair (w.fst.snd.fst.pair (w.fst.snd.snd.pair w.snd.snd))).pair
      w.snd.fst.snd.snd)

def outputWire : Wire (fun w : Nat × (P × Nat × Nat × List Nat) × List Nat =>
    (w.2.1, (w.1, w.2.2))) :=
  let w := Wire.id (Nat × (P × Nat × Nat × List Nat) × List Nat)
  w.snd.fst.pair (w.fst.pair w.snd.snd)

/-- Compute `k * n`, fill the segment and advance the cursor. -/
noncomputable def reserveCode :=
  let pick := (lengthWire (P := P)).region (by unfold lengthWire; wire_nodup)
  let size := onFst mulPair ((P × Nat × Nat) × (Nat × List Nat))
  let place := (fillWire (P := P)).region (by unfold fillWire; wire_nodup)
  let fill := second cutCode (fillRows_positive _ _) (P × Nat × Nat)
  let split := (cursorWire (P := P)).region (by unfold cursorWire; wire_nodup)
  let advanceCursor := onFst addPair ((P × Nat × Nat × List Nat) × List Nat)
  let finish := (outputWire (P := P)).region (by unfold outputWire; wire_nodup)
  ((comp pick (comp size place)).thenDo fill).thenDo (comp split (comp advanceCursor finish))

end Engine.FlagRetry.Glue
