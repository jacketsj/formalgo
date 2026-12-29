import Engine.Wide.BitsShift
import Engine.RetainedFold

/-! Read-only operand retention for restoring division. The same
ripple kernel returns its original operands along with the newly
allocated result. A separate indexed scan tests a divisor for zero. -/
namespace Engine.Wide.Bits.Ripple
open Engine MachineKit.Control

def keep (x : Input) := (x,output x)
def keepLoop := Algorithm.rangeFoldKeeping step
def keepPlan : Algorithm keep :=
  allocate.thenDo (keepLoop.prepare fun z : Input × List Nat =>
    (width z.1,z.1,z.2,initial z.1))

def keepWork (x : Input) := 3*width x+7

theorem keep_cost (x : Input) : keepPlan.cost x≤keepWork x := by
  change width x+1+(1+(2*width x+3+1))≤_
  unfold keepWork
  omega

instance : Growth keepWork := by unfold keepWork width; infer_instance
noncomputable def keepRegion : VerifiedRegion keep := verified_bounded(keepPlan,keepWork,keep_cost)
end Engine.Wide.Bits.Ripple

namespace Engine.Wide.Bits
open Engine MachineKit.Control

def massStep (xs : List Nat) (s i : Nat) := s+min 1 (Coordinates.read xs i)
def mass (xs : List Nat) := (List.range xs.length).foldl (massStep xs) 0

def massPlan : Algorithm (fun xs : List Nat=>(xs,mass xs)) :=
  (Algorithm.rangeFoldKeeping massStep).prepare (fun xs : List Nat=>(xs.length,xs,0))

def massWork (xs : List Nat) := 2*xs.length+5

theorem mass_cost (xs : List Nat) : massPlan.cost xs≤massWork xs := by
  change 1+(2*xs.length+3+1)≤_
  unfold massWork
  omega

instance : Growth massWork := by unfold massWork; infer_instance
noncomputable def massRegion : VerifiedRegion (fun xs : List Nat=>(xs,mass xs)) :=
  verified_bounded(massPlan,massWork,mass_cost)

private theorem read_list (xs : List Nat) : (List.range xs.length).map (Coordinates.read xs)=xs := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp [Coordinates.read,List.getElem?_eq_getElem hj]

-- Sketch: The total of the clamped binary digits is zero iff
-- the decoded natural is zero. This proof is independent of
-- positional magnitude, which the scan never materializes.
theorem mass_eq_zero (xs : List Nat) (h : Binary xs) : mass xs=0 ↔ decode xs=0 := by
  have he : mass xs=xs.foldl (fun s b=>s+min 1 b) 0 := by
    calc
      _ = ((List.range xs.length).map (Coordinates.read xs)).foldl (fun s b=>s+min 1 b) 0 := by rw [List.foldl_map]; rfl
      _ = _ := by rw [read_list]
  have hfold (ys : List Nat) (s : Nat) : ys.foldl (fun t b=>t+min 1 b) s=s+ys.foldl (fun t b=>t+min 1 b) 0 := by
    induction ys generalizing s with
    | nil => simp
    | cons b ys ih =>
      simp only [List.foldl_cons,Nat.zero_add]
      rw [ih (s+min 1 b),ih (min 1 b)]
      omega
  have hcheck (ys : List Nat) (hy : Binary ys) : ys.foldl (fun s b=>s+min 1 b) 0=0 ↔ decode ys=0 := by
    induction ys with
    | nil => simp [decode]
    | cons b ys ih =>
      have hb := hy b (by simp)
      have ht := ih (fun v hv=>hy v (by simp [hv]))
      simp only [decode,List.foldl_cons,Nat.zero_add]
      rw [hfold ys (min 1 b),min_eq_right hb]
      omega
  rw [he]
  exact hcheck xs h

end Engine.Wide.Bits
