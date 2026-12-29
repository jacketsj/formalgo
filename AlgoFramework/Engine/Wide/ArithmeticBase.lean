import Engine.Wide.Arithmetic
import Engine.Wide.BankConvert
import Engine.Wide.BitsAddExact
import MachineKit.VerifiedMoving

/-! # Scalar control and binary reply framing

Equality is a single indexed traversal. The final reply is clamped
to the explicitly supplied width, so every persistent bit is bounded
even for malformed columns, missing cells, or an unusual operation.
-/
namespace Engine.Wide.VM

open Engine MachineKit.Control

/-- Contract for an independently verified binary operation such as
multiplication or division, including the zero-width case. -/
structure BinaryProvider (f : Nat → Nat → Nat) where
  out : Bits.Pair → List Nat
  code : VerifiedRegion out
  exact : ∀ L a b, a < 2^L → b < 2^L → f a b < 2^L →
    out (Bits.encode L a,Bits.encode L b)=Bits.encode L (f a b)
  priced : ∃ K d : Nat, ∀ L a b, a < 2^L → b < 2^L → f a b < 2^L →
    code.plan.cost (Bits.encode L a,Bits.encode L b)  ≤  K*(L+1)^d

def arithmeticPair (x : Args) : Bits.Pair := x.2.2.2

def literalArgs (x : Args) : Bank.EncodeInput := (x.2.2.1,x.2.1)

def withFlag (xs : List Nat) : Reply := (xs,0)

def eqStep (p : Bits.Pair) (s j : Nat) :=
  if Coordinates.read p.1 j=Coordinates.read p.2 j then s else 0

def eqInit (p : Bits.Pair) : Nat := if p.1.length=p.2.length then 1 else 0

def equalFlag (p : Bits.Pair) :=
  (List.range p.1.length).foldl (eqStep p) (eqInit p)

def equalReply (p : Bits.Pair) : Reply := (p.2,equalFlag p)

def equalPlan : Algorithm equalReply :=
  (((Algorithm.rangeFoldKeeping eqStep).prepare (fun p : Bits.Pair => (p.1.length,p,eqInit p))).map
    (fun z => (z.1.2,z.2)))
def equalWork (p : Bits.Pair) := 2*p.1.length+6

theorem equal_cost (p : Bits.Pair) : equalPlan.cost p  ≤  equalWork p := by
  change 1+(2*p.1.length+3+1)+1 ≤ _
  unfold equalWork
  omega

instance : Growth equalWork := by unfold equalWork; infer_instance

noncomputable def equalRegion : VerifiedRegion equalReply := verified_bounded(equalPlan,equalWork,equal_cost)

-- Sketch: Before index k, the flag is its initial value precisely
-- when all visited cells agree.
private theorem equal_prefix (p : Bits.Pair) (s k : Nat) :
    (List.range k).foldl (eqStep p) s =
      if ∀ j, j < k → Coordinates.read p.1 j=Coordinates.read p.2 j then s else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,ih,eqStep]
    by_cases hn : Coordinates.read p.1 k=Coordinates.read p.2 k
    · rw [if_pos hn]
      have he : (∀ j, j < k → Coordinates.read p.1 j=Coordinates.read p.2 j) ↔
          (∀ j, j < k+1 → Coordinates.read p.1 j=Coordinates.read p.2 j) := by
        constructor
        · intro h j hj
          by_cases ht : j=k
          · simpa [ht] using hn
          · exact h j (by omega)
        · intro h j hj
          exact h j (by omega)
      simp only [he]
    · rw [if_neg hn,if_neg]
      intro h
      exact hn (h k (by omega))

theorem equal_flag_exact (p : Bits.Pair) (hlen : p.1.length=p.2.length) :
    equalFlag p=if p.1=p.2 then 1 else 0 := by
  unfold equalFlag
  rw [equal_prefix]
  have he : (∀ j, j < p.1.length → Coordinates.read p.1 j=Coordinates.read p.2 j) ↔ p.1=p.2 := by
    constructor
    · intro h
      apply Coordinates.ext rfl hlen.symm
      funext j
      exact h j.val j.isLt
    · intro h
      rw [h]
      simp
  unfold eqInit
  simp only [if_pos hlen,he]

theorem equal_reply_encode {L a b : Nat} (ha : a < 2^L) (hb : b < 2^L) :
    equalReply (Bits.encode L a,Bits.encode L b)=
      (Bits.encode L b,if a=b then 1 else 0) := by
  have h : Bits.encode L a=Bits.encode L b ↔ a=b := by
    constructor
    · intro he
      rw [← Bits.decode_encode ha,← Bits.decode_encode hb,he]
    · intro he
      rw [he]
  unfold equalReply
  rw [equal_flag_exact _ (by simp)]
  simp only [h]

abbrev ClampInput := Reply × Nat

def clampCell (x : ClampInput) (j : Nat) := min 1 (Coordinates.read x.1.1 j)

def clamp (x : ClampInput) : Reply :=
  (Coordinates.tabulate x.2 (clampCell x),min 1 x.1.2)

def clampPlan : Algorithm clamp :=
  (Algorithm.fillRows (fun x : ClampInput => x.2) clampCell).map (fun z => (z.2,min 1 z.1.1.2))
def clampWork (x : ClampInput) := 3*x.2+5

theorem clamp_cost (x : ClampInput) : clampPlan.cost x  ≤  clampWork x := by
  change x.2+1+(2*x.2+3)+1 ≤ _
  unfold clampWork
  omega

instance : Growth clampWork := by unfold clampWork; infer_instance

noncomputable def clampRegion : VerifiedRegion clamp := verified_bounded(clampPlan,clampWork,clamp_cost)

theorem clamp_safe (x : ClampInput) : ∀ v∈(clamp x).1,v  ≤  1 := by
  intro v hv
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
  exact min_le_left _ _

theorem clamp_length (x : ClampInput) : (clamp x).1.length=x.2 := Coordinates.length_tabulate _ _

theorem clamp_flag (x : ClampInput) : (clamp x).2 ≤ 1 := min_le_left _ _

-- Sketch: An already represented column and binary flag are fixed.
theorem clamp_encode (L n flag : Nat) (h : flag ≤ 1) :
    clamp ((Bits.encode L n,flag),L)=(Bits.encode L n,flag) := by
  apply Prod.ext
  · apply Coordinates.ext (n := L) (clamp_length _) (Bits.length_encode _ _)
    funext i
    change Coordinates.read (Coordinates.tabulate L (clampCell ((Bits.encode L n,flag),L))) i.val =
      Coordinates.read (Bits.encode L n) i.val
    rw [Coordinates.read_tabulate _ i.isLt]
    apply min_eq_right
    have hi : i.val < (Bits.encode L n).length := by rw [Bits.length_encode]; exact i.isLt
    rw [Coordinates.read,List.getElem?_eq_getElem hi]
    exact Bits.mem_encode (List.getElem_mem hi)
  · exact min_eq_right h

end Engine.Wide.VM
