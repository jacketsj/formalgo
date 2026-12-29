import Engine.Wide.Bank

/-! # Conversions at the small-word boundary

Encoding consumes one small natural by repeated division by two.
Decoding an address uses a Horner fold in decreasing bit position,
with the supplied small cap applied after every digit. Thus neither
region needs to materialize an unbounded decoded integer.
-/
namespace Engine.Wide.Bank

open Engine MachineKit.Control

abbrev EncodeInput := Nat × Nat

def encodeScalar (x : EncodeInput) : List Nat := Bits.encode x.1 x.2

private def quotient : Nat → Nat → Nat
  | 0,n => n
  | k+1,n => quotient k (n/2)

private theorem quotient_succ_right (k n : Nat) :
    quotient (k+1) n=quotient k n/2 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change quotient (k+1) (n/2)=quotient k (n/2)/2
    exact ih (n/2)

private theorem encode_succ_append (k n : Nat) :
    Bits.encode (k+1) n=Bits.encode k n++[quotient k n%2] := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    change n%2::Bits.encode (k+1) (n/2)=n%2::(Bits.encode k (n/2)++[quotient k (n/2)%2])
    rw [ih]

def encodeStep (s : Nat × List Nat) (j : Nat) : Nat × List Nat :=
  (s.1/2,s.2.set j (s.1%2))

-- Sketch: The indexed loop stores exactly one new low bit and
-- divides the remaining small natural by two at each iteration.
private theorem encodePrefix_eq (L k n : Nat) (hk : k ≤ L) :
    (List.range k).foldl encodeStep (n,List.replicate L 0)=
      (quotient k n,Bits.encode k n++List.replicate (L-k) 0) := by
  induction k with
  | zero => simp [quotient,Bits.encode]
  | succ k ih =>
    have h : k ≤ L := by omega
    rw [List.range_succ,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,ih h,encodeStep]
    rw [quotient_succ_right,encode_succ_append]
    have hsub : L-k=(L-(k+1))+1 := by omega
    rw [hsub,List.replicate_succ,List.set_append_right _ _ (by simp)]
    simp [List.append_assoc]

def encodeInit := (Algorithm.appendRowsDefault Nat (fun x : EncodeInput => x.1)).map
  (fun z => (z.1.1,z.1.2,z.2))

def encodePlan : Algorithm encodeScalar :=
  ((encodeInit.thenDo (Algorithm.rangeFold encodeStep)).map Prod.snd).congr (by
    intro x
    change ((List.range x.1).foldl encodeStep (x.2,List.replicate x.1 0)).2=_
    rw [encodePrefix_eq x.1 x.1 x.2 le_rfl]
    simp [encodeScalar])

def encodeWork (x : EncodeInput) := 3*x.1+7

theorem encode_cost (x : EncodeInput) : encodePlan.cost x=encodeWork x := by
  change x.1+1+1+(2*x.1+3+1)+1=_
  unfold encodeWork
  omega

instance : Growth encodeWork := by unfold encodeWork; infer_instance

abbrev DecodeInput := Nat × List Nat
abbrev DecodeOutput := Nat × List Nat

/-- Return the address capped at the supplied small bound, together
with the original owned binary word. -/
def decodeCapped (x : DecodeInput) : DecodeOutput := (min x.1 (Bits.decode x.2),x.2)

def decodeStep (p : DecodeInput) (s j : Nat) :=
  min p.1 (2*s+Coordinates.read p.2 (p.2.length-1-j))

private theorem cap_step (cap a b : Nat) :
    min cap (2*min cap a+b)=min cap (2*a+b) := by
  by_cases h : a ≤ cap
  · rw [min_eq_right h]
  · have ha : cap ≤ a := by omega
    rw [min_eq_left ha,min_eq_left (by omega : cap ≤ 2*cap+b),min_eq_left (by omega : cap ≤ 2*a+b)]

-- Sketch: Horner evaluation visits most significant digits first.
-- Truncating the nonnegative accumulator at each step is exact
-- for the capped final result.
private theorem capped_reverse (cap : Nat) (xs : List Nat) :
    xs.reverse.foldl (fun s b => min cap (2*s+b)) 0=min cap (Bits.decode xs) := by
  induction xs with
  | nil => simp [Bits.decode]
  | cons a xs ih =>
    rw [List.reverse_cons,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,ih,Bits.decode,cap_step]
    rw [Nat.add_comm a]

private theorem reverse_cells (xs : List Nat) :
    Coordinates.tabulate xs.length (fun j => Coordinates.read xs (xs.length-1-j))=xs.reverse := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hlt : i < xs.length := by simpa using hj
    unfold Coordinates.tabulate Coordinates.read
    rw [List.getElem_map,List.getElem_range,← List.getElem?_reverse hlt,
      List.getElem?_eq_getElem hj,Option.getD_some]

private theorem decode_fold (x : DecodeInput) :
    (List.range x.2.length).foldl (decodeStep x) 0=min x.1 (Bits.decode x.2) := by
  rw [← capped_reverse x.1 x.2,← reverse_cells x.2]
  simp only [Coordinates.tabulate,List.foldl_map]
  rfl

def decodePlan : Algorithm decodeCapped :=
  (((Algorithm.rangeFoldKeeping decodeStep).prepare (fun x : DecodeInput => (x.2.length,x,0))).map
    (fun z => (z.2,z.1.2))).congr (by
      intro x
      change ((List.range x.2.length).foldl (decodeStep x) 0,x.2)=_
      rw [decode_fold]
      rfl)

def decodeWork (x : DecodeInput) := 2*x.2.length+6

theorem decode_cost (x : DecodeInput) : decodePlan.cost x=decodeWork x := by
  change 1+(2*x.2.length+3+1)+1=_
  unfold decodeWork
  omega

instance : Growth decodeWork := by unfold decodeWork; infer_instance

noncomputable def encodeTree : InvariantProgram encodePlan.kernel := .infer _
noncomputable def decodeTree : InvariantProgram decodePlan.kernel := .infer _
noncomputable def encodeCode := compile_invariant_region(encodeTree)
noncomputable def decodeCode := compile_invariant_region(decodeTree)

noncomputable def encodeRegion : VerifiedRegion encodeScalar :=
  VerifiedRegion.ofBound encodePlan encodeCode encodeWork (fun x => (encode_cost x).le)

noncomputable def decodeRegion : VerifiedRegion decodeCapped :=
  VerifiedRegion.ofBound decodePlan decodeCode decodeWork (fun x => (decode_cost x).le)

build_word encodeCompiled from (Mobile.certificate encodeCode (encodePlan.correct.bound (fun x => (encode_cost x).le)))
build_word decodeCompiled from (Mobile.certificate decodeCode (decodePlan.correct.bound (fun x => (decode_cost x).le)))

theorem encode_region_work (x : EncodeInput) : encodeRegion.plan.cost x=3*x.1+7 := rfl
theorem decode_region_work (x : DecodeInput) : decodeRegion.plan.cost x=2*x.2.length+6 := rfl

end Engine.Wide.Bank
