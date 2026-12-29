import BlockFlow.Applications.Circuit.Local.Guarded
import BlockFlow.Applications.Circuit.Precision.Ratio.Signed
import Engine.Tabulate
import MachineKit.ListGrowth

/-! # Rational leaves for the actual finite circuit evaluator -/
namespace BlockFlow.Applications.Circuit.Precision.Rational
open Engine SignedRatio FloatWords Precision.Physical Precision.Physical.Width
open FloatWords.Ratio Gen.Curvature MachineKit.Control
open Formalgo Formalgo.Lib.IR

abbrev RatRow := Nat × Nat × Nat × SignedRatio.Ratio
abbrev Packet := Header × List SignedRatio.Ratio × List RatRow

def normalizeRow (S : Nat) (row : RatRow) : Row :=
  if row.1=1 then (row.1,row.2.1,row.2.2.1,sourceConvert (S,row.2.2.2))
  else (row.1,row.2.1,row.2.2.1,zeroWord)

def normalizePacket (x : Packet) : Static :=
  (x.1,x.2.1.map (fun a=>sourceConvert (x.1.2.1,a)),x.2.2.map (normalizeRow x.1.2.1))

/-- Runtime original rational literal at every constant vertex;
other vertices retain the original local gate indices. -/
def GateRep {J n : ℕ} (W : Nat) (g : Gate J n) (row : RatRow) : Prop :=
  SignedRatio.Fits row.2.2.2 W ∧ match g with
  | .input j => row.1=0 ∧ row.2.1=j.val ∧ row.2.2.1=0
  | .constant a _ => row.1=1 ∧ row.2.1=0 ∧ row.2.2.1=0 ∧ SignedRatio.model row.2.2.2=a
  | .add i j => row.1=2 ∧ row.2.1=i.val ∧ row.2.2.1=j.val
  | .mul i j => row.1=3 ∧ row.2.1=i.val ∧ row.2.2.1=j.val
  | .div i j => row.1=4 ∧ row.2.1=i.val ∧ row.2.2.1=j.val

inductive RowsRep {J : ℕ} (W : Nat) : {n : ℕ} → DAG J n → List RatRow → Prop
  | nil : RowsRep W .empty []
  | snoc {n : Nat} {d : DAG J n} {rows : List RatRow} {g : Gate J n} {r : RatRow} :
      RowsRep W d rows → GateRep W g r → RowsRep W (.snoc d g) (rows++[r])

theorem normalize_gate {J n : ℕ} {g : Gate J n} {row : RatRow} {W : Nat}
    (h : GateRep W g row) (b : Nat) :
    normalizeRow (scale b) row=gateRow (literalRound b) g := by
  cases g with
  | constant a ha =>
    obtain ⟨_,h1,h2,h3,he⟩ := h
    simp only [normalizeRow,h1,h2,h3,gateRow,if_true]
    rw [source_value _ _ (he ▸ ha),he]
  | input j =>
    obtain ⟨_,h1,h2,h3⟩ := h
    simp [normalizeRow,h1,h2,h3,gateRow]
  | add i j =>
    obtain ⟨_,h1,h2,h3⟩ := h
    simp [normalizeRow,h1,h2,h3,gateRow]
  | mul i j =>
    obtain ⟨_,h1,h2,h3⟩ := h
    simp [normalizeRow,h1,h2,h3,gateRow]
  | div i j =>
    obtain ⟨_,h1,h2,h3⟩ := h
    simp [normalizeRow,h1,h2,h3,gateRow]

-- Sketch: normalize the actual stored constant in every gate row
-- and reuse the source gate order. The proof-only literal completion
-- is read only at those represented constants.
theorem RowsRep.normalized {J n W : ℕ} {dag : DAG J n} {rs : List RatRow}
    (h : RowsRep W dag rs) (b : Nat) :
    rs.map (normalizeRow (scale b))=rows (literalRound b) dag := by
  induction h with
  | nil => rfl
  | snoc h g ih =>
    simp only [List.map_append,List.map_cons,List.map_nil,ih,rows_snoc,normalize_gate g]

theorem RowsRep.length {J n W : ℕ} {dag : DAG J n} {rs : List RatRow}
    (h : RowsRep W dag rs) : rs.length=n := by
  induction h with
  | nil => rfl
  | snoc h g ih => simp [ih]

theorem RowsRep.fits {J n W : ℕ} {dag : DAG J n} {rs : List RatRow}
    (h : RowsRep W dag rs) : ∀ r∈rs, SignedRatio.Fits r.2.2.2 W := by
  induction h with
  | nil => simp
  | snoc h g ih =>
    intro r hr
    rw [List.mem_append,List.mem_singleton] at hr
    rcases hr with hr|rfl
    · exact ih r hr
    · exact g.1

theorem RowsRep.widths {J n W : ℕ} {dag : DAG J n} {rs : List RatRow}
    (h : RowsRep W dag rs) (b : Nat) :
    LiteralWidths b (2*W+1) (literalRound b) dag := by
  induction h with
  | nil => trivial
  | @snoc n d rs g r h hg ih =>
    refine ⟨ih,?_⟩
    cases g with
    | constant a ha =>
      obtain ⟨hfit,_,_,_,he⟩ := hg
      have hvalue := source_value b r.2.2.2 (he ▸ ha)
      change LeafWidth b (2*W+1) (literalRound b a)
      rw [← he,← hvalue]
      exact source_width b W _ hfit
    | input => trivial
    | add => trivial
    | mul => trivial
    | div => trivial

def roundedInputs {J : Nat} (b : Nat) (x : Fin J→SignedRatio.Ratio) (j : Fin J) :=
  sourceConvert (scale b,x j)

theorem rounded_rep {J : Nat} (b : Nat) (input : Fin J→SignedRatio.Ratio)
    (x : Fin J→ℝ) (hx : ∀ j, SignedRatio.model (input j)=x j) (hpos : x∈posOrthant) :
    LeafRep b (literalRound b) (roundedInputs b input) x := by
  refine ⟨fun a _=>literal_valid _ _,fun j=>?_⟩
  rw [← hx j]
  exact source_rep b (input j) (by rw [hx j]; exact (hpos j).le)

theorem rounded_width {J W : Nat} (b : Nat) (input : Fin J→SignedRatio.Ratio)
    (hx : ∀ j, SignedRatio.Fits (input j) W) :
    ∀ j, LeafWidth b (2*W+1) (roundedInputs b input j) := fun j=>source_width b W _ (hx j)

def packet {J : Nat} (b W Q : Nat) (c : Circuit J)
    (rs : List RatRow) (input : Fin J→SignedRatio.Ratio) : Packet :=
  let E := 2*W+1
  let A := b+2*Nat.clog 2 Q+3
  ((b,scale b,cap b A E c.size Q,c.out.val),List.ofFn input,rs)

theorem normalize_packet {J W : Nat} (b Q : Nat) (c : Circuit J)
    (rs : List RatRow) (input : Fin J→SignedRatio.Ratio) (hrows : RowsRep W c.dag rs) :
    normalizePacket (packet b W Q c rs input) =
      sourceStatic b (cap b (b+2*Nat.clog 2 Q+3) (2*W+1) c.size Q) c
        (literalRound b) (roundedInputs b input) := by
  unfold normalizePacket packet sourceStatic roundedInputs
  rw [hrows.normalized b, List.map_ofFn]
  rfl

-- Sketch: carry the represented rational input through actual
-- leaf conversions and the compiled finite evaluator. No callback
-- result is assumed; its local gradient is the returned word list.
def answer (x : Packet) : Physical.Answer := evaluatorOutput (normalizePacket x)

noncomputable def gradient {J : Nat} (b W Q : Nat) (c : Circuit J)
    (rs : List RatRow) (input : Fin J→SignedRatio.Ratio) : Fin J→ℝ :=
  fun j=>signedReal b ((answer (packet b W Q c rs input)).2.getD j.val default)

theorem answer_exact {J W : Nat} (b Q : Nat) (c : Circuit J) (rs : List RatRow)
    (hrows : RowsRep W c.dag rs) (input : Fin J→SignedRatio.Ratio) (x : Fin J→ℝ)
    (hx : ∀ j, SignedRatio.model (input j)=x j) (hfit : ∀ j, SignedRatio.Fits (input j) W)
    (hpos : x∈posOrthant) (hs : c.SafeAtZero) (hb : 1≤b) (hQ : 1≤Q)
    (hn : c.size≤Q) (hdeg : ∀ i : Fin c.size,c.dag.degrees[i.val]≤Q) :
    answer (packet b W Q c rs input) =
      ((finiteService b c (literalRound b) (roundedInputs b input)).cost,
        (finiteService b c (literalRound b) (roundedInputs b input)).gradient.toList) := by
  obtain ⟨A,hA⟩ := Width.service
  have ⟨_,he,_⟩ := hA b (2*W+1) hb c (literalRound b) (roundedInputs b input) x
      (rounded_rep b input x hx hpos) hs hpos (hrows.widths b) (rounded_width b input hfit) Q hQ hn hdeg
  unfold answer
  rw [normalize_packet b Q c rs input hrows]
  exact he

theorem gradient_exact {J W : Nat} (b Q : Nat) (c : Circuit J) (rs : List RatRow)
    (hrows : RowsRep W c.dag rs) (input : Fin J→SignedRatio.Ratio) (x : Fin J→ℝ)
    (hx : ∀ j, SignedRatio.model (input j)=x j) (hfit : ∀ j, SignedRatio.Fits (input j) W)
    (hpos : x∈posOrthant) (hs : c.SafeAtZero) (hb : 1≤b) (hQ : 1≤Q)
    (hn : c.size≤Q) (hdeg : ∀ i : Fin c.size,c.dag.degrees[i.val]≤Q) (j : Fin J) :
    gradient b W Q c rs input j =
      signedReal b (finiteService b c (literalRound b) (roundedInputs b input)).gradient[j.val] := by
  unfold gradient
  rw [answer_exact b Q c rs hrows input x hx hfit hpos hs hb hQ hn hdeg]
  have hj : j.val < (finiteService b c (literalRound b) (roundedInputs b input)).gradient.toList.length := by simp
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,Option.getD_some,Vector.getElem_toList]

end BlockFlow.Applications.Circuit.Precision.Rational
