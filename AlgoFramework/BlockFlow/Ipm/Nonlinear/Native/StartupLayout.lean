import BlockFlow.Ipm.Nonlinear.Native.PricingLayoutInput
import BlockFlow.Ipm.Nonlinear.Native.ScaleService

/-! # Flat input for computing the native startup data scale

The first 28 cells are the objective interpreter controls; the next
46 are the scale scan controls. Cell 74 receives the computed scale,
and the following five cells are the native doubling block. An
optional reserved suffix of the header supports further numerical
controls. Five edge columns are shared by both scans; the bank and
packed circuit follow them. The source contains no objective value.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Startup

open Engine NativeReal NativeReal.RegisterProgram
open Applications Applications.Circuit.Reverse.Native

variable (I : BlockInstance) (c : Circuit I.J) (f : Fin I.m → ℝ) (L ε δ : ℝ)

def edgeAddress (r pad k : ℕ) := r+80+pad+k*I.m
def bankAddress (r : ℕ := 0) (pad : ℕ := 0) := edgeAddress I r pad 5
def streamAddress (r : ℕ := 0) (pad : ℕ := 0) := bankAddress I r pad + bankSize I.J c.size

/-- Address-only control records, original numerical data and
initial zero padding. The objective pointer addresses a blank
bank which will be populated by the physical circuit service. -/
def header (r : ℕ := 0) (pad : ℕ := 0) : List ℝ :=
  let a k := edgeAddress I r pad k
  let b := bankAddress I r pad
  let p := streamAddress I c r pad
  let q := p+4*(program c).length
  [(0:ℝ),I.m,1,a 0,a 1,a 3,a 4,b,I.J] ++ List.replicate 8 0 ++
    [(p:ℝ),↑q,1] ++ List.replicate 8 0 ++
    [(0:ℝ),I.m,1,a 1,a 2,a 3,a 4,↑(r+74),1,I.n,L,ε,δ,Objective.valueCell I c b] ++
    List.replicate (38+pad) 0

theorem header_length (r pad : ℕ) : (header I c L ε δ r pad).length = 80+pad := by
  simp [header]
  omega

def edgeData : Fin 5 → Fin I.m → ℝ :=
  ![fun i => ((I.group i).val : ℝ),I.lower,I.upper,I.coeff,f]

def edgeColumns : List ℝ := (List.ofFn (edgeData I f)).flatMap List.ofFn

def payloadLength (pad : ℕ := 0) : ℕ :=
  80+pad+5*I.m+bankSize I.J c.size+4*(program c).length

def front (r : ℕ := 0) (pad : ℕ := 0) : List ℝ :=
  List.replicate r (payloadLength I c pad : ℝ) ++ header I c L ε δ r pad

def columns (r : ℕ := 0) (pad : ℕ := 0) : List ℝ :=
  front I c L ε δ r pad ++ edgeColumns I f

def blank : List ℝ := List.replicate (bankSize I.J c.size) 0

def streamData (r : ℕ := 0) (pad : ℕ := 0) : List ℝ :=
  words (Objective.registers I c (bankAddress I r pad)) (program c)

def source (r : ℕ := 0) (pad : ℕ := 0) : List ℝ :=
  columns I c f L ε δ r pad ++ blank I c ++ streamData I c r pad

private theorem flat_length {k m : ℕ} (v : Fin k → Fin m → ℝ) :
    ((List.ofFn v).flatMap List.ofFn).length = k*m := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.ofFn_succ,List.flatMap_cons,List.length_append,List.length_ofFn,ih,
      Nat.succ_mul,Nat.add_comm]

theorem edgeColumns_length : (edgeColumns I f).length = 5*I.m := flat_length _

theorem front_length (r pad : ℕ) : (front I c L ε δ r pad).length = r+80+pad := by
  simp only [front,List.length_append,List.length_replicate,header_length,Nat.add_assoc]

theorem columns_length (r pad : ℕ) : (columns I c f L ε δ r pad).length = bankAddress I r pad := by
  simp only [columns,List.length_append,front_length,edgeColumns_length,bankAddress,edgeAddress]

theorem source_length (r pad : ℕ) : (source I c f L ε δ r pad).length =
    streamAddress I c r pad+4*(program c).length := by
  simp only [source,List.length_append,columns_length,blank,List.length_replicate,
    streamData,words_length,streamAddress]
  rfl

theorem source_length_payload (r pad : ℕ) : (source I c f L ε δ r pad).length =
    r+payloadLength I c pad := by
  rw [source_length]
  change r+80+pad+5*I.m+bankSize I.J c.size+4*(program c).length =
    r+(80+pad+5*I.m+bankSize I.J c.size+4*(program c).length)
  omega

theorem source_bound (r pad : ℕ) : (source I c f L ε δ r pad).length ≤
    r+pad+5*I.m+30*c.size+6*I.J+83 := by
  have h : (program c).length ≤ 7*c.size+I.J := gradient_length c _ _
  rw [source_length]
  change r+80+pad+5*I.m+(2*I.J+2*c.size+3)+4*(program c).length ≤ _
  omega

end BlockFlow.Ipm.Nonlinear.Native.Startup
