import BlockFlow.Ipm.Nonlinear.Native.PricingInput

/-! # Flat serialization for the native pricing check

The 65-cell control record precedes seven edge columns, one price
column, a blank objective register bank, and the packed circuit
stream. The load and correction scans read the same group, lower,
coefficient and flow columns. Addresses include a possible leading
padding offset, allowing installation away from address zero.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Pricing

open Engine NativeReal NativeReal.RegisterProgram
open Applications Applications.Circuit.Reverse.Native

variable (I : BlockInstance) (c : Circuit I.J) (f : Fin I.m → ℝ)
    (y : Fin I.n → ℝ) (ε δ : ℝ)

def edgeAddress (r k : ℕ) := r+65+k*I.m
def priceAddress (r : ℕ := 0) := edgeAddress I r 7
def baseAddress (r : ℕ := 0) := priceAddress I r+I.n
def streamAddress (r : ℕ := 0) := baseAddress I r+bankSize I.J c.size

/-- The single control header for both scans and the native circuit. -/
def header (r : ℕ := 0) : List ℝ :=
  let a k := edgeAddress I r k
  let b := baseAddress I r
  let p := streamAddress I c r
  let q := p+4*(program c).length
  [(0:ℝ),I.m,1,a 0,a 1,a 3,a 4,b,I.J] ++ List.replicate 8 0 ++
    [(p:ℝ),↑q,1] ++ List.replicate 8 0 ++
    [(0:ℝ),I.m,1,a 0,a 1,a 2,a 3,a 4,a 5,a 6,
      Certificate.gradientBase I c b,priceAddress I r,↑(r+58),1] ++
    List.replicate 16 0 ++ [(0:ℝ),0,0,Objective.valueCell I c b,ε,δ,0]

theorem header_length (r : ℕ) : (header I c ε δ r).length = 65 := by simp [header]

/-- Seven edge arrays in the order read by the correction pass. -/
def edgeData : Fin 7 → Fin I.m → ℝ :=
  ![fun i => ((I.group i).val : ℝ), I.lower, I.upper, I.coeff, f,
    fun i => ((I.G.head i).val : ℝ), fun i => ((I.G.tail i).val : ℝ)]

def edgeColumns : List ℝ := (List.ofFn (edgeData I f)).flatMap List.ofFn

def payloadLength : ℕ := 65+7*I.m+I.n+bankSize I.J c.size+4*(program c).length

def front (r : ℕ := 0) : List ℝ :=
  List.replicate r (payloadLength I c : ℝ) ++ header I c ε δ r

def columns (r : ℕ := 0) : List ℝ := front I c ε δ r ++ edgeColumns I f ++ List.ofFn y

def blank : List ℝ := List.replicate (bankSize I.J c.size) 0

def streamData (r : ℕ := 0) : List ℝ :=
  words (Objective.registers I c (baseAddress I r)) (program c)

def source (r : ℕ := 0) : List ℝ := columns I c f y ε δ r ++ blank I c ++ streamData I c r

private theorem flat_length {k m : ℕ} (v : Fin k → Fin m → ℝ) :
    ((List.ofFn v).flatMap List.ofFn).length = k*m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.flatMap_cons,List.length_append,List.length_ofFn,ih,Nat.succ_mul,Nat.add_comm]

theorem edgeColumns_length : (edgeColumns I f).length = 7*I.m := flat_length _

theorem front_length (r : ℕ) : (front I c ε δ r).length = r+65 := by
  simp [front,header_length]

theorem columns_length (r : ℕ) : (columns I c f y ε δ r).length = baseAddress I r := by
  simp only [columns,List.length_append,List.length_ofFn,front_length,edgeColumns_length,
    baseAddress,priceAddress,edgeAddress]

theorem source_length (r : ℕ) : (source I c f y ε δ r).length =
    streamAddress I c r+4*(program c).length := by
  simp only [source,List.length_append,columns_length,blank,List.length_replicate,
    streamData,words_length,streamAddress]
  rfl

theorem source_length_payload (r : ℕ) : (source I c f y ε δ r).length =
    r+payloadLength I c := by
  rw [source_length]
  change r+65+7*I.m+I.n+bankSize I.J c.size+4*(program c).length =
    r+(65+7*I.m+I.n+bankSize I.J c.size+4*(program c).length)
  omega

-- Sketch: The source contains only the original input data, the
-- fixed header, the shared bank and the linear-size circuit stream.
theorem source_bound_at (r : ℕ) : (source I c f y ε δ r).length ≤
    r+7*I.m+I.n+30*c.size+6*I.J+68 := by
  have h : (program c).length ≤ 7*c.size+I.J := gradient_length c _ _
  rw [source_length]
  change r+65+7*I.m+I.n+(2*I.J+2*c.size+3)+4*(program c).length ≤ _
  omega

theorem source_bound : (source I c f y ε δ).length ≤
    7*I.m+I.n+30*c.size+6*I.J+68 := by simpa using source_bound_at I c f y ε δ 0

end BlockFlow.Ipm.Nonlinear.Native.Pricing
