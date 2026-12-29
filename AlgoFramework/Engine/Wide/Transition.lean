import Engine.Wide.BankConvert
import Engine.Wide.Effect

/-! # The two reads and one write of the small-word interpreter

The instruction table and the bank are retained across the
arithmetic operation. Only the two fixed-width arguments are
passed to the arithmetic region. Address decoding is capped
at the length of an address range.
-/
namespace Engine.Wide.VM

abbrev Header := Nat × Nat × Nat × Nat × Nat × List Nat
abbrev State := Header × List Nat
def fuel (x : State) := x.1.1
def flag (x : State) := x.1.2.1
def pc (h : Header) := h.2.2.1
def width (h : Header) := h.2.2.2.1
def extent (h : Header) := h.2.2.2.2.1
def program (h : Header) := h.2.2.2.2.2
def instruction (h : Header) := fetch (program h) (pc h)

abbrev HeaderRow := Row × Header
abbrev Pending := List Nat × HeaderRow
abbrev Located := List Nat × Nat × HeaderRow
abbrev Saved := List Nat × Nat × HeaderRow

def issue (x : State) : Bank.ReadInput × HeaderRow :=
  let r := instruction x.1
  ((width x.1,left r,x.2),r,x.1)

def pointer (z : Bank.ReadOutput × HeaderRow) : Bank.DecodeInput × Pending :=
  ((extent z.2.2,z.1.1),z.1.2,z.2)

def second (z : Bank.DecodeOutput × Pending) : Bank.ReadInput × Located :=
  let r := z.2.2.1
  let h := z.2.2.2
  ((width h,source (extent h) r z.1.1,z.2.1),z.1.2,target (extent h) r z.1.1,z.2.2)

def operands (z : Bank.ReadOutput × Located) : Args × Saved :=
  let r := z.2.2.2.1
  let h := z.2.2.2.2
  ((tag r,literal r,width h,z.2.1,z.1.1),z.1.2,z.2.2)

def store (z : Reply × Saved) : Bank.WriteInput × Header :=
  let r := z.2.2.2.1
  let h := z.2.2.2.2
  ((width h,z.2.2.1,z.1.1,z.2.1),
    h.1-1,stopped r,advance r z.1.2,width h,extent h,program h)

def arguments (x : State) : Args × Saved :=
  let u := issue x
  let v := pointer (Bank.read u.1,u.2)
  let w := second (Bank.decodeCapped v.1,v.2)
  operands (Bank.read w.1,w.2)

def commit (z : Reply × Saved) : State :=
  let w := store z
  (w.2,Bank.write w.1)

def step (a : Arithmetic) (x : State) : State :=
  let z := arguments x
  commit (a.out z.1,z.2)

theorem step_fuel (a : Arithmetic) (x : State) : fuel (step a x) = fuel x-1 := rfl

end Engine.Wide.VM
