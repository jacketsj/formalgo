import MachineKit.Portable
import MachineKit.Decodes
import Formalgo.Core.Algorithm

/-! Standard tape coding for the interleaved layout of the portable backend.
The codes use natural-valued payloads, with one blank workspace cell for
each logical tape cell. -/
namespace MachineKit.Framed

open Formalgo Formalgo.Lib.IR MachineKit.Portable

variable {V : Type} [Inhabited V]

private def packetCell (xs : List Nat) (i : Nat) : Nat :=
  if h : i / 3 < xs.length then
    if i % 3 = 0 then 1 else if i % 3 = 1 then xs[i / 3] else 0
  else 0

/-- Encode each natural as `(1, n, 0)`, interleaved with blank cells. -/
private def frames (c : Cells V) (xs : List Nat) : List V :=
  List.ofFn (n := 6 * xs.length) fun i =>
    if i.val % 2 = 0 then c.pack (packetCell xs (i.val / 2)) else default

private def sampled (c : Cells V) (offset : Nat) (stream : Nat → V) : Nat → Nat :=
  fun i => c.unpack (stream (offset + 6 * i + 2))

/-- The first 20 cells are reserved for registers and scratch space. The
logical tape then begins with three blank cells (six physical cells). -/
@[reducible] def inputCode (c : Cells V) (A : Type*) [Code A Nat] : Code A V where
  encode x := List.replicate 26 default ++ frames c (Code.encode (Value := Nat) x)
  decode stream :=
    let x := (Code.decode (α := A) (sampled c 26 stream)).1
    (x, fun i => stream (26 + 6 * (Code.encode (Value := Nat) x).length + i))

/-- Outputs immediately follow the input packets. -/
@[reducible] def outputCode (c : Cells V) (B : Type*) [Code B Nat] : Code B V where
  encode y := frames c (Code.encode (Value := Nat) y)
  decode stream :=
    let y := (Code.decode (α := B) (sampled c 0 stream)).1
    (y, fun i => stream (6 * (Code.encode (Value := Nat) y).length + i))

def coding (c : Cells V) (A B : Type*) [Code A Nat] [Code B Nat] : TapeCoding A B Nat V :=
  @TapeCoding.standard A B Nat V (inputCode c A) (outputCode c B) _ _ _

private theorem zipRead (xs : List V) (a i : ℕ) (ha : a ≤ i) :
    ((xs.zipIdx a).foldr (fun (v, j) t => t.write j v)
      (⟨fun _ => default⟩ : Tape Nat V)).read i = (xs[i - a]?).getD default := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.foldr_cons]
    by_cases h : i = a
    · subst i
      simp [Tape.write]
    · simp only [Tape.write, if_neg h, show i - a = i - (a + 1) + 1 by omega,
        List.getElem?_cons_succ]
      simpa only [Tape.write] using ih (a + 1) (by omega)

private theorem frames_read (c : Cells V) (xs : List Nat) (i : Nat) :
    ((frames c xs)[i]?).getD default =
      if i % 2 = 0 then c.pack (packetCell xs (i / 2)) else default := by
  by_cases h : i < 6 * xs.length
  · simp [frames, h]
  · have outside : ¬ i / 2 / 3 < xs.length := by omega
    simp [frames, h, packetCell, outside, ← c.blank]

variable {A B : Type*} [Code A Nat] [Code B Nat]

private theorem input_read (c : Cells V) (x : A) (i : Nat) :
    ((coding c A B).encode x).read i =
      if i < 26 then default
      else if (i - 26) % 2 = 0 then
        c.pack (packetCell (Code.encode (Value := Nat) x) ((i - 26) / 2))
      else default := by
  change ((((inputCode c A).encode x).zipIdx 0).foldr
    (fun (v, j) t => t.write j v) (⟨fun _ => default⟩ : Tape Nat V)).read i = _
  rw [zipRead _ 0 i (Nat.zero_le i), Nat.sub_zero]
  change ((List.replicate 26 default ++ frames c (Code.encode (Value := Nat) x))[i]?).getD
    default = _
  by_cases h : i < 26
  · rw [if_pos h, List.getElem?_append_left (by simpa only [List.length_replicate] using h)]
    simp only [List.getElem?_replicate, h, if_true, Option.getD_some]
  · rw [if_neg h, List.getElem?_append_right (by
      simpa only [List.length_replicate] using Nat.le_of_not_gt h)]
    rw [List.length_replicate]
    exact frames_read c _ _

/-- Prepare the natural-valued initial state expected by `compileNat_sound`. -/
theorem prepare (c : Cells V) (x : A) (maxTape : Nat)
    (fits : 3 + 3 * (Code.encode (Value := Nat) x).length ≤ maxTape) :
    ∃ initTape : Nat → Nat,
      (∀ i (hi : i < (Code.encode (Value := Nat) x).length),
        initTape (3 + 3 * i) = 1 ∧
        initTape (3 + 3 * i + 1) = (Code.encode (Value := Nat) x)[i] ∧
        initTape (3 + 3 * i + 2) = 0) ∧
      Represents c ⟨0, fun _ => 0, fun _ => 0, fun i => if i < maxTape then initTape i else 0⟩
        ((coding c A B).encode x) := by
  let xs := Code.encode (Value := Nat) x
  let initTape := fun i : Nat => if i < 3 then 0 else packetCell xs (i - 3)
  refine ⟨initTape, ?_, ?_⟩
  · intro i hi
    have h0 : ¬ 3 + 3 * i < 3 := by omega
    have h1 : ¬ 3 + 3 * i + 1 < 3 := by omega
    have h2 : ¬ 3 + 3 * i + 2 < 3 := by omega
    have hd0 : (3 + 3 * i - 3) / 3 = i := by omega
    have hd1 : (3 + 3 * i + 1 - 3) / 3 = i := by omega
    have hd2 : (3 + 3 * i + 2 - 3) / 3 = i := by omega
    have hm0 : (3 + 3 * i - 3) % 3 = 0 := by omega
    have hm1 : (3 + 3 * i + 1 - 3) % 3 = 1 := by omega
    have hm2 : (3 + 3 * i + 2 - 3) % 3 = 2 := by omega
    simp only [initTape, if_neg h0, if_neg h1, if_neg h2, packetCell,
      hd0, hd1, hd2, hm0, hm1, hm2, xs, dif_pos hi]
    simp
  · constructor
    · intro r
      have hr := r.isLt
      rw [input_read, if_pos (show regAddr r < 26 by unfold regAddr; omega)]
      exact c.blank
    · intro i
      rw [input_read]
      by_cases h : memAddr i < 26
      · rw [if_pos h]; exact c.blank
      · rw [if_neg h, if_neg (show (memAddr i - 26) % 2 ≠ 0 by unfold memAddr at *; omega)]
        exact c.blank
    · intro i
      rw [input_read]
      have ht : tapeAddr i < 26 ↔ i < 3 := by unfold tapeAddr; omega
      by_cases h : i < 3
      · rw [if_pos (ht.mpr h)]
        simp [initTape, h, c.blank]
      · rw [if_neg (mt ht.mp h), if_pos (show (tapeAddr i - 26) % 2 = 0 by
          unfold tapeAddr; omega)]
        rw [show (tapeAddr i - 26) / 2 = i - 3 by unfold tapeAddr; omega]
        by_cases hmax : i < maxTape
        · simp [initTape, h, hmax, xs]
        · have outside : ¬ (i - 3) / 3 < xs.length := by dsimp only [xs]; omega
          change c.pack (packetCell xs (i - 3)) = c.pack (if i < maxTape then initTape i else 0)
          simp [hmax, packetCell, outside]

variable [Decodes A] [Decodes B]

/-- Read the returned value with standard coding once the input payload is
preserved and the output packets have been written immediately after it. -/
theorem finish (c : Cells V) (x : A) (y : B) {st : NatState} {t : Tape Nat V}
    {initTape : Nat → Nat} (rep : Represents c st t)
    (packets : ∀ i (hi : i < (Code.encode (Value := Nat) x).length),
      initTape (3 + 3 * i) = 1 ∧
      initTape (3 + 3 * i + 1) = (Code.encode (Value := Nat) x)[i] ∧
      initTape (3 + 3 * i + 2) = 0)
    (preserved : ∀ i < 3 + 3 * (Code.encode (Value := Nat) x).length,
      st.tape i = initTape i)
    (out : ∀ j (hj : j < (Code.encode (Value := Nat) y).length),
      st.tape (3 + 3 * (Code.encode (Value := Nat) x).length + 3 * j + 1) =
        (Code.encode (Value := Nat) y)[j]) :
    (coding c A B).decode t = y := by
  have readNat (i : Nat) : c.unpack (t.read (tapeAddr i)) = st.tape i := by
    rw [rep.tape, c.unpack_pack]
  have input : (Code.decode (α := A) (sampled c 26 t.read)).1 = x := by
    apply Decodes.decode_prefix
    intro i hi
    change c.unpack (t.read (26 + 6 * i + 2)) = _
    rw [show 26 + 6 * i + 2 = tapeAddr (3 + 3 * i + 1) by unfold tapeAddr; omega,
      readNat, preserved _ (by omega)]
    exact (packets i hi).2.1
  change (Code.decode (α := B)
    (sampled c 0 (fun i => t.read (26 + 6 * (Code.encode (Value := Nat)
      ((Code.decode (α := A) (sampled c 26 t.read)).1)).length + i)))).1 = y
  rw [input]
  apply Decodes.decode_prefix
  intro j hj
  change c.unpack (t.read (26 + 6 * (Code.encode (Value := Nat) x).length + (0 + 6 * j + 2))) = _
  rw [show 26 + 6 * (Code.encode (Value := Nat) x).length + (0 + 6 * j + 2) =
    tapeAddr (3 + 3 * (Code.encode (Value := Nat) x).length + 3 * j + 1) by
      unfold tapeAddr; omega, readNat, out j hj]

end MachineKit.Framed
