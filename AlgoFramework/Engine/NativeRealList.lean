import Engine.NativeRealScalar
import Formalgo.Core.Code.Real
import MachineKit.WordOutputTime

/-! # Closing real RAM fragments on standard lists of real cells

The input starts with its length. A fragment may overwrite the
data but must preserve that length so the output can be read from
the next cells using the standard Formalgo convention. -/
namespace Engine.NativeReal

open Formalgo

namespace Packet

abbrev Triple := ℝ × ℝ × ℝ

noncomputable def coding : TapeCoding (List ℝ) Triple ℕ ℝ := .standard

theorem encode_list (xs : List ℝ) :
    (Formalgo.Code.encode xs : List ℝ) = (xs.length:ℝ) :: xs := by
  change [(xs.length:ℝ)] ++ xs.flatMap (fun x => [x]) = _
  simp

private theorem readEncoded (xs : List ℝ) (a i : Nat) (ha : a ≤ i) :
    ((xs.zipIdx a).foldr (fun (v, j) t => t.write j v)
      (⟨fun _ => 0⟩ : Memory)).read i = xs.getD (i - a) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.foldr_cons]
    by_cases h : i = a
    · subst i
      simp [Tape.write]
    · simp only [Tape.write, if_neg h, show i - a = i - (a + 1) + 1 by omega,
        List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
      simpa only [List.getD_eq_getElem?_getD, Tape.write] using ih (a + 1) (by omega)

theorem initial (xs : List ℝ) : coding.encode xs =
    ⟨fun i => ((xs.length:ℝ)::xs).getD i 0⟩ := by
  suffices ∀ i, (coding.encode xs).read i = ((xs.length:ℝ)::xs).getD i 0 by
    generalize coding.encode xs = t at *
    cases t
    exact congrArg Tape.mk (funext this)
  intro i
  change (((Formalgo.Code.encode xs : List ℝ).zipIdx).foldr (fun (v,j) t => t.write j v)
    (⟨fun _ => 0⟩ : Memory)).read i = _
  rw [encode_list]
  simpa using readEncoded ((xs.length:ℝ)::xs) 0 i (Nat.zero_le i)

theorem tail (s : ℕ → ℝ) (n i : ℕ) :
    (Formalgo.Code.decodeMany (α := ℝ) n s).2 i = s (n+i) := by
  induction n generalizing s with
  | zero => simp [Formalgo.Code.decodeMany]
  | succ n ih =>
    change (Formalgo.Code.decodeMany (α := ℝ) n (fun j => s (j+1))).2 i = _
    rw [ih,show n+i+1=n.succ+i by omega]

theorem result (t : Memory) (n : ℕ) (h : t.read 0 = n) :
    coding.decode t = (t.read (n+1), t.read (n+2), t.read (n+3)) := by
  let stream := (Formalgo.Code.decodeMany (α := ℝ) ⌊t.read 0⌋₊ (fun j => t.read (j+1))).2
  change (stream 0,stream 1,stream 2) = _
  simp only [stream,h,Nat.floor_natCast,tail]

noncomputable def algorithm (f : Code) :
    @Algorithm (Option f.PC) Instruction Bool ℕ ℝ (List ℝ) Triple
      (letI := f.finite; inferInstance) _ :=
  by
    letI := f.finite
    exact ⟨f.program .halt,coding⟩

theorem run {f : Code} {xs : List ℝ} {t : Memory} {k n : ℕ}
    (h : f.Runs sem (coding.encode xs) t k) (hn : k+1 ≤ n) :
    Outputs (algorithm f) sem xs (coding.decode t) ∧ HaltsWithin (algorithm f) sem xs n := by
  letI := f.finite
  have hh := CodeFragment.Trace.halts h .halt (fun _ => rfl)
  exact ⟨⟨k+1,⟨none,t⟩,hh,rfl⟩,⟨⟨none,t⟩, Program.halted_mono _ _ hh hn⟩⟩

end Packet
end Engine.NativeReal
