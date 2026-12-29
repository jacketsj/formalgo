import Engine.ReserveTraversal
import Engine.IntervalReserve
import Engine.Range

namespace Engine.Kernel.Buffered

variable {A S T X : Type}

/-- A read-only indexed view implements a fold, spending reserve only on
the state updates and preserving the input representation. -/
theorem foldBy [Inhabited A] (v : Reserve (List A) X) (len : X → Nat) (read : X → Nat → A)
    (length : ∀ {n xs x}, v.fits n xs x → len x = xs.length)
    (get : ∀ {n xs x}, v.fits n xs x → ∀ i, i < xs.length → read x i = (xs[i]?).getD default)
    (u : Reserve S T) (f : S → A → S) (g : T → A → T) (rate : Nat)
    (step : ∀ n s x a, u.fits (rate + n) s x → u.fits n (f s a) (g x a)) :
    Buffered (v.prod u) (v.prod u) (Kernel.fold f)
      (Kernel.forRange (fun z => len z.1) (fun z i => (z.1, g z.2 (read z.1 i)))) rate 3 where
  run := by
    rintro ⟨xs, s⟩ b ⟨store, x⟩ k n hr ⟨hv, hx⟩
    obtain ⟨rfl, rfl⟩ := hr
    have hsize := length hv
    let I (i : Nat) (z : X × T) :=
      z.1 = store ∧ u.fits (rate * (xs.length - i) + n) ((xs.take i).foldl f s) z.2
    have initial : I 0 (store, x) := by
      refine ⟨rfl, ?_⟩
      have le : rate * xs.length + n ≤ rate * (xs.length + 1) + n := by
        rw [Nat.mul_succ]
        omega
      simpa using u.mono le hx
    have hrun := Kernel.meets_forRange (fun z : X × T => len z.1)
      (fun z i => (z.1, g z.2 (read z.1 i))) I initial (by
        intro i z hi _ hlt
        obtain ⟨hz, hs⟩ := hi
        have hlt' : i < xs.length := by simpa only [hsize] using hlt
        have hrem : xs.length - i = xs.length - (i + 1) + 1 := by omega
        have hpay : u.fits (rate + (rate * (xs.length - (i + 1)) + n))
            ((xs.take i).foldl f s) z.2 := by
          rw [hrem, Nat.mul_succ] at hs
          simpa only [Nat.add_assoc, Nat.add_left_comm] using hs
        refine ⟨congrArg len hz, hz, ?_⟩
        change u.fits (rate * (xs.length - (i + 1)) + n)
          ((xs.take (i + 1)).foldl f s) (g z.2 (read z.1 i))
        rw [List.take_succ_eq_append_getElem hlt', List.foldl_append, hz,
          get hv i hlt', List.getElem?_eq_getElem hlt']
        exact step _ _ _ _ hpay)
    obtain ⟨out, j, hq, ⟨hz, hs⟩, hj⟩ := hrun
    refine ⟨out, j, hq, ⟨?_, ?_⟩, ?_⟩
    · rw [hz]
      exact v.mono (Nat.le_add_left _ _) hv
    · simpa only [hsize, List.take_length, Nat.sub_self, Nat.mul_zero, Nat.zero_add] using hs
    · change j ≤ 3 * (xs.length + 1)
      simp only [hsize] at hj
      omega

/-- An interval buffer supplies the length and indexed reads required by
the generic buffered fold simulation. -/
theorem foldSlice [Inhabited A] (u : Reserve S T) (f : S → A → S) (g : T → A → T) (rate : Nat)
    (step : ∀ n s x a, u.fits (rate + n) s x → u.fits n (f s a) (g x a)) :
    Buffered ((IntervalBuffer.view A).prod u) ((IntervalBuffer.view A).prod u) (Kernel.fold f)
      (Kernel.forRange (fun z => IntervalBuffer.size z.1)
        (fun z i => (z.1, g z.2 (IntervalBuffer.read z.1 i default)))) rate 3 :=
  foldBy (IntervalBuffer.view A) IntervalBuffer.size (fun x i => IntervalBuffer.read x i default)
    (fun h => IntervalBuffer.Fits.length h)
    (fun h i _ => by
      simpa only [List.getD_eq_getElem?_getD] using IntervalBuffer.Fits.getD h i default)
    u f g rate step

end Engine.Kernel.Buffered
