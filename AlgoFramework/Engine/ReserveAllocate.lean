import Engine.ReserveMap
import Engine.Collect

/-! Fresh allocation preserves a representation's reserve. Ordinary length
and initial-value observations determine equal allocated storage on both
sides of a simulation. -/
namespace Engine.Kernel.Buffered

variable {A B X Y : Type} {u : Reserve A X} {v : Reserve B Y}
    {len init : A → Nat} {lenView initView : X → Nat}

/-- Append initialized word storage without consuming any existing reserve. -/
theorem allocate (length : Reserve.Maps u (Reserve.same Nat) len lenView 0)
    (initial : Reserve.Maps u (Reserve.same Nat) init initView 0) :
    Buffered u (u.prod (Reserve.same (List Nat))) (Kernel.allocate len init)
      (Kernel.allocate lenView initView) 0 1 where
  run := by
    intro a b x k n hp hx
    obtain ⟨rfl, rfl⟩ := hp
    have hfit : u.fits n a x := by simpa using hx
    have hl : lenView x = len a := length.run n a x (by simpa using hfit)
    have hi : initView x = init a := initial.run n a x (by simpa using hfit)
    refine ⟨(x, List.replicate (lenView x) (initView x)), lenView x + 1,
      ⟨rfl, rfl⟩, ⟨hfit, ?_⟩, ?_⟩
    · change List.replicate (lenView x) (initView x) = List.replicate (len a) (init a)
      rw [hl, hi]
    · simp [hl]

/-- Append default-initialized rows without consuming reserve. -/
theorem allocateRows (R : Type) [Inhabited R]
    (length : Reserve.Maps u (Reserve.same Nat) len lenView 0) :
    Buffered u (u.prod (Reserve.same (List R))) (Kernel.allocateRows R len)
      (Kernel.allocateRows R lenView) 0 1 where
  run := by
    intro a b x k n hp hx
    obtain ⟨rfl, rfl⟩ := hp
    have hfit : u.fits n a x := by simpa using hx
    have hl : lenView x = len a := length.run n a x (by simpa using hfit)
    refine ⟨(x, List.replicate (lenView x) default), lenView x + 1,
      ⟨rfl, rfl⟩, ⟨hfit, ?_⟩, ?_⟩
    · change List.replicate (lenView x) (default : R) = List.replicate (len a) default
      rw [hl]
    · simp [hl]

/-- A temporary word array can be simulated with exactly the body's reserve
rate. Initialization has equal cost on both sides. -/
theorem localArray (length : Reserve.Maps u (Reserve.same Nat) len lenView 0)
    (initial : Reserve.Maps u (Reserve.same Nat) init initView 0)
    {p : Kernel (A × List Nat) (B × List Nat)} {q : Kernel (X × List Nat) (Y × List Nat)}
    {rate factor : Nat}
    (body : Buffered (u.prod (Reserve.same (List Nat))) (v.prod (Reserve.same (List Nat)))
      p q rate factor) :
    Buffered u v (Kernel.localArray len init p) (Kernel.localArray lenView initView q)
      rate (max 1 factor) where
  run := by
    intro a b x k n hp hx
    obtain ⟨ys, i, hp, rfl⟩ := hp
    have hfit : u.fits (rate * i + n) a x :=
      u.mono (by rw [Nat.mul_add]; omega) hx
    have hl : lenView x = len a := length.run (rate * i + n) a x (by simpa using hfit)
    have hi : initView x = init a := initial.run (rate * i + n) a x (by simpa using hfit)
    have hf : (u.prod (Reserve.same (List Nat))).fits (rate * i + n)
        (a, List.replicate (len a) (init a)) (x, List.replicate (lenView x) (initView x)) :=
      ⟨hfit, by change List.replicate (lenView x) (initView x) = List.replicate (len a) (init a)
                rw [hl, hi]⟩
    obtain ⟨⟨y, zs⟩, j, hq, hy, hj⟩ := body.run hp hf
    refine ⟨y, lenView x + 1 + j, ⟨zs, j, hq, rfl⟩, hy.1, ?_⟩
    rw [hl, Nat.mul_add]
    exact Nat.add_le_add
      (by simpa only [Nat.one_mul] using
        Nat.mul_le_mul_right (len a + 1) (Nat.le_max_left 1 factor))
      (Nat.le_trans hj (Nat.mul_le_mul_right i (Nat.le_max_right 1 factor)))

end Engine.Kernel.Buffered
