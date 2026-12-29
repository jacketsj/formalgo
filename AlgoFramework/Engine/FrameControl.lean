import Engine.Collect

/-! Product lifting of allocation and scoped-array kernels. Pair rearrangement
is ordinary abstract work, bounded by the cost of the allocation itself. -/
namespace Engine.Kernel

variable {A B : Type}

/-- Allocate rows on the first component while retaining the other. -/
theorem first_allocateRows (O : Type) [Inhabited O] (len : A → Nat) (C : Type) :
    Expansion ((allocateRows O len).first C)
      ((allocateRows O (fun x : A × C => len x.1)).map
        (fun y => ((y.1.1, y.2), y.1.2))) 2 where
  run := by
    rintro x y k ⟨⟨hs, hk⟩, hc⟩
    refine ⟨k + 1, ⟨(x, List.replicate (len x.1) default), k, 1, ⟨rfl, hk⟩,
      ⟨Prod.ext hs hc, rfl⟩, rfl⟩, by omega⟩

/-- Allocate rows on the second component while retaining the other. -/
theorem second_allocateRows (O : Type) [Inhabited O] (len : A → Nat) (C : Type) :
    Expansion ((allocateRows O len).second C)
      ((allocateRows O (fun x : C × A => len x.2)).map
        (fun y => (y.1.1, y.1.2, y.2))) 2 where
  run := by
    rintro x y k ⟨⟨hs, hk⟩, hc⟩
    refine ⟨k + 1, ⟨(x, List.replicate (len x.2) default), k, 1, ⟨rfl, hk⟩,
      ⟨Prod.ext hc hs, rfl⟩, rfl⟩, by omega⟩

/-- The untouched component is carried inside the array scope. Two regrouping
operations place the temporary array next to the body input and output. -/
theorem first_localArray (len init : A → Nat) (body : Kernel (A × List Nat) (B × List Nat))
    (C : Type) :
    Expansion ((localArray len init body).first C)
      (localArray (fun x : A × C => len x.1) (fun x => init x.1)
        (((body.first C).prepare (fun x => ((x.1.1, x.2), x.1.2))).map
          (fun y => ((y.1.1, y.2), y.1.2)))) 3 where
  run := by
    rintro x y k ⟨⟨ys, j, hb, rfl⟩, hc⟩
    refine ⟨len x.1 + 1 + ((1 + j) + 1), ⟨ys, (1 + j) + 1, ?_, rfl⟩, by omega⟩
    exact ⟨((y.1, ys), x.2), 1 + j, 1,
      ⟨((x.1, List.replicate (len x.1) (init x.1)), x.2), 1, j,
        ⟨rfl, rfl⟩, ⟨hb, rfl⟩, rfl⟩,
      ⟨Prod.ext (Prod.ext rfl hc) rfl, rfl⟩, rfl⟩

/-- Symmetric scope transport on the second component. -/
theorem second_localArray (len init : A → Nat) (body : Kernel (A × List Nat) (B × List Nat))
    (C : Type) :
    Expansion ((localArray len init body).second C)
      (localArray (fun x : C × A => len x.2) (fun x => init x.2)
        (((body.second C).prepare (fun x => (x.1.1, (x.1.2, x.2)))).map
          (fun y => ((y.1, y.2.1), y.2.2)))) 3 where
  run := by
    rintro x y k ⟨⟨ys, j, hb, rfl⟩, hc⟩
    refine ⟨len x.2 + 1 + ((1 + j) + 1), ⟨ys, (1 + j) + 1, ?_, rfl⟩, by omega⟩
    exact ⟨(x.1, (y.2, ys)), 1 + j, 1,
      ⟨(x.1, (x.2, List.replicate (len x.2) (init x.2))), 1, j,
        ⟨rfl, rfl⟩, ⟨hb, rfl⟩, rfl⟩,
      ⟨Prod.ext (Prod.ext hc rfl) rfl, rfl⟩, rfl⟩

end Engine.Kernel
