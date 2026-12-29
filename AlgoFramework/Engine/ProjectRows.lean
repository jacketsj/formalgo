import Engine.PlanAllocation
import Engine.Coordinates

/-! A retained source may expose a stored array to an ownership-taking
subroutine by an explicitly priced indexed copy. The copied values
contain only fields of the original array. -/

namespace Engine.Algorithm
variable {A B : Type} [Inhabited B]

def projectRows (get : A→List B) : Algorithm (fun x => (x,get x)) :=
  (fillRows (fun x => (get x).length) (fun x i => Coordinates.read (get x) i)).congr
    (fun x => by
      apply Prod.ext
      · rfl
      · apply List.ext_getElem
        · simp
        · intro i _ hi
          simp [Coordinates.read,hi])

theorem projectRows_cost (get : A→List B) (x : A) :
    (projectRows get).cost x=3*(get x).length+4 := by
  change (get x).length+1+(2*(get x).length+3)=_
  omega

end Engine.Algorithm
