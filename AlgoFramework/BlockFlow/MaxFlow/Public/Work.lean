import BlockFlow.MaxFlow.Public.Pipeline

/-! # Total work including the ordinary input

Each phase has its own allowance. The physical bank occurs only
linearly in the decoder bill. The input tape length and graph
loader are paid in addition to the algorithm's own work.
-/
namespace BlockFlow.MaxFlow.Public
open Engine Engine.Wide Formalgo MachineKit.Control

theorem raw_length (P : Input) (xs : List (Fin 2)) :
    (words (raw P xs)).length = 3*P.m+5+xs.length := by
  change (Code.encode (Value := ℕ) (Check.graph P) ++
    ([(xs.map Fin.val).length] ++ (xs.map Fin.val).flatMap (fun e => [e]))).length = _
  have h := Pack.graph_length (Check.graph P)
  rw [Pack.count_graph] at h
  simp [h]
  omega

namespace Setup
variable (s : Setup) (P : Input)

def bill (F K d : ℕ) :=
  let L := s.L P
  let T := s.T P
  let m := P.m
  let measure := 2*m + 6*(Pack.labelBits P+1) + (s.R+s.r+s.D+s.j+31)
  let write := F*(L+1)^2*(T+m+T+1)
  let execute := T*(VM.fee K d L+2)+2
  let parse := 1+200*(L+1)*((16+T+T)*L+1)
  let cut := 9*(2*m+2)+18
  measure + (write + execute + parse + cut) + (3*m+5+T) + 1

-- Sketch: Use the measured fees at the actual intermediate
-- arguments. The layout equalities fix all array lengths.
theorem total_sized {F K d : ℕ}
    (hw : ∀ x, (Write.region s.p s.a).plan.cost x ≤
      F*(Write.L x+1)^2*(Write.T x+(Write.edges x).length+(Write.bits x).length+1))
    (hp : VM.Priced VM.binaryArithmetic K d)
    (xs : List (Fin 2)) (ht : xs.length ≤ s.T P)
    (hx : Size.SizedRun s.p P s.a (s.W P) (s.L P) (s.T P) xs) :
    total s.region.plan.cost (raw P xs) ≤ s.bill P F K d := by
  obtain ⟨ho,hb,hc⟩ := s.execute_sized P xs hp hx
  rw [total,charges,raw_length,bill]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Schedule.cost _ _ _ _ _ _) (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ hc)
      (Nat.add_le_add le_rfl ?_)) ?_)) (Nat.add_le_add le_rfl ht)) le_rfl
  · refine (hw (s.job P xs)).trans (Nat.mul_le_mul_left _ ?_)
    change s.T P + Pack.count (Check.graph P) + (xs.map Fin.val).length + 1 ≤ _
    rw [Pack.count_graph,List.length_map]
    omega
  · refine (Read.work_le _).trans (Nat.mul_le_mul_left _ ?_)
    change (s.bank P xs).length+1 ≤ _
    rw [hb]
  · rw [ho,Cut.work,(clip_shape P _ (s.shape P xs)).2.2]

-- Sketch: Specialize to the original exact tape length.
theorem total_bound (h : s.Ready) {F K d : ℕ}
    (hw : ∀ x, (Write.region s.p s.a).plan.cost x ≤
      F*(Write.L x+1)^2*(Write.T x+(Write.edges x).length+(Write.bits x).length+1))
    (hp : VM.Priced VM.binaryArithmetic K d)
    (xs : List (Fin 2)) (hx : xs.length = WordFlow.tapeLength P s.a) :
    total s.region.plan.cost (raw P xs) ≤ s.bill P F K d :=
  s.total_sized P hw hp xs (hx.le.trans (h P).2.2.1) ((h P).2.2.2 xs hx)

open Size in
theorem linear (F K d : ℕ) : Size.Linear (fun P => s.bill P F K d) := by
  have v := (PolynomialIn.identity Pack.labelBits).add (constant 1)
  have l : Small s.L := monomial_small s.D s.j
  have m : Linear (fun P : Input => P.m) := ⟨_,constant 1,fun _ => by simp⟩
  have t : Linear s.T := (m.add (fixed 1)).mul l
  have meas := ((m.scale 2).add ((ofSmall v).scale 6)).add (fixed (s.R+s.r+s.D+s.j+31))
  have write := Linear.left ((constant F).mul ((l.add (constant 1)).pow 2))
    (((t.add m).add t).add (fixed 1))
  have fee := (((constant 10).mul l).add (constant 27)).add
    ((constant K).mul ((l.add (constant 1)).pow d))
  have run := (t.mul (fee.add (constant 2))).add (fixed 2)
  have parse := (fixed 1).add (Linear.left ((constant 200).mul (l.add (constant 1)))
    (((((fixed 16).add t).add t).mul l).add (fixed 1)))
  have cut := (((m.scale 2).add (fixed 2)).scale 9).add (fixed 18)
  exact ((meas.add (((write.add run).add parse).add cut)).add
    (((m.scale 3).add (fixed 5)).add t)).add (fixed 1)

theorem bound (h : s.Ready) (H : ℕ) :
    ∃ C d : ℕ, ∀ G : Input,
      WordFlow.tapeLength G s.a ≤ (G.m+1)*(C*(Pack.labelBits G+1)^d) ∧
      ∀ xs : List (Fin 2), xs.length = WordFlow.tapeLength G s.a →
        H * total s.region.plan.cost (raw G xs) ≤ (G.m+1)*(C*(Pack.labelBits G+1)^d) := by
  obtain ⟨K,b,hp⟩ := VM.binaryArithmetic.priced
  obtain ⟨F,hF⟩ := Write.region_cost s.p s.a
  obtain ⟨C,d,hC⟩ := (((s.linear F K b).scale H).add
    (Size.liftLinear (WordFlow.tape_linear s.a))).bound
  refine ⟨C,d,fun G => ?_⟩
  have hg := hC G
  rw [Nat.mul_comm C,Nat.mul_assoc] at hg
  exact ⟨(Nat.le_add_left _ _).trans hg,fun xs hx =>
    (Nat.mul_le_mul_left H (s.total_bound G h hF hp xs hx)).trans
      ((Nat.le_add_right _ _).trans hg)⟩

end Setup
end BlockFlow.MaxFlow.Public
