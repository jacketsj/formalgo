import Engine.NaturalMassTreeUpdate

/-! The heap ancestry arithmetic is independent of numeric weights.
Left/right subtrees are disjoint, and the upward path to a root consists
of a child path followed by that root. -/

namespace Engine.NaturalMassTree

def Descendant (a b : Nat) : Prop := ∃ l : Nat, a*2^l ≤ b ∧ b < (a+1)*2^l

theorem desc_root (a : Nat) : Descendant a a := ⟨0,by simp,by simp⟩

theorem desc_ge {a b : Nat} (h : Descendant a b) : a≤b := by
  obtain ⟨l,hl,_⟩ := h
  exact (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos l)).trans hl

theorem desc_left {a b : Nat} (h : Descendant (2*a) b) : Descendant a b := by
  obtain ⟨l,hl,hr⟩ := h
  refine ⟨l+1,?_,?_⟩
  · rw [pow_succ,show a*(2^l*2)=2*a*2^l by ring]
    exact hl
  · rw [pow_succ,show (a+1)*(2^l*2)=(2*a+2)*2^l by ring]
    exact hr.trans_le (Nat.mul_le_mul_right _ (by omega))

theorem desc_right {a b : Nat} (h : Descendant (2*a+1) b) : Descendant a b := by
  obtain ⟨l,hl,hr⟩ := h
  refine ⟨l+1,?_,?_⟩
  · rw [pow_succ,show a*(2^l*2)=2*a*2^l by ring]
    exact (Nat.mul_le_mul_right _ (by omega)).trans hl
  · rw [pow_succ,show (a+1)*(2^l*2)=(2*a+1+1)*2^l by ring]
    exact hr

theorem desc_disjoint {a b : Nat} (ha : 0<a) (hl : Descendant (2*a) b)
    (hr : Descendant (2*a+1) b) : False := by
  obtain ⟨l,hl₁,hl₂⟩ := hl
  obtain ⟨r,hr₁,hr₂⟩ := hr
  by_cases h : l≤r
  · have hh := Nat.mul_le_mul_left (2*a+1) (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) h)
    exact (not_lt_of_ge (hh.trans hr₁)) hl₂
  · have hh : r+1≤l := by omega
    have hb : (2*a+1+1)*2^r ≤ (2*a)*2^l := calc
      _ ≤ (4*a)*2^r := Nat.mul_le_mul_right _ (by omega)
      _ = (2*a)*2^(r+1) := by rw [pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hh)
    exact (not_lt_of_ge (hb.trans hl₁)) hr₂

theorem ancestors_last (n a : Nat) : ancestors (n+1) a = ancestors n a ++ [a/2^n] := by
  induction n generalizing a with
  | zero => simp [ancestors]
  | succ n ih =>
    change a :: ancestors (n+1) (a/2) = (a :: ancestors n (a/2)) ++ [a/2^(n+1)]
    rw [ih,List.cons_append,Nat.div_div_eq_div_mul,pow_succ']

/-- Within a root's complete subtree, j is the leaf offset. -/
def path (a h j : Nat) : List Nat := ancestors (h+1) (a*2^h+j)

private theorem leaf_div {a h j : Nat} (hj : j<2^h) : (a*2^h+j)/2^h = a := by
  rw [Nat.add_comm,Nat.mul_comm a (2^h),Nat.add_mul_div_left _ _ (Nat.two_pow_pos h),Nat.div_eq_of_lt hj,zero_add]

theorem path_root {a h j : Nat} (hj : j<2^h) : a∈path a h j := by
  unfold path
  rw [ancestors_last,leaf_div hj,List.mem_append]
  exact Or.inr (by simp)

theorem path_left {a h j : Nat} (hj : j<2^h) :
    path a (h+1) j = path (2*a) h j ++ [a] := by
  unfold path
  rw [ancestors_last,leaf_div (by rw [pow_succ]; omega : j<2^(h+1))]
  rw [pow_succ,show a*(2^h*2)=2*a*2^h by ring]

theorem path_right {a h j : Nat} (hj : j<2^(h+1)) (hjr : 2^h≤j) :
    path a (h+1) j = path (2*a+1) h (j-2^h) ++ [a] := by
  unfold path
  rw [ancestors_last,leaf_div hj]
  have he : a*2^(h+1)+j=(2*a+1)*2^h+(j-2^h) := by
    rw [pow_succ,Nat.add_mul,show (2*a)*2^h=a*(2^h*2) by ring,one_mul]
    omega
  rw [he]

theorem path_desc {a h j b : Nat} (hj : j<2^h) (hb : b∈path a h j) : Descendant a b := by
  induction h generalizing a j with
  | zero =>
    have hj0 : j=0 := by simpa using hj
    have he : b=a := by simpa [path,ancestors,hj0] using hb
    rw [he]
    exact desc_root _
  | succ h ih =>
    by_cases hl : j<2^h
    · rw [path_left hl,List.mem_append] at hb
      rcases hb with hb | hb
      · exact desc_left (ih hl hb)
      · rw [List.mem_singleton.mp hb]
        exact desc_root _
    · rw [path_right hj (by omega),List.mem_append] at hb
      rcases hb with hb | hb
      · exact desc_right (ih (by rw [pow_succ] at hj; omega) hb)
      · rw [List.mem_singleton.mp hb]
        exact desc_root _

end Engine.NaturalMassTree
