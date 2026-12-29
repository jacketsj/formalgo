import Engine.NativeRealTriple

/-! # Write a fixed list of startup register values to native output

The standard real-list output begins with its length. The writer
starts at the preserved input length, writes the output length,
then advances one cell for each supplied register. Every store and
pointer increment is explicitly charged.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Startup.PacketList

open Engine NativeReal Formalgo

noncomputable def coding : TapeCoding (List ℝ) (List ℝ) ℕ ℝ := .standard

noncomputable def algorithm (f : Code) :
    @Algorithm (Option f.PC) Instruction Bool ℕ ℝ (List ℝ) (List ℝ)
      (letI := f.finite; inferInstance) _ := by
  letI := f.finite
  exact ⟨f.program .halt,coding⟩

theorem run {f : Code} {xs : List ℝ} {t : Memory} {k n : ℕ}
    (h : f.Runs sem (coding.encode xs) t k) (hn : k+1 ≤ n) :
    Outputs (algorithm f) sem xs (coding.decode t) ∧ HaltsWithin (algorithm f) sem xs n := by
  letI := f.finite
  have hh := CodeFragment.Trace.halts h .halt (fun _ => rfl)
  exact ⟨⟨k+1,⟨none,t⟩,hh,rfl⟩,⟨⟨none,t⟩,Program.halted_mono _ _ hh hn⟩⟩

def stores (ptr one : ℕ) : List ℕ → Code
  | [] => CodeFragment.skip _
  | s::ss => (Packet.put ptr one s).thenDo (stores ptr one ss)

-- Sketch: Each store advances the pointer one natural address.
-- The sources lie before the output range and outside the pointer,
-- so every later store uses the original source value. The tail
-- preserves the first emitted cell.
theorem stores_runs (ptr one i : ℕ) (ss : List ℕ) (t : Memory)
    (hp : t.read ptr = i) (ho : t.read one = 1) (hpo : ptr ≠ one)
    (hptr : ptr ≤ i) (hone : one ≤ i)
    (hs : ∀ s ∈ ss, s ≤ i ∧ s ≠ ptr) :
    ∃ u, (stores ptr one ss).Runs sem t u (2*ss.length) ∧
      u.read ptr = ((i+ss.length:ℕ):ℝ) ∧
      (∀ k (hk : k < ss.length), u.read (i+1+k) = t.read ss[k]) ∧
      PreservesOutside t u (fun j => j=ptr ∨ (i < j ∧ j ≤ i+ss.length)) := by
  induction ss generalizing t i with
  | nil => exact ⟨t,CodeFragment.runs_skip _ _,by simpa using hp,by simp,fun _ _ => rfl⟩
  | cons s ss ih =>
    have hb := hs s List.mem_cons_self
    obtain ⟨v,hv,hval,hnext,hf⟩ := Packet.put_runs ptr one s i t hp ho hb.2
    have hone' : v.read one = 1 :=
      (hf _ (by rintro (h|h) <;> omega)).trans ho
    obtain ⟨u,hu,hptr',hout,hkeep⟩ := ih (i+1) v (hnext (by omega)) hone'
      (by omega) (by omega) (fun j hj => (hs j (List.mem_cons_of_mem _ hj)).imp_left (fun hj => by omega))
    refine ⟨u,?_,?_,?_,?_⟩
    · rw [List.length_cons,show 2*(ss.length+1) = 2+2*ss.length by omega]
      exact hv.thenDo hu
    · rw [List.length_cons,show i+(ss.length+1)=i+1+ss.length by omega]
      exact hptr'
    · intro k hk
      cases k with
      | zero => exact (hkeep _ (by rintro (h|h) <;> omega)).trans hval
      | succ k =>
        have hk' : k < ss.length := by simpa using hk
        rw [List.getElem_cons_succ,show i+1+(k+1)=i+1+1+k by omega,hout k hk']
        have hsj := hs ss[k] (List.mem_cons_of_mem _ (List.getElem_mem hk'))
        exact hf _ (by rintro (h|h) <;> omega)
    · refine (hf.trans hkeep).mono ?_
      intro j hj
      simp only [List.length_cons]
      rcases hj with (h|h)|(h|h)
      · exact Or.inl h
      · exact Or.inr ⟨by omega,by omega⟩
      · exact Or.inl h
      · exact Or.inr ⟨by omega,by omega⟩

def writeList (ptr one len : ℕ) (ss : List ℕ) : Code :=
  (((copy ptr 0).thenDo (constant one 1)).thenDo (constant len (ss.length:ℝ))).thenDo
    (stores ptr one (len::ss))

private theorem decodeMany_values (s : ℕ → ℝ) (n : ℕ) :
    (Formalgo.Code.decodeMany (α := ℝ) n s).1 = List.ofFn (fun i : Fin n => s i.val) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ]
    change s 0::(Formalgo.Code.decodeMany (α := ℝ) n (fun i => s (i+1))).1 = _
    rw [ih]
    rfl

private theorem decode_result (t : Memory) (n : ℕ) (xs : List ℝ) (h0 : t.read 0 = n)
    (hl : t.read (n+1) = xs.length)
    (hv : ∀ k (hk : k < xs.length), t.read (n+2+k) = xs[k]) : coding.decode t = xs := by
  let stream := (Formalgo.Code.decodeMany (α := ℝ) ⌊t.read 0⌋₊ (fun i => t.read (i+1))).2
  change (Formalgo.Code.decodeMany (α := ℝ) ⌊stream 0⌋₊ (fun j => stream (j+1))).1 = xs
  have hs : stream = fun j => t.read (n+1+j) := by
    funext j
    simp only [stream,h0,Nat.floor_natCast,Packet.tail]
    congr 1; omega
  rw [hs]
  change (Formalgo.Code.decodeMany (α := ℝ) ⌊t.read (n+1)⌋₊ (fun j => t.read (n+1+(j+1)))).1 = xs
  rw [hl,Nat.floor_natCast,decodeMany_values]
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    simp only [List.getElem_ofFn]
    rw [show n+1+(k+1)=n+2+k by omega]
    exact hv k hk'

/-- Return the selected source register values as an ordinary real
list following the encoded input. -/
theorem writeList_runs (ptr one len n : ℕ) (ss : List ℕ) (t : Memory)
    (h0 : t.read 0 = n) (hp : 0 < ptr ∧ ptr ≤ n) (ho : 0 < one ∧ one ≤ n)
    (hl : 0 < len ∧ len ≤ n) (hpo : ptr ≠ one) (hpl : ptr ≠ len) (hol : one ≠ len)
    (hs : ∀ s ∈ ss, s ≤ n ∧ s ≠ ptr ∧ s ≠ one ∧ s ≠ len) :
    ∃ u, (writeList ptr one len ss).Runs sem t u (2*ss.length+5) ∧
      coding.decode u = ss.map t.read := by
  let t₁ := t.write ptr (t.read 0)
  let t₂ := t₁.write one 1
  let t₃ := t₂.write len (ss.length:ℝ)
  have hp' : t₃.read ptr = n := by simp [t₃,t₂,t₁,Tape.write,hpl,hpo,h0]
  have ho' : t₃.read one = 1 := by simp [t₃,t₂,Tape.write,hol]
  obtain ⟨u,hu,_,hout,hkeep⟩ := stores_runs ptr one n (len::ss) t₃ hp' ho' hpo hp.2 ho.2
    (fun s h => by
      rcases List.mem_cons.mp h with rfl|h
      · exact ⟨hl.2,hpl.symm⟩
      · exact ⟨(hs s h).1,(hs s h).2.1⟩)
  refine ⟨u,?_,?_⟩
  · rw [show 2*ss.length+5 = 3+2*(len::ss).length by simp; omega]
    exact (((copy_runs t ptr 0).thenDo (constant_runs t₁ one 1)).thenDo
      (constant_runs t₂ len (ss.length:ℝ))).thenDo hu
  · apply decode_result u n (ss.map t.read)
    · rw [hkeep _ (by rintro (h|h) <;> omega)]
      simp [t₃,t₂,t₁,Tape.write,h0,show 0 ≠ len by omega,show 0 ≠ one by omega,show 0 ≠ ptr by omega]
    · have hlen := hout 0 (by simp)
      simpa [t₃,Tape.write] using hlen
    · intro k hk
      have hk' : k < ss.length := by simpa using hk
      rw [List.getElem_map]
      have hval := hout (k+1) (by simpa using hk')
      rw [List.getElem_cons_succ,show n+1+(k+1)=n+2+k by omega] at hval
      obtain ⟨_,hptr,hon,hlen⟩ := hs ss[k] (List.getElem_mem hk')
      simpa [t₃,t₂,t₁,Tape.write,hptr,hon,hlen] using hval

end BlockFlow.Ipm.Nonlinear.Native.Startup.PacketList
