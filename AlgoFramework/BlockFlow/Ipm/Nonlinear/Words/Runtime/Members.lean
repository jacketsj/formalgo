import BlockFlow.Ipm.Nonlinear.Words.Runtime.Setup
import BlockFlow.Ipm.Nonlinear.Words.Runtime.SparseSums

/-! # Gather a selected block's member words and rate bases
Each compact member contains its global primal coordinate, local
response slot and static nonnegative offset. The existing sparse
coefficient and block-leaf reductions read only the member list. -/
namespace BlockFlow.Ipm.Nonlinear.Words.Runtime.Members
open Engine Engine.FixedGrid Engine.FixedGrid.Storage Engine.FixedGrid.Price
open BlockFlow.Rbcd SaddleSystem BlockFlow.Ipm.Nonlinear.Cap.Stored
open BlockFlow.Ipm.Driver BlockFlow.Impl.Finite Finset

abbrev Member := Nat × Nat × Parts

def writes (answer : List Parts) (ms : List Member) : List Update.Entry :=
  ms.map fun u => (u.1,Storage.read answer u.2.1)

def current (z : Mutable) (u : Member) : Parts :=
  Storage.read z.1.1 u.1

def nextWord (answer : List Parts) (u : Member) : Parts :=
  Storage.read answer u.2.1

def base (n : ℕ) (get : Member → Parts) (ms : List Member) : ℕ :=
  BlockMass.mass (n,ms.map fun u => (get u,u.2.2))

def norm (n : ℕ) (get : Member → Parts) (ms : List Member) : ℕ :=
  PatchBatch.coefficient n (ms.map get)

noncomputable def table (S : SaddleSystem) (n : ℕ)
    (i : Fin S.q) (slot : Fin S.N → ℕ) : List Member :=
  (Setup.members S i).map fun c => (c.val,slot c,Setup.offset S n c)

def updated (S : SaddleSystem) (i : Fin S.q) (slot : Fin S.N → ℕ)
    (z : Mutable) (answer : List Parts) (c : Fin S.N) : Parts :=
  if S.blk c=i then Storage.read answer (slot c) else (readState S z).1 c

theorem member_nodup (S : SaddleSystem) (i : Fin S.q) : (Setup.members S i).Nodup :=
  Setup.members_nodup S i

theorem member_mem (S : SaddleSystem) (i : Fin S.q) (c : Fin S.N) :
    c∈Setup.members S i ↔ S.blk c=i :=
  Setup.mem_members S i c

theorem updated_on {S : SaddleSystem} (i : Fin S.q) (slot : Fin S.N → ℕ)
    (z : Mutable) (answer : List Parts) (c : Fin S.N) (hc : S.blk c=i) :
    updated S i slot z answer c=Storage.read answer (slot c) := by
  simp [updated,hc]

theorem updated_off {S : SaddleSystem} (i : Fin S.q) (slot : Fin S.N → ℕ)
    (z : Mutable) (answer : List Parts) (c : Fin S.N) (hc : S.blk c≠i) :
    updated S i slot z answer c=(readState S z).1 c := by
  simp [updated,hc]

-- Sketch: the emitted writes are the original member list with
-- its corresponding local response word. The member enumeration
-- contains every coordinate of the selected block.
theorem writes_match (S : SaddleSystem) (n : ℕ) (i : Fin S.q)
    (slot : Fin S.N → ℕ) (z : Mutable) (answer : List Parts) :
    let us := writes answer (table S n i slot)
    let w := updated S i slot z answer
    (∀ u∈us,∀ c : Fin S.N,u.1=c.val → u.2=w c) ∧
    (∀ c : Fin S.N,S.blk c=i → c.val∈us.map Prod.fst) := by
  intro us w
  have h : us=(Setup.members S i).map fun c => (c.val,Storage.read answer (slot c)) := by
    simp [us,writes,table,List.map_map,Function.comp_def]
  constructor
  · intro u hu c hk
    rw [h] at hu
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hu
    have he : d=c := Fin.ext hk
    subst d
    exact (updated_on i slot z answer c ((member_mem S i c).mp hd)).symm
  · intro c hc
    rw [h,List.map_map]
    exact List.mem_map.mpr ⟨c,(member_mem S i c).mpr hc,rfl⟩

-- Sketch: truncating the absolute offset decodes to the absolute
-- value of the original signed truncation, which is precisely the
-- rounded sampler system's constant primal offset.
theorem offset_grid (S : SaddleSystem) {n : ℕ} (hn : 0<n) (c : Fin S.N) :
    value n (Setup.offset S n c)=(SamplingMagnitudes.ofGrid S n hn).system.F 0 c := by
  change value n (truncateReal n |S.F 0 c|)=|value n (truncateReal n (S.F 0 c))|
  rw [truncateReal_abs]
  simp [truncateReal,abs_nonneg,value,raw]

-- Sketch: the actual member traversal reads each old primal record
-- once. The existing coefficient and block-mass lemmas interpret
-- the two integer reductions at that represented state.
theorem current_of {S : SaddleSystem} {D K : ℕ} {t : Trial S D K} {n : ℕ}
    (hn : 0<n) (q : Precision t) (offset : Fin S.N → Parts)
    (hoff : ∀ c, value n (offset c)=q.mag.system.F 0 c) (i : Fin S.q)
    (slot : Fin S.N → ℕ) (z : Mutable) :
    let ms := (Setup.members S i).map fun c => (c.val,slot c,offset c)
    (norm n (current z) ms:ℝ)/(n:ℝ)=q.mag.system.bCoef (observe S n z).1 i ∧
    (base n (current z) ms:ℝ)/(n:ℝ)^2=200*(q.mag.system.bCoef (observe S n z).1 i+
      ∑ c with S.blk c=i, |q.mag.system.F 0 c|) := by
  intro ms
  constructor
  · unfold norm ms
    rw [List.map_map]
    exact PatchBatch.coefficient_value (S:=q.mag.system) (i:=i) hn (Setup.members S i)
      (member_nodup S i) (member_mem S i) (readState S z).1
  · unfold base ms
    rw [List.map_map]
    exact BlockMass.block_value (S:=q.mag.system) n hn i (Setup.members S i)
      (member_nodup S i) (member_mem S i) (readState S z).1 offset
      (observe S n z).1 (fun _ _=>rfl) (fun c _=>hoff c)

theorem next_of {S : SaddleSystem} {D K : ℕ} {t : Trial S D K} {n : ℕ}
    (hn : 0<n) (q : Precision t) (offset : Fin S.N → Parts)
    (hoff : ∀ c, value n (offset c)=q.mag.system.F 0 c) (i : Fin S.q)
    (slot : Fin S.N → ℕ) (z : Mutable) (answer : List Parts) :
    let ms := (Setup.members S i).map fun c => (c.val,slot c,offset c)
    let w := fun c=>value n (updated S i slot z answer c)
    (norm n (nextWord answer) ms:ℝ)/(n:ℝ)=q.mag.system.bCoef w i ∧
    (base n (nextWord answer) ms:ℝ)/(n:ℝ)^2=200*(q.mag.system.bCoef w i+
      ∑ c with S.blk c=i, |q.mag.system.F 0 c|) := by
  intro ms w
  have hword (c : Fin S.N) (hc : c∈Setup.members S i) :
      nextWord answer (c.val,slot c,offset c)=updated S i slot z answer c :=
    (updated_on i slot z answer c ((member_mem S i c).mp hc)).symm
  have hnmap : ms.map (nextWord answer)=(Setup.members S i).map (updated S i slot z answer) := by
    unfold ms
    rw [List.map_map]
    exact List.map_congr_left hword
  have hbmap : ms.map (fun u=> (nextWord answer u,u.2.2))=
      (Setup.members S i).map (fun c=>(updated S i slot z answer c,offset c)) := by
    unfold ms
    rw [List.map_map]
    exact List.map_congr_left (fun c hc=>Prod.ext (hword c hc) rfl)
  constructor
  · unfold norm
    rw [hnmap]
    exact PatchBatch.coefficient_value (S:=q.mag.system) (i:=i) hn (Setup.members S i)
      (member_nodup S i) (member_mem S i) (updated S i slot z answer)
  · unfold base
    rw [hbmap]
    exact BlockMass.block_value (S:=q.mag.system) n hn i (Setup.members S i)
      (member_nodup S i) (member_mem S i) (updated S i slot z answer) offset
      w (fun _ _=>rfl) (fun c _=>hoff c)

theorem current_grid {S : SaddleSystem} {D K : ℕ} (t : Trial S D K) {n : ℕ}
    (hs : 2^t.sampleBits≤n) (i : Fin S.q)
    (slot : Fin S.N → ℕ) (z : Mutable) :
    let q := t.grid n hs
    let ms := table S n i slot
    (norm n (current z) ms:ℝ)/(n:ℝ)=q.mag.system.bCoef (observe S n z).1 i ∧
    (base n (current z) ms:ℝ)/(n:ℝ)^2=200*(q.mag.system.bCoef (observe S n z).1 i+
      ∑ c with S.blk c=i, |q.mag.system.F 0 c|) :=
  current_of (Nat.one_le_two_pow.trans hs) (t.grid n hs) (Setup.offset S n)
    (offset_grid S (Nat.one_le_two_pow.trans hs)) i slot z

-- Sketch: on every selected member, the finite target reads exactly
-- the answer slot used by the two integer reductions. Other primal
-- coordinates are irrelevant to these selected-block sums.
theorem next_grid {S : SaddleSystem} {D K : ℕ} (t : Trial S D K) {n : ℕ}
    (hs : 2^t.sampleBits≤n) (i : Fin S.q)
    (slot : Fin S.N → ℕ) (z : Mutable) (answer : List Parts) :
    let q := t.grid n hs
    let ms := table S n i slot
    let w := fun c=>value n (updated S i slot z answer c)
    (norm n (nextWord answer) ms:ℝ)/(n:ℝ)=q.mag.system.bCoef w i ∧
    (base n (nextWord answer) ms:ℝ)/(n:ℝ)^2=200*(q.mag.system.bCoef w i+
      ∑ c with S.blk c=i, |q.mag.system.F 0 c|) :=
  next_of (Nat.one_le_two_pow.trans hs) (t.grid n hs) (Setup.offset S n)
    (offset_grid S (Nat.one_le_two_pow.trans hs)) i slot z answer

end BlockFlow.Ipm.Nonlinear.Words.Runtime.Members
