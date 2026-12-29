import Engine.AccessModel
import Engine.AccessCompiler

namespace Applications.Fifo
open Engine.Access

def slots (n : ℕ) := n - 1 - 1

def bump (n j : ℕ) := advance n j % slots n

def address (n j : ℕ) := advance n (advance n j)

def impl : Request := fun n i x => do
  if 2 < n then
    let h ← read 0
    let t ← read 1
    if i = 0 then
      if h = t then
        return 0
      else
        let y ← read (address n h)
        write 0 (bump n h)
        return y
    else
      if bump n t = h then
        return 0
      else
        write (address n t) x
        write 1 (bump n t)
        return 0
  else
    return 0

def start (_ : ℕ) : List ℕ := []

def step : Method (List ℕ) := fun n i x s =>
  if i = 0 then (s.headD 0, s.tail)
  else if s.length < slots n - 1 then (0, s ++ [x])
  else (0, s)

def atCell (a : Array ℕ) (i : ℕ) := a[i]?.getD 0

def put (a : Array ℕ) (i x : ℕ) := a.setIfInBounds i x

def pos (n h k : ℕ) := (h + k) % slots n

def rep (n : ℕ) (a : Array ℕ) (s : List ℕ) : Prop :=
  a.size = n ∧
  if 2 < n then
    let h := atCell a 0
    h < slots n ∧ s.length < slots n ∧
    atCell a 1 = pos n h s.length ∧
    ∀ k, k < s.length → s[k]? = some (atCell a (2 + pos n h k))
  else s = []

private theorem putSize (a : Array ℕ) (i x : ℕ) :
    (put a i x).size = a.size := by simp [put, Array.setIfInBounds]; split <;> simp

private theorem putSame (a : Array ℕ) (i x : ℕ) (hi : i < a.size) :
    atCell (put a i x) i = x := by
  simp [put, atCell, Array.setIfInBounds, hi]

private theorem putOther (a : Array ℕ) (i j x : ℕ) (hne : j ≠ i) :
    atCell (put a i x) j = atCell a j := by
  by_cases hi : i < a.size <;> simp [put, atCell, Array.setIfInBounds, hi, Ne.symm hne]

private theorem posLt {n h k : ℕ} (hn : 2 < n) : pos n h k < slots n :=
  Nat.mod_lt _ (by unfold slots; omega)

private theorem addressEq {n j : ℕ} (hj : j < slots n) :
    address n j = 2 + j := by
  unfold slots at hj
  simp [address, advance, show j < n by omega, show j + 1 < n by omega]
  omega

private theorem posZero {n h : ℕ} (hh : h < slots n) : pos n h 0 = h := by
  simp [pos, Nat.mod_eq_of_lt hh]

private theorem posBump {n h k : ℕ} (hh : h < slots n) :
    pos n (bump n h) k = pos n h (k+1) := by
  have hn : h < n := by unfold slots at hh; omega
  simp only [bump, advance, if_pos hn, pos]
  rw [Nat.mod_add_mod]
  congr 1
  omega

private theorem bumpPos {n h k : ℕ} (hn : 2 < n) :
    bump n (pos n h k) = pos n h (k+1) := by
  have hb : pos n h k < n := by have := posLt (h := h) (k := k) hn; unfold slots at this; omega
  simp only [bump, advance, if_pos hb]
  unfold pos
  rw [Nat.mod_add_mod]
  congr 1

private theorem residue {a d : ℕ} (ha : a < d + d) :
    a % d = if a < d then a else a-d := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem posInject {n h j k : ℕ} (hh : h < slots n)
    (hj : j < slots n) (hk : k < slots n) (he : pos n h j = pos n h k) : j = k := by
  unfold pos at he
  rw [residue (by omega), residue (by omega)] at he
  split at he <;> split at he <;> omega

private theorem fullPos {n h k : ℕ} (hh : h < slots n) (hk : k < slots n) :
    pos n h (k+1) = h ↔ k = slots n - 1 := by
  unfold pos
  rw [residue (by omega)]
  split <;> omega

private theorem initial (n : ℕ) : rep n (Array.replicate n 0) (start n) := by
  by_cases hn : 2 < n
  · have hc : 0 < slots n := by unfold slots; omega
    simp [rep, hn, start, atCell, pos, hc, Array.getElem?_replicate,
      show 0 < n by omega, show 1 < n by omega]
  · simp [rep, hn, start]

private theorem runBind {α β : Type} (f : Txn α) (g : α → Txn β) (a : Array ℕ) :
    (f >>= g).run a = (g (f.run a).1).run (f.run a).2 := rfl

private theorem runPure {α : Type} (x : α) (a : Array ℕ) :
    (pure x : Txn α).run a = (x, a) := rfl

private theorem runRead (i : ℕ) (a : Array ℕ) :
    (Engine.Access.read i).run a = (atCell a i, a) := rfl

private theorem runWrite (i x : ℕ) (a : Array ℕ) :
    (write i x).run a = ((), put a i x) := rfl

private theorem localStep (n i x : ℕ) (a : Array ℕ) (s : List ℕ) :
    rep n a s →
    ((impl n i x).run a).1 = (step n i x s).1 ∧
      rep n ((impl n i x).run a).2 (step n i x s).2 := by
  intro ha
  by_cases hn : 2 < n
  · obtain ⟨hs, hh, hl, ht, hd⟩ := (show a.size = n ∧ _ from by simpa only [rep, if_pos hn] using ha)
    let h := atCell a 0
    let t := atCell a 1
    change h < slots n at hh
    change t = pos n h s.length at ht
    change ∀ k, k < s.length → s[k]? = some (atCell a (2 + pos n h k)) at hd
    have h0 : 0 < a.size := by omega
    have h1 : 1 < a.size := by omega
    have htb : t < slots n := ht ▸ posLt hn
    have hb : bump n t = pos n h (s.length+1) := ht ▸ bumpPos hn
    have hfull : bump n t = h ↔ s.length = slots n - 1 := by rw [hb, fullPos hh hl]
    have hempty : h = t ↔ s = [] := by
      constructor
      · intro he
        have hz : (0 : ℕ) < slots n := by omega
        have hp : pos n h 0 = pos n h s.length := (posZero hh).trans (he.trans ht)
        have eq := posInject hh hz hl hp
        cases s with
        | nil => rfl
        | cons z zs => simp at eq
      · rintro rfl
        exact (posZero hh).symm.trans ht.symm
    by_cases hi : i = 0
    · cases s with
      | nil =>
        have he := hempty.mpr rfl
        dsimp [h, t] at he
        simp only [impl, step, if_pos hn, if_pos hi, runBind, runRead, if_pos he, runPure]
        exact ⟨rfl, ha⟩
      | cons y ys =>
        have he : h ≠ t := fun e => by simpa using hempty.mp e
        have hy := hd 0 (by simp)
        simp only [List.getElem?_cons_zero, posZero hh, Option.some.injEq] at hy
        have hnew : rep n (put a 0 (bump n h)) ys := by
          simp only [rep, if_pos hn, putSize, hs, putSame _ _ _ h0,
            putOther _ 0 1 _ (by decide), true_and]
          refine ⟨Nat.mod_lt _ (by omega), by simp at hl; omega, ?_, ?_⟩
          · rw [posBump hh]
            simpa [t, Nat.add_comm] using ht
          · intro k hk
            rw [posBump hh, putOther _ _ _ _ (by omega)]
            simpa using hd (k+1) (by simp; omega)
        dsimp [h, t] at he hy hnew
        have haddr : address n (atCell a 0) = 2 + atCell a 0 := addressEq hh
        simp only [impl, step, if_pos hn, if_pos hi, runBind, runRead, if_neg he,
          runWrite, runPure, haddr]
        exact ⟨hy.symm, hnew⟩
    · by_cases hf : bump n t = h
      · have hlen := hfull.mp hf
        have hblock : ¬ s.length < slots n - 1 := by omega
        dsimp [h, t] at hf
        simp only [impl, step, if_pos hn, if_neg hi, runBind, runRead, if_pos hf,
          if_neg hblock, runPure]
        exact ⟨trivial, ha⟩
      · have hlen : s.length < slots n - 1 := by have := fun e => hf (hfull.mpr e); omega
        have haddr := addressEq (n := n) htb
        have hnew : rep n (put (put a (2+t) x) 1 (bump n t)) (s ++ [x]) := by
          have ha' : 2+t < a.size := by unfold slots at htb; omega
          have h1' : 1 < (put a (2+t) x).size := by simpa [putSize]
          simp only [rep, if_pos hn, putSize, hs, putSame _ _ _ h1',
            putOther _ 1 0 _ (by decide), putOther _ (2+t) 0 _ (by omega), List.length_append,
            List.length_singleton, true_and]
          refine ⟨hh, by omega, hb, ?_⟩
          intro k hk
          rw [putOther _ _ _ _ (by omega)]
          by_cases hks : k < s.length
          · have hne : 2 + pos n h k ≠ 2+t := by
              intro he
              have ep : pos n h k = pos n h s.length := by rw [← ht]; omega
              have := posInject hh (by omega) hl ep
              omega
            rw [putOther _ _ _ _ hne, List.getElem?_append_left hks]
            exact hd k hks
          · have ek : k = s.length := by omega
            subst k
            rw [← ht, putSame _ _ _ ha', List.getElem?_append_right (by omega)]
            simp
        dsimp [h, t] at hf haddr hnew
        simp only [impl, step, if_pos hn, if_neg hi, if_pos hlen, runBind, runRead,
          if_neg hf, runWrite, runPure, haddr]
        exact ⟨trivial, hnew⟩
  · have hs : s = [] := (show a.size = n ∧ s = [] from by simpa [rep, hn] using ha).2
    subst s
    have hz : slots n - 1 = 0 := by unfold slots; omega
    have hblock : ¬ ([] : List ℕ).length < slots n - 1 := by simp [hz]
    by_cases hi : i = 0
    · simp only [impl, step, if_neg hn, if_pos hi, runPure]
      exact ⟨rfl, ha⟩
    · simp only [impl, step, if_neg hn, if_neg hi, if_neg hblock, runPure]
      exact ⟨trivial, ha⟩

theorem correct : MachineKit.Refines (spec impl) (model start step) :=
  simulate rep initial localStep

derive_machine fast from correct

end Applications.Fifo
