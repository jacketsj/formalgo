import Applications.Scan
import Applications.FifoScan
import Engine.Linked
import Engine.Links
import Engine.Visit

namespace Applications.BreadthProof

open Engine.Access Engine.Access.Linked

variable {n : ℕ}

private abbrev head (q : List (Fin n)) : ℕ := Links.head addr 0 q
private def link (v : Fin n) : ℕ := addr v - 1 - 1
private def label (v : Fin n) : ℕ := addr v - 1

private abbrev Chain (a : Array ℕ) (q : List (Fin n)) : Prop :=
  Links.Chain addr 0 (fun v => cell a (link v)) q

private theorem label_inj : Function.Injective (label : Fin n → ℕ) := by
  intro v u h
  apply Fin.ext
  unfold label addr at h
  omega

private theorem link_inj : Function.Injective (link : Fin n → ℕ) := by
  intro v u h
  apply Fin.ext
  unfold link addr at h
  omega

private theorem link_ne_header (v : Fin n) : link v ≠ 1 := by
  unfold link addr
  omega

private theorem head_eq_zero (q : List (Fin n)) : head q = 0 ↔ q = [] :=
  Links.head_eq_stop addr 0 (by simp [addr]) q

open Links (cell_set_ne cell_set_eq last_mem)

open FifoScan

private def codeLabel (d : Option ℕ) : ℕ := (d.map (·+1)).getD 0

private structure Rep (a : Array ℕ) (s : FifoScan.State n) : Prop where
  table : Table a s.rest
  chain : Chain a s.queue
  last : ∀ v, s.queue.getLast? = some v → cell a 1 = addr v
  labels : ∀ v, cell a (label v) = codeLabel (s.distance v)
  fresh : ∀ v, s.distance v = none → cell a (link v) = 0

private theorem advanceLabel {d cap n : ℕ} (hd : d < n) (hc : 3*n+2 ≤ cap) :
    advance cap (d+1) = d+2 := by
  simp [advance, show d+1 < cap by omega]

private theorem step_rep {adj : Fin n → List (Fin n)} {root : Fin n}
    {s : FifoScan.State n} {a : Array ℕ} {cap : ℕ}
    (hv : Valid adj root s) (hnd : s.queue.Nodup)
    (hDist : ∀ u d, Known s u d → d < n)
    (hrep : Rep a s) (hs : a.size = cap) (hc : 3*n+2 ≤ cap) (hq : s.queue ≠ []) :
    let out := (Scan.breadth cap (head s.queue) 0).run a
    out.1 = head (step s).queue ∧ Rep out.2 (step s) ∧ out.2.size = cap := by
  cases hqs : s.queue with
  | nil => exact (hq hqs).elim
  | cons u us =>
    have holdChain : Chain a (u :: us) := hqs ▸ hrep.chain
    have huq : u ∈ s.queue := by simp [hqs]
    cases hr : s.rest u with
    | nil =>
      have he := hrep.table.empty u hr
      have hm : step s = {s with queue := us} := by simp [step, hqs, hr]
      simp only [head, Links.head, List.map_cons, List.headD_cons]
      rw [hm]
      walk_step [Scan.breadth, he, eq_self]
      obtain ⟨next, chain⟩ := Links.Chain.advance holdChain
      refine ⟨next, ⟨hrep.table, chain, ?_, hrep.labels, hrep.fresh⟩, hs⟩
      intro v hv'
      apply hrep.last
      rw [hqs, List.getLast?_cons, hv']
      rfl
    | cons v es =>
      let e := cell a (addr u)
      let b := a.setIfInBounds (addr u) (cell a (e-1))
      obtain ⟨he, hev, ht⟩ := hrep.table.pop u v es hr (by omega)
      change e ≠ 0 at he
      change cell a e = addr v at hev
      have hsize : b.size = cap := by simp [b, hs]
      have hl (w : Fin n) : cell b (label w) = cell a (label w) :=
        cell_set_ne _ _ _ _ (by unfold label addr; omega)
      have hlink (w : Fin n) : cell b (link w) = cell a (link w) :=
        cell_set_ne _ _ _ _ (by unfold link addr; omega)
      have hb1 : cell b 1 = cell a 1 :=
        cell_set_ne _ _ _ _ (by unfold addr; omega)
      have hseen : cell b (label v) = codeLabel (s.distance v) :=
        (hl v).trans (hrep.labels v)
      have hbChain : Chain b s.queue := hrep.chain.frame (fun w _ => hlink w)
      have hconsume : Rep b (consume s u es) :=
        ⟨ht, hbChain, fun w hw => hb1.trans (hrep.last w hw),
          fun w => (hl w).trans (hrep.labels w),
          fun w h => (hlink w).trans (hrep.fresh w h)⟩
      have eEq : cell a (addr u) = e := rfl
      have bEq : a.setIfInBounds (addr u) (cell a (e-1)) = b := rfl
      have labelEq (w : Fin n) : addr w - 1 = label w := rfl
      cases hdv : s.distance v with
      | some k =>
        have hm : step s = consume s u es := by simp [step, hqs, hr, hdv]
        simp only [head, Links.head, List.map_cons, List.headD_cons]
        rw [hm]
        have hn : cell b (label v) ≠ 0 := by simp [hseen, hdv, codeLabel]
        have hexec : (Scan.breadth cap (addr u) 0).run a = (addr u, b) := by
          unfold Scan.breadth
          simp only [read_bind, eEq, if_neg he, hev, write_bind, bEq, labelEq, if_neg hn, pure_end]
        rw [hexec]
        exact ⟨by simp [consume, hqs], hconsume, hsize⟩
      | none =>
        obtain ⟨d, hdu⟩ := hv.queued u huq
        have hdu' : s.distance u = some d := hdu
        have hm : step s = enqueue (consume s u es) v (d+1) := by
          simp [step, hqs, hr, hdv, hdu']
        have huLabel : cell b (label u) = d+1 := by rw [hl, hrep.labels, hdu']; rfl
        have hvLabel : cell b (label v) = 0 := by rw [hseen, hdv]; rfl
        have hvq : v ∉ s.queue := by
          intro hv'
          obtain ⟨j, hj⟩ := hv.queued v hv'
          change s.distance v = some j at hj
          rw [hdv] at hj
          contradiction
        let last := us.getLastD u
        have hlast : s.queue.getLast? = some last := by
          simp [hqs, List.getLast?_cons, last]
        let c := b.setIfInBounds (label v) (d+2)
        let final := (c.setIfInBounds (link last) (addr v)).setIfInBounds 1 (addr v)
        have hcSize : c.size = cap := by simp [c, hsize]
        have hcLink (w : Fin n) : cell c (link w) = cell b (link w) :=
          cell_set_ne _ _ _ _ (by unfold label link addr; omega)
        have hcTail : cell c 1 = addr last :=
          (cell_set_ne _ _ _ _ (by unfold label addr; omega)).trans (hconsume.last last hlast)
        have hadv := advanceLabel (hDist u d hdu) hc
        have hexec : (Scan.breadth cap (addr u) 0).run a = (addr u, final) := by
          unfold Scan.breadth
          have cEq : b.setIfInBounds (label v) (d+2) = c := rfl
          simp only [read_bind, eEq, if_neg he, hev, write_bind, bEq, labelEq,
            hvLabel, if_true, huLabel, hadv, cEq, hcTail,
            show label last - 1 = link last from rfl, pure_end, final]
        simp only [head, Links.head, List.map_cons, List.headD_cons]
        rw [hexec, hm]
        refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_⟩, by simp [final, hcSize]⟩
        · simp [enqueue, consume, hqs]
        · exact ((hconsume.table.mark v (d+2)).link last (addr v)).header (addr v)
        · have hzero := (hcLink v).trans (hconsume.fresh v hdv)
          have hlinkCap : link last < c.size := by unfold link addr; omega
          have hmarked := hbChain.frame (fun w _ => hcLink w)
          exact (hmarked.set_append link_inj hnd hlast hvq hzero hlinkCap).set_other
            (fun w _ => link_ne_header w)
        · intro w hw
          change (s.queue ++ [v]).getLast? = some w at hw
          have hwv : w = v := by simpa using hw.symm
          subst w
          exact cell_set_eq _ _ _ (by simp [hcSize]; omega)
        · intro w
          have hf (w : Fin n) : cell final (label w) = cell c (label w) := by
            rw [cell_set_ne _ _ _ _ (by unfold label addr; omega),
              cell_set_ne _ _ _ _ (by unfold label link addr; omega)]
          rw [hf]
          by_cases hw : w = v
          · subst w
            rw [show cell c (label v) = d+2 from cell_set_eq _ _ _ (by unfold label addr; omega)]
            simp [enqueue, codeLabel]
          · rw [cell_set_ne _ _ _ _ (fun he => hw (label_inj he))]
            simpa [enqueue, consume, Function.update_of_ne hw] using hconsume.labels w
        · intro w hw
          change Function.update s.distance v (some (d+1)) w = none at hw
          have hwv : w ≠ v := by intro h; subst w; simp at hw
          have hn : s.distance w = none := by simpa [Function.update_of_ne hwv] using hw
          have hwl : w ≠ last := by
            intro heq
            subst w
            obtain ⟨k, hk⟩ := hv.queued last (last_mem hlast)
            change s.distance last = some k at hk
            rw [hn] at hk
            contradiction
          rw [cell_set_ne _ _ _ _ (link_ne_header w),
            cell_set_ne _ _ _ _ (fun he => hwl (link_inj he)), hcLink]
          exact hconsume.fresh w hn

private theorem walk_rep {adj : Fin n → List (Fin n)} {root : Fin n}
    {s : FifoScan.State n} {a : Array ℕ} {cap : ℕ}
    (hv : Valid adj root s) (hrep : Rep a s) (hs : a.size = cap) (hc : 3*n+2 ≤ cap)
    (fuel : ℕ) :
    let out := (walk Scan.breadth cap 0 fuel (head s.queue)).run a
    out.1 = head (FifoScan.run fuel s).queue ∧ Rep out.2 (FifoScan.run fuel s) := by
  let simulation (cursor : ℕ) (a : Array ℕ) (s : FifoScan.State n) :=
    cursor = head s.queue ∧ Rep a s ∧ a.size = cap ∧ Valid adj root s
  have stop (a : Array ℕ) (s : FifoScan.State n) (h : simulation 0 a s) : step s = s := by
    have hq := (head_eq_zero _).mp h.1.symm
    simp [step, hq]
  have next (cursor : ℕ) (a : Array ℕ) (s : FifoScan.State n) (hne : cursor ≠ 0)
      (h : simulation cursor a s) :
      let r := (Scan.breadth cap cursor 0).run a
      simulation r.1 r.2 (step s) := by
    obtain ⟨rfl, hrep, hs, hv⟩ := h
    have hq : s.queue ≠ [] := fun h => hne ((head_eq_zero _).mpr h)
    obtain ⟨hout, hrep', hs'⟩ :=
      step_rep hv hv.nodup (fun _ _ h => hv.distance_lt h) hrep hs hc hq
    exact ⟨hout, hrep', hs', valid_step hv⟩
  obtain ⟨hout, hrep', _, _⟩ :=
    walk_simulates step FifoScan.run (fun _ => rfl) (fun _ _ => rfl) simulation
      stop next fuel ⟨rfl, hrep, hs, hv⟩
  exact ⟨hout, hrep'⟩

/-- Read labels in vertex order. Zero means unreachable, and a positive label
is one plus the length of a shortest walk from the root. -/
def shortest (adj : Fin n → List (Fin n)) (root v : Fin n) (d : Option ℕ) : Prop :=
  match d with
  | none => ∀ k, ¬ BFSTrial.Walk (BreadthApplication.graph adj) root k v
  | some d => BFSTrial.Walk (BreadthApplication.graph adj) root d v ∧
      ∀ k, BFSTrial.Walk (BreadthApplication.graph adj) root k v → d ≤ k

/-- The sparse image supplies the pending lists and the initial root record. -/
def initialized (img : Offline.Image) (adj : Fin n → List (Fin n)) (root : Fin n) : Prop :=
  3*n+2 ≤ img.capacity ∧ budget adj ≤ img.capacity ∧ img.cursor = addr root ∧
  Table img.initial adj ∧ cell img.initial 1 = addr root ∧
  (∀ v, cell img.initial (addr v-1) = if v = root then 1 else 0) ∧
  (∀ v : Fin n, cell img.initial (addr v-1-1) = 0) ∧
  img.output = (List.finRange n).map (fun v => addr v-1)

def result (img : Offline.Image) (ys : List ℕ) : Prop :=
  ∀ (n : ℕ) (adj : Fin n → List (Fin n)) (root : Fin n), initialized img adj root →
    ∃ distance : Fin n → Option ℕ,
      ys = (List.finRange n).map (fun v => codeLabel (distance v)) ∧
      ∀ v, shortest adj root v (distance v)

theorem correct : MachineKit.Refines (Offline.spec Scan.breadth) (Offline.task result) := by
  apply Offline.verify
  intro img n adj root h
  obtain ⟨hcap, hbudget, hcursor, htable, htail, hlabels, hlinks, hout⟩ := h
  have hrep : Rep img.initial (initial adj root) := by
    refine ⟨htable, ⟨hlinks root, trivial⟩, ?_, ?_, fun v _ => hlinks v⟩
    · intro v hv
      have hr : root = v := Option.some.inj hv
      rw [← hr]
      exact htail
    · intro v
      by_cases hvr : v = root <;> simp [initial, codeLabel, label, hlabels, hvr]
  obtain ⟨_, hfinal⟩ :=
    walk_rep (valid_initial adj root) hrep img.initial_size hcap img.capacity
  let s := FifoScan.run img.capacity (initial adj root)
  refine ⟨s.distance, ?_, (complete adj root img.capacity hbudget).2⟩
  rw [Offline.Image.result, hout, List.map_map]
  apply List.map_congr_left
  intro v _
  change cell (img.compute Scan.breadth).2 (label v) = _
  rw [Offline.Image.compute, hcursor]
  exact hfinal.labels v

end Applications.BreadthProof
