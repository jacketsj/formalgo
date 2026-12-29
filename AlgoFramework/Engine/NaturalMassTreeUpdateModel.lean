import Engine.NaturalMassTreePath

/-! A point change preserves every cached subtree sum. The proof uses
only distinct addresses, local subtree validity and the exact read
law of the compiled indexed update. -/

namespace Engine.NaturalMassTree
open Finset

/-- A valid subtree depends on its own node addresses and leaf interval. -/
theorem valid_transfer {t t' : List Nat} {w w' : Nat → Nat} {h a s : Nat}
    (hv : Valid t w h a s) (hread : ∀ b, Descendant a b → read t' b = read t b)
    (hweight : ∀ j<2^h, w' (s+j)=w (s+j)) : Valid t' w' h a s := by
  induction h generalizing a s with
  | zero =>
    have hh := hweight 0 (by simp)
    change read t' a = w' s
    rw [hread a (desc_root a)]
    simpa using hv.trans (by simpa using hh.symm)
  | succ h ih =>
    rcases hv with ⟨hroot,hl,hr⟩
    refine ⟨?_,?_,?_⟩
    · rw [hread a (desc_root a),hread _ (desc_left (desc_root _)),
        hread _ (desc_right (desc_root _))]
      exact hroot
    · exact ih hl (fun b hb => hread b (desc_left hb)) (fun j hj =>
        hweight j (by rw [pow_succ]; omega))
    · refine ih hr (fun b hb => hread b (desc_right hb)) ?_
      intro j hj
      have hh := hweight (2^h+j) (by rw [pow_succ]; omega)
      simpa [Nat.add_assoc] using hh

/-- Every leaf lies below its stored ancestor total. -/
theorem weight_le_read {t : List Nat} {w : Nat → Nat} {h a s j : Nat}
    (hv : Valid t w h a s) (hj : j<2^h) : w (s+j) ≤ read t a := by
  rw [total_eq_mass hv,mass]
  exact single_le_sum (f := fun k => w (s+k)) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)

/-- The flat heap's leaf address decodes the represented weight. -/
theorem leaf_value {t : List Nat} {w : Nat → Nat} {h a s j : Nat}
    (hv : Valid t w h a s) (hj : j<2^h) : read t (a*2^h+j)=w (s+j) := by
  induction h generalizing a s j with
  | zero =>
    have hj0 : j=0 := by simpa using hj
    simpa [hj0,Valid] using hv
  | succ h ih =>
    rcases hv with ⟨_,hl,hr⟩
    by_cases hleft : j<2^h
    · rw [pow_succ,show a*(2^h*2)=2*a*2^h by ring]
      exact ih hl hleft
    · have hj' : j-2^h<2^h := by rw [pow_succ] at hj; omega
      have he : a*2^(h+1)+j=(2*a+1)*2^h+(j-2^h) := by
        rw [pow_succ,Nat.add_mul,show (2*a)*2^h=a*(2^h*2) by ring,one_mul]
        omega
      rw [he,ih hr hj',show s+2^h+(j-2^h)=s+j by omega]

private theorem unclipped {old new cap q : Nat} (hc : q+new≤cap) :
    min (q-old+new) cap=q-old+new := min_eq_left (by omega)

/-- The point-change read relation is enough to preserve a valid
subtree under its corresponding abstract point update. -/
theorem valid_change {t t' : List Nat} {w : Nat → Nat} {h a s j new cap : Nat}
    (hv : Valid t w h a s) (ha : 0<a) (hj : j<2^h) (hc : read t a+new≤cap)
    (hread : ∀ b, Descendant a b → read t' b = if b∈path a h j then
      min (read t b-w (s+j)+new) cap else read t b) :
    Valid t' (Function.update w (s+j) new) h a s := by
  induction h generalizing a s j with
  | zero =>
    have hj0 : j=0 := by simpa using hj
    subst j
    change read t' a = Function.update w (s+0) new s
    rw [hread a (desc_root a),if_pos (path_root hj),unclipped hc]
    change read t a = w s at hv
    rw [hv]
    simp
  | succ h ih =>
    rcases hv with ⟨hroot,hl,hr⟩
    let w' := Function.update w (s+j) new
    let old := w (s+j)
    have hroot' : read t' a = read t a-old+new := by
      rw [hread a (desc_root a),if_pos (path_root hj),unclipped hc]
    have hcapL : read t (2*a)+new≤cap := by omega
    have hcapR : read t (2*a+1)+new≤cap := by omega
    change Valid t' w' (h+1) a s
    by_cases hleft : j<2^h
    · have hpath := path_left (a := a) hleft
      have hlRead (b : Nat) (hb : Descendant (2*a) b) :
          read t' b = if b∈path (2*a) h j then min (read t b-old+new) cap else read t b := by
        have hne : b≠a := by have hh := desc_ge hb; omega
        rw [hread b (desc_left hb),hpath]
        simp [List.mem_append,hne,old]
      have hrRead (b : Nat) (hb : Descendant (2*a+1) b) : read t' b=read t b := by
        have hn : b∉path a (h+1) j := by
          rw [hpath,List.mem_append,List.mem_singleton]
          rintro (hm | hm)
          · exact desc_disjoint ha (path_desc hleft hm) hb
          · have hh := desc_ge hb
            omega
        rw [hread b (desc_right hb),if_neg hn]
      have hL := ih hl (by omega : 0<2*a) hleft hcapL hlRead
      have hR : Valid t' w' h (2*a+1) (s+2^h) := valid_transfer hr hrRead (fun l _ => by
        unfold w'
        apply Function.update_of_ne
        omega)
      refine ⟨?_,hL,hR⟩
      have hleft' : read t' (2*a)=read t (2*a)-old+new := by
        rw [hlRead _ (desc_root _),if_pos (path_root hleft),unclipped hcapL]
      have hold : old≤read t (2*a) := weight_le_read hl hleft
      rw [hroot',hleft',hrRead _ (desc_root _),hroot]
      omega
    · have hj' : j-2^h<2^h := by rw [pow_succ] at hj; omega
      have hs : s+2^h+(j-2^h)=s+j := by omega
      have hpath := path_right (a := a) hj (by omega)
      have hrRead (b : Nat) (hb : Descendant (2*a+1) b) :
          read t' b = if b∈path (2*a+1) h (j-2^h) then min (read t b-old+new) cap else read t b := by
        have hne : b≠a := by have hh := desc_ge hb; omega
        rw [hread b (desc_right hb),hpath]
        simp [List.mem_append,hne,old]
      have hlRead (b : Nat) (hb : Descendant (2*a) b) : read t' b=read t b := by
        have hn : b∉path a (h+1) j := by
          rw [hpath,List.mem_append,List.mem_singleton]
          rintro (hm | hm)
          · exact desc_disjoint ha hb (path_desc hj' hm)
          · have hh := desc_ge hb
            omega
        rw [hread b (desc_left hb),if_neg hn]
      have hR' := ih hr (by omega : 0<2*a+1) hj' hcapR
        (by intro b hb; rw [hs]; exact hrRead b hb)
      rw [hs] at hR'
      have hL : Valid t' w' h (2*a) s := valid_transfer hl hlRead (fun l hl => by
        unfold w'
        apply Function.update_of_ne
        omega)
      refine ⟨?_,hL,hR'⟩
      have hright' : read t' (2*a+1)=read t (2*a+1)-old+new := by
        rw [hrRead _ (desc_root _),if_pos (path_root hj'),unclipped hcapR]
      have hold := weight_le_read hr hj'
      rw [hs] at hold
      change old≤read t (2*a+1) at hold
      rw [hroot',hlRead _ (desc_root _),hright',hroot]
      omega

/-- Actual finite point update preserves the cached natural-weight
sum tree, with exactly one abstract leaf replacement. -/
theorem replace_valid (x : ReplaceInput) (w : Nat → Nat) (hN : x.2.1=2^x.1)
    (hj : x.2.2.2.1<x.2.1) (hsize : 2*x.2.1≤x.2.2.1.length)
    (hv : Valid x.2.2.1 w x.1 1 0) :
    Valid (replace x) (Function.update w x.2.2.2.1 x.2.2.2.2) x.1 1 0 := by
  have hj' : x.2.2.2.1<2^x.1 := hN ▸ hj
  have hleaf := leaf_value hv hj'
  simp only [one_mul,zero_add] at hleaf
  rw [← hN] at hleaf
  have h := valid_change (t' := replace x) (new := x.2.2.2.2) (cap := read x.2.2.1 1+x.2.2.2.2)
    hv (by decide) hj' le_rfl (by
      intro b _
      rw [read_replace x hN hj hsize,hleaf]
      simp only [path,one_mul,zero_add,hN])
  simpa using h

end Engine.NaturalMassTree
