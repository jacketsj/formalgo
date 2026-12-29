import BlockFlow.Impl.Hierarchy.GraphPreambleWords

/-! Size and metadata of the represented raw hierarchy request.
The input metric includes the explicitly supplied magnitude cap,
the graph arrays and every sign-tape word. -/
namespace BlockFlow.Impl.Hierarchy.GraphPreambleWords

open Engine Engine.Library MachineKit.Control Formalgo Formalgo.Lib.IR

variable {N M : Nat} (G : Digraph N M)

theorem source_ok {B r ell S C : Nat} (u : Fin M → Nat) (xs : List Nat) (i : Nat)
    (hn : N ≤ B) (hm : M ≤ B) (hS : 0 < S) (hC : 0 < C) :
    preambleOK (sourceInput G B r ell S C u xs i) := by
  simp [preambleOK,sourceInput,n,m,graph,nums,GraphPreambleWords.B,GraphPreambleWords.S,
    GraphPreambleWords.C,NaturalIncidence.Endpoint.finiteInput,hn,hm,hS,hC]

theorem source_length (B r ell S C : Nat) (u : Fin M → Nat) (xs : List Nat) (i : Nat) :
    (words (sourceInput G B r ell S C u xs i)).length=3*M+xs.length+11 := by
  have hc : (words (B,r,ell,S,C)).length=5 := rfl
  have hg : (words (NaturalIncidence.Endpoint.finiteInput G.tail G.head,List.ofFn u)).length=3*M+4 := by
    change (([N] ++ ([M] ++ words (List.ofFn (fun e => ((G.tail e).val,(G.head e).val))))) ++
      words (List.ofFn u)).length=_
    simp only [List.length_append,List.length_singleton]
    rw [WordMetric.listLength _ (k := 2) (fun _ => rfl),
      WordMetric.listLength _ (k := 1) (fun _ => rfl)]
    simp
    omega
  change (words (B,r,ell,S,C) ++
    (words (NaturalIncidence.Endpoint.finiteInput G.tail G.head,List.ofFn u) ++
      (words xs ++ [i]))).length=_
  simp only [List.length_append,List.length_singleton,hc,hg]
  rw [WordMetric.listLength _ (k := 1) (fun _ => rfl)]
  omega

theorem source_metric_le {B r ell S C w : Nat} (u : Fin M → Nat) (xs : List Nat) (i : Nat)
    (hB : B ≤ 2^w) (hr : r ≤ 2^w) (he : ell ≤ 2^w) (hS : S ≤ 2^w) (hC : C ≤ 2^w)
    (hn : N ≤ 2^w) (hm : M ≤ 2^w) (hu : ∀ e, u e ≤ 2^w)
    (ht : xs.length ≤ 2^w) (hx : ∀ a∈xs, a ≤ 2^w) (hi : i ≤ 2^w) :
    inputMetric (sourceInput G B r ell S C u xs i) ≤ 2^(w+4) := by
  have hcfg : WordMetric.Fits (2^w) (B,r,ell,S,C) :=
    WordMetric.prod (WordMetric.nat hB) (WordMetric.prod (WordMetric.nat hr)
      (WordMetric.prod (WordMetric.nat he) (WordMetric.prod (WordMetric.nat hS) (WordMetric.nat hC))))
  have hgraph : WordMetric.Fits (2^w) (NaturalIncidence.Endpoint.finiteInput G.tail G.head) := by
    unfold NaturalIncidence.Endpoint.finiteInput
    exact WordMetric.prod (WordMetric.nat hn) (WordMetric.prod (WordMetric.nat hm)
      (WordMetric.ofFn hm (fun e => WordMetric.prod (WordMetric.nat ((G.tail e).isLt.le.trans hn))
        (WordMetric.nat ((G.head e).isLt.le.trans hn)))))
  have hf : WordMetric.Fits (2^w) (sourceInput G B r ell S C u xs i) :=
    WordMetric.prod hcfg (WordMetric.prod (WordMetric.prod hgraph (WordMetric.ofFn hm (fun e => WordMetric.nat (hu e))))
      (WordMetric.prod (WordMetric.list ht (fun a ha => WordMetric.nat (hx a ha))) (WordMetric.nat hi)))
  apply WordMetric.metric_le
  · exact fun i hi => (hf i hi).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · change (words (sourceInput G B r ell S C u xs i)).length ≤ _
    rw [source_length,pow_add]
    have h1 : 1 ≤ (2:Nat)^w := Nat.one_le_two_pow
    omega

end BlockFlow.Impl.Hierarchy.GraphPreambleWords
