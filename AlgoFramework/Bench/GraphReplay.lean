import Applications.GraphInput

/-! Feed the same CSR inputs and independent answers to the linked representation.
The machine proof applies to the encoded images. Parsing CSR is a test adapter. -/
namespace Bench.GraphReplay
open Applications

def check (isDFS : Bool) (examplePair : List ℕ × List ℕ) : Bool :=
  match examplePair.1 with
  | n :: m :: root :: body =>
    if h : root < n then
      let offsets := body.take (n+1)
      let edges := body.drop (n+1)
      let adj (v : Fin n) :=
        let start := offsets[v.val]?.getD 0
        let stop := offsets[v.val+1]?.getD 0
        ((edges.drop start).take (stop-start)).filterMap fun u =>
          if hu : u < n then some (⟨u, hu⟩ : Fin n) else none
      let r : Fin n := ⟨root, h⟩
      let img := GraphInput.image adj r (if isDFS then Engine.Access.Linked.addr r else 1)
      let expected := if isDFS then examplePair.2.map fun p => if p = 0 then 0 else 3*(p-1)+4
        else examplePair.2
      offsets.length == n+1 && edges.length == m && offsets.getLast? == some m &&
        edges.all (· < n) && GraphInput.execute (if isDFS then Scan.depth else Scan.breadth) img == expected
    else false
  | _ => false

end Bench.GraphReplay
