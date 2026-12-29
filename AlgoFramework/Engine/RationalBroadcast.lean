import Engine.RationalZipExact
import Engine.PlanAllocation
import MachineKit.Retain

/-! # Broadcast a scalar to a guarded aligned operation

Allocate the left column once. The unchanged right column comes
back to the caller along with the new result, so a later pass can
read the same source without a separate copy.
-/

namespace Engine.RationalWords.Broadcast
open MachineKit.Control

abbrev Input := Nat × Nat × Words × List Words
abbrev Output := List Words × List Words

def size (x : Input) := x.2.2.2.length
def arrange (p : Input × List Words) : ZipFold.Input :=
  ((p.1.1,size p.1,p.1.2.1,p.1.2.2.2),1,p.2)
def start (x : Input) := arrange (x,List.replicate (size x) x.2.2.1)
def finish (p : ZipFold.Input) : Output := (p.1.2.2.2,p.2.2)
def output (x : Input) := finish (ZipFold.output (start x))

def prepare : Algorithm start := (Algorithm.appendRows size (fun x => x.2.2.1)).map arrange
def zip : Algorithm ZipFold.output := ⟨ZipFold.controller,ZipFold.work,ZipFold.solves⟩
def plan : Algorithm output := (prepare.thenDo zip).map finish

def work (x : Input) := size x+1+(2*size x+3)+1+ZipFold.work (start x)+1

theorem solves : plan.kernel.Solves (fun x y => y = output x) work := plan.correct

theorem retained (x : Input) : (output x).1 = x.2.2.2 := rfl

-- Sketch: Every cell of the freshly allocated column is the
-- same left operand. Apply the aligned traversal at each index.
theorem output_of_run {n cap tag : Nat} (a : Words) (b c : Fin n → Words)
    (h : ∀ i, Guard.run (cap,tag,a,b i) = Service.scalar (c i)) :
    output (cap,tag,a,List.ofFn b) = (List.ofFn b,List.ofFn c) := by
  refine Prod.ext rfl ?_
  have hr := ZipFold.output_of_run (cap := cap) (tag := tag) (fun _ => a) b c h
  have he : List.ofFn (fun _ : Fin n => a) = List.replicate n a := by
    apply List.ext_getElem <;> simp
  rw [he] at hr
  simpa only [output,start,size,arrange,finish,List.length_ofFn] using congrArg Prod.snd hr

instance : Growth work := by
  unfold work ZipFold.work ScatterFold.work ZipFold.size start arrange size Guard.work Guard.cap
  dsimp only
  infer_instance

attribute [charge_atom] work

noncomputable def tree : InvariantProgram plan.kernel :=
  .thenDo (.thenDo (.infer prepare.kernel) (.cached ZipFold.code ZipFold.tree)) (.infer _)

noncomputable def code := compile_invariant_region(tree)

build_word compiled from (Mobile.certificate code solves)

end Engine.RationalWords.Broadcast
