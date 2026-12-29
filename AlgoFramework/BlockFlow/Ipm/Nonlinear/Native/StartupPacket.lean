import BlockFlow.Ipm.Nonlinear.Native.StartupRuntimeRun
import BlockFlow.Ipm.Nonlinear.Native.StartupPacketWrite

/-! # Standard real-list serialization and output for startup

The first two payload scalars supply the block width and joined
vertex count. The original graph and cost circuit follow, with
workspace for all native startup controls. The program's sole
fixed numerical parameter is the risk exponent. The output is a
standard real list containing the objective and fifteen controls.
-/
namespace BlockFlow.Ipm.Nonlinear.Native.Startup

open Engine NativeReal IndexedExpr NativeReal.RegisterProgram Formalgo
open Applications Applications.Circuit.Reverse.Native
open Gen.Curvature BlockFlow.Gen BlockFlow.Ipm.Nonlinear.Parameters BlockFlow.Ipm.Nonlinear

variable (I : BlockInstance) (c : Circuit I.J) (f : Fin I.m → ℝ) (L ε δ : ℝ)

def payload : List ℝ :=
  header I c L ε δ 3 43 ++ edgeColumns I f ++ blank I c ++ streamData I c 3 43

noncomputable def packet : List ℝ :=
  [(Raw.width (I.join f):ℝ),((I.join f).n:ℝ)] ++ payload I c f L ε δ

theorem source_eq : source I c f L ε δ 3 43 =
    List.replicate 3 (payloadLength I c 43 : ℝ) ++ payload I c f L ε δ := by
  simp [source,columns,front,payload,List.append_assoc]

theorem payload_length : (payload I c f L ε δ).length = payloadLength I c 43 := by
  have h := source_length_payload I c f L ε δ 3 43
  rw [source_eq,List.length_append,List.length_replicate] at h
  omega

theorem packet_length : (packet I c f L ε δ).length = 2+payloadLength I c 43 := by
  simp [packet,payload_length]
  omega

theorem packet_bound : (packet I c f L ε δ).length ≤ 5*I.m+30*c.size+6*I.J+128 := by
  have h := source_bound I c f L ε δ 3 43
  rw [source_length_payload] at h
  rw [packet_length]
  omega

theorem initial_aligned : Aligned I c f L ε δ 3 43
    (PacketList.coding.encode (packet I c f L ε δ)) := by
  intro j hj
  change (Packet.coding.encode (packet I c f L ε δ)).read j =
    (Loads.memory (source I c f L ε δ 3 43)).read j
  rw [Packet.initial,source_eq]
  change ((↑(packet I c f L ε δ).length :: packet I c f L ε δ).getD j 0) =
    (List.replicate 3 (payloadLength I c 43:ℝ) ++ payload I c f L ε δ).getD j 0
  unfold packet
  change ([((packet I c f L ε δ).length:ℝ),(Raw.width (I.join f):ℝ),((I.join f).n:ℝ)] ++
    payload I c f L ε δ).getD j 0 = _
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simpa using hj),List.getElem?_append_right (by simpa using hj)]
  rfl

/-- Objective, R, exponent, dyadic power, ten derived controls,
trial ceiling and regularizer fuel. -/
def resultRegs : List ℕ := [122,77,78,79] ++ (List.range 10).map (fun j => 83+j) ++ [109,121]

def checker (a : ℕ) : Code :=
  ((runtimeCode 3 1 2 a).thenDo (load 122 44)).thenDo (PacketList.writeList 123 124 125 resultRegs)

noncomputable def answer (d : Problem (I.join f)) (a : ℕ) : List ℝ :=
  [I.objective f,d.R,↑(Execution.counts d a).ell,dyadicScale d.R] ++
    List.ofFn (scheduleValues d.R a) ++
    [((Execution.counts d a).steps:ℝ),↑(Execution.Regularizer.publicFuel d a)]

private theorem resultRegs_length : resultRegs.length = 16 := by simp [resultRegs]

private theorem resultRegs_bound {n s : ℕ} (hn : 125 ≤ n) (hs : s ∈ resultRegs) :
    s ≤ n ∧ s ≠ 123 ∧ s ≠ 124 ∧ s ≠ 125 := by
  simp only [resultRegs,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    List.mem_map,List.mem_range] at hs
  rcases hs with (h|h)|h
  · rcases h with rfl|rfl|rfl|rfl <;> omega
  · obtain ⟨j,hj,rfl⟩ := h; omega
  · rcases h with rfl|rfl <;> omega

/-- Close the startup at the standard native real-list boundary.
The graph may be disconnected; its original scale and objective
are used with the joined problem's numerical trial counts. -/
theorem machine_startup (a : ℕ) (hf : I.StrictlyFeasible f) (hc : I.SmoothCosts L)
    (hm : 1 ≤ I.m) (he : 0 < ε ∧ ε ≤ 1) (hd : 0 < δ)
    (hsafe : c.SafeAtZero) (hcost : c.cost = I.totalCost) :
    let d := BlockInstance.joinProblem hf hc hm he hd
    Outputs (PacketList.algorithm (checker a)) machine.semantics (packet I c f L ε δ) (answer I f d a) ∧
    HaltsWithin (PacketList.algorithm (checker a)) machine.semantics (packet I c f L ε δ)
      (421*I.m+30*I.J+189*c.size+4*scaleBits d.R+1129+54*trialStepsFuel a (scaleBits d.R)) := by
  intro d
  let t := PacketList.coding.encode (packet I c f L ε δ)
  have ha := initial_aligned I c f L ε δ
  have hw : t.read 1 = (Raw.width (I.join f):ℝ) := by
    change (Packet.coding.encode (packet I c f L ε δ)).read 1 = _
    rw [Packet.initial]; rfl
  have hn : t.read 2 = ((I.join f).n:ℝ) := by
    change (Packet.coding.encode (packet I c f L ε δ)).read 2 = _
    rw [Packet.initial]; rfl
  have hz : t.read 0 = (packet I c f L ε δ).length := by
    change (Packet.coding.encode (packet I c f L ε δ)).read 0 = _
    rw [Packet.initial]; rfl
  obtain ⟨u,w,hwork,hu,hobj,_,hR,hell,hB,hs,hsteps,hfuel,hframe⟩ :=
    runtime_runs c 3 43 1 2 a ha (by decide) (by decide) (by decide) hw hn hf hc hm he hd hsafe hcost
  have hptr : u.read 44 = (Objective.valueCell I c (bankAddress I 3 43):ℝ) := by
    refine (hframe 44 ?_).trans ?_
    · simp only [runtimeWrites,writes,Objective.writes,Scatter.Plan.writeSet,Loads.plan,
        Scale.plan,scratch,Segment.contains,reserved,Objective.registers,Scale.Doubling.region,
        Derived.region,RuntimeTrial.region,TrialCount.region]
      have hb : 3+80+43 ≤ bankAddress I 3 43 := by change _ ≤ 3+80+43+5*I.m; omega
      omega
    · exact (aligned_reg I c f L ε δ 3 43 ha 41 (by decide)).trans rfl
  let v := u.write 122 (u.read (Objective.valueCell I c (bankAddress I 3 43)))
  have hload : (load 122 44).Runs sem u v 1 := load_runs u _ _ _ hptr
  have hlen : 125 ≤ (packet I c f L ε δ).length := by
    rw [packet_length]; unfold payloadLength; omega
  have h0 : v.read 0 = (packet I c f L ε δ).length := by
    have hk := hframe _ (before_kept c 3 43 (by decide : 0 < 3))
    change u.read 0 = _
    exact hk.trans hz
  obtain ⟨s,hwrite,hout⟩ := PacketList.writeList_runs 123 124 125 _ resultRegs v h0
    ⟨by decide,by omega⟩ ⟨by decide,by omega⟩ ⟨by decide,hlen⟩ (by decide) (by decide) (by decide)
    (fun _ hs => resultRegs_bound hlen hs)
  rw [resultRegs_length] at hwrite
  have hanswer : resultRegs.map v.read = answer I f d a := by
    have hfirst : v.read 122 = I.objective f := by simp [v,Tape.write,hobj]
    have hvalue (j : Fin 10) : v.read (83+j.val) = scheduleValues d.R a j := by
      have hj := j.isLt
      simpa [v,Tape.write,show 83+j.val ≠ 122 by omega] using hs j
    unfold resultRegs answer
    simp only [List.map_append,List.map_cons,List.map_nil,List.map_map,hfirst]
    have hmid : (List.range 10).map (v.read ∘ fun j => 83+j) = List.ofFn (scheduleValues d.R a) := by
      apply List.ext_getElem
      · simp
      · intro k hk hk'
        simp only [List.getElem_map,List.getElem_range,Function.comp_apply,List.getElem_ofFn]
        exact hvalue ⟨k,by simpa using hk'⟩

    rw [hmid]
    simp [v,Tape.write,hR,hell,hB,hsteps,hfuel,d]
  have hrun : (checker a).Runs sem t s (w+1+37) := (hu.thenDo hload).thenDo hwrite
  change w ≤ 421*I.m+30*I.J+189*c.size+4*scaleBits d.R+1090+54*trialStepsFuel a (scaleBits d.R) at hwork
  have result := PacketList.run hrun (n := 421*I.m+30*I.J+189*c.size+4*scaleBits d.R+1129+54*trialStepsFuel a (scaleBits d.R)) (by omega)
  rw [hout,hanswer] at result
  exact result

end BlockFlow.Ipm.Nonlinear.Native.Startup
