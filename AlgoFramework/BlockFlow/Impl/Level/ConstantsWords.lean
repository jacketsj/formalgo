import BlockFlow.Impl.Level.Constants
import Engine.RationalWords
import Engine.WordMetric
import MachineKit.QuoteInvariantProgram

/-! Physical public level constants. The parameter denominators
are unit fractions. In the positive-round case both quality
coefficients are integers: multiply their intermediate beta
numerators by the common gamma denominator before adding one.
The resulting expressions have fixed degree and need no rational
reduction or variable exponentiation. -/
namespace BlockFlow.Impl.Level.ConstantsWords

open Engine MachineKit.Control Engine.RationalWords
open Formalgo Formalgo.Lib.IR

abbrev Input := Nat × Nat × Nat
abbrev Output := Words × Words × Words × Words

def phiDen (T D : Nat) := 208*(D+1)*T
def epsDen (T : Nat) := 18*(T*T)
def gammaDen (A E : Nat) := 2*A*E
def span (T D : Nat) := 2*D*(4*T+1)+2
def alpha (T D A : Nat) := max 1 (D*(2+2*T*(A+24)))
def beta (T D : Nat) := max 1 (2*D*(4*T+1))
def qualityScale (T D L A : Nat) := 16*(L*L)*alpha T D A*beta T D+1

def roundNum (T D A E : Nat) :=
  max (gammaDen A E) ((14*(2*E)+1)*span T D)
def repairNum (T D A E : Nat) :=
  max (gammaDen A E) (2*T*gammaDen A E+((26*T+13)*(2*E)+1)*span T D)
def quality (G U Q : Nat) := 1+(G+2*U+2)*Q

def naturalWord (v : Nat) : Words := ((v,0),1)
def unitWord (v : Nat) : Words := if v=0 then zero else ((1,0),v)

abbrev Denoms := Input × Nat × Nat
def denoms (x : Input) : Denoms := (x,phiDen x.1 x.2.1,epsDen x.1)
abbrev Terms := Nat × Nat × Nat × Nat × Nat × Nat
def terms (z : Denoms) : Terms :=
  let T := z.1.1
  let D := z.1.2.1
  let L := z.1.2.2
  let A := z.2.1
  let E := z.2.2
  let G := gammaDen A E
  let Q := qualityScale T D L A
  (A,E,G,Q,roundNum T D A E,repairNum T D A E)
def emit (z : Terms) : Output :=
  let G := z.2.2.1
  let Q := z.2.2.2.1
  (unitWord z.1,unitWord z.2.1,
    naturalWord (if G=0 then 1 else quality G z.2.2.2.2.1 Q),
    naturalWord (if G=0 then 1 else quality G z.2.2.2.2.2 Q))
def output (x : Input) : Output := emit (terms (denoms x))

def plan : Algorithm output :=
  (((Algorithm.act denoms).map terms).map emit).congr (fun _ => rfl)
def work (_ : Input) : Nat := 3
theorem solves : plan.kernel.Solves (fun x y => y=output x) work := plan.correct
instance : Growth work := by unfold work; infer_instance

noncomputable def tree : InvariantProgram plan.kernel := .infer _
set_option maxHeartbeats 2000000 in
-- Compile the fixed arithmetic in its denominator and term blocks.
noncomputable def code := compile_invariant_region(tree)
noncomputable def cachedTree : InvariantProgram plan.kernel := .cached code tree

build_word compiled from (Mobile.certificate code solves)

def encode (c : Constants ℚ) : Output :=
  (RationalWords.encode c.φ,RationalWords.encode c.ε,
    RationalWords.encode c.roundQ,RationalWords.encode c.repairQ)

theorem naturalWord_eq (v : Nat) : naturalWord v=RationalWords.encode (v:ℚ) := by
  simp [naturalWord,RationalWords.encode,MachineKit.Signed.domain_encode,MachineKit.Signed.pos,
    MachineKit.Signed.neg]

theorem unitWord_eq (v : Nat) : unitWord v=RationalWords.encode (1/(v:ℚ)) := by
  by_cases h : v=0
  · subst v
    simp [unitWord]
    rfl
  · have hp : 0<v := by omega
    rw [unitWord,if_neg h,one_div]
    simp [RationalWords.encode,Rat.inv_natCast_num_of_pos hp,Rat.inv_natCast_den_of_pos hp]
    rfl

private theorem max_div_form (b G : Nat) (hG : 0<G) :
    max 1 ((b:ℚ)/(G:ℚ)) = ((max G b : Nat):ℚ)/G := by
  have hg : 0<(G:ℚ) := by exact_mod_cast hG
  by_cases h : b ≤ G
  · rw [max_eq_left h]
    have h' : (b:ℚ)/(G:ℚ) ≤ 1 := (div_le_one hg).mpr (by exact_mod_cast h)
    rw [max_eq_left h',div_self hg.ne']
  · have h' : G ≤ b := by omega
    rw [max_eq_right h']
    have h'' : 1 ≤ (b:ℚ)/(G:ℚ) := (one_le_div hg).mpr (by exact_mod_cast h')
    rw [max_eq_right h'']

private theorem quality_form (G U Q : Nat) (hG : 0<G) :
    1+(1+2*((U:ℚ)/G)+2*(1/(G:ℚ)))*(Q:ℚ)/(1/(G:ℚ)) =
      (quality G U Q : ℚ) := by
  have hg : (G:ℚ)≠0 := by exact_mod_cast hG.ne'
  unfold quality
  push_cast
  field_simp

/-- The original four rational expressions have a common
unit-denominator presentation; in particular both qualities
are whole nonnegative numbers. The total zero-round case
retains the source's division-by-zero semantics. -/
theorem rational_eq (T D L : Nat) :
    let A := phiDen T D
    let E := epsDen T
    let G := gammaDen A E
    let Q := qualityScale T D L A
    rationalConstants T D L =
      ⟨1/(A:ℚ),1/(E:ℚ),
        (if G=0 then 1 else quality G (roundNum T D A E) Q : Nat),
        (if G=0 then 1 else quality G (repairNum T D A E) Q : Nat)⟩ := by
  dsimp only
  by_cases hT : T=0
  · subst T
    simp [rationalConstants,phiDen,epsDen,gammaDen]
  · let A := phiDen T D
    let E := epsDen T
    let G := gammaDen A E
    let Q := qualityScale T D L A
    have hA : 0<A := by unfold A phiDen; positivity
    have hE : 0<E := by unfold E epsDen; positivity
    have hG : 0<G := by unfold G gammaDen; positivity
    have ha : (A:ℚ)≠0 := by exact_mod_cast hA.ne'
    have he : (E:ℚ)≠0 := by exact_mod_cast hE.ne'
    have hg : (G:ℚ)≠0 := by exact_mod_cast hG.ne'
    have hAd : 208*((D:ℚ)+1)*T=(A:ℚ) := by simp [A,phiDen]
    have hEd : 18*(T:ℚ)^2=(E:ℚ) := by simp [E,epsDen,pow_two]
    have hGd : ((1:ℚ)/E)*(1/A)/2=1/(G:ℚ) := by
      unfold G gammaDen
      push_cast
      field_simp

    have hMix : 2+(1+24*((1:ℚ)/A))*(2*T/(1/A))=(2+2*T*(A+24):Nat) := by
      push_cast
      field_simp

    have hAlpha : max 1 ((D:ℚ)*(2+(1+24*((1:ℚ)/A))*(2*T/(1/A)))) =
        (alpha T D A : ℚ) := by
      rw [hMix]
      simp [alpha]
    have hBeta : max 1 (2*(D:ℚ)*(4*T+1))=(beta T D:ℚ) := by simp [beta]
    have hSpan : 2*(D:ℚ)*(4*T+1)+2=(span T D:ℚ) := by simp [span]
    have hRoundRaw : (14*((1:ℚ)/A)+1/G)*(span T D:ℚ) =
        (((14*(2*E)+1)*span T D:Nat):ℚ)/G := by
      unfold G gammaDen
      push_cast
      field_simp

    have hRepairRaw : 2*(T:ℚ)+(26*(1/A:ℚ)*T+13*(1/A:ℚ)+1/G)*(span T D:ℚ) =
        ((2*T*G+((26*T+13)*(2*E)+1)*span T D:Nat):ℚ)/G := by
      unfold G gammaDen
      push_cast
      field_simp

    have hRound : max 1 ((14*((1:ℚ)/A)+1/G)*(span T D:ℚ)) =
        (roundNum T D A E:ℚ)/G := by
      rw [hRoundRaw]
      exact max_div_form _ _ hG
    have hRepair : max 1 (2*(T:ℚ)+(26*(1/A:ℚ)*T+13*(1/A:ℚ)+1/G)*
        (span T D:ℚ)) = (repairNum T D A E:ℚ)/G := by
      rw [hRepairRaw]
      exact max_div_form _ _ hG
    have hQ : 16*(L:ℚ)^2*(alpha T D A:ℚ)*(beta T D:ℚ)+1=(Q:ℚ) := by
      simp [Q,qualityScale,pow_two]
    change rationalConstants T D L = ⟨1/(A:ℚ),1/(E:ℚ),
      (if G=0 then 1 else quality G (roundNum T D A E) Q : Nat),
      (if G=0 then 1 else quality G (repairNum T D A E) Q : Nat)⟩
    rw [if_neg hG.ne',if_neg hG.ne']
    simp only [rationalConstants,hAd,hEd,hGd,hSpan,hAlpha,hBeta,hRound,hRepair,hQ]
    rw [quality_form G _ Q hG,quality_form G _ Q hG]

theorem output_source (T D L : Nat) :
    output (T,D,L)=encode (rationalConstants T D L) := by
  rw [rational_eq]
  simp only [output,terms,denoms,emit,encode,unitWord_eq,naturalWord_eq]

theorem source_total (T D L : Nat) : total work (T,D,L)=7 := rfl

theorem source_metric_le {T D L w : Nat} (hT : T ≤ 2^w) (hD : D ≤ 2^w) (hL : L ≤ 2^w) :
    inputMetric ((T,D,L) : Input) ≤ 2^(w+2) := by
  have h := Nat.pow_le_pow_right (by decide : 0<2) (show w ≤ w+2 by omega)
  apply WordMetric.metric_le
  · exact WordMetric.prod (WordMetric.nat (hT.trans h))
      (WordMetric.prod (WordMetric.nat (hD.trans h)) (WordMetric.nat (hL.trans h)))
  · change 3 ≤ _
    rw [pow_add]
    have : 1 ≤ 2^w := Nat.pow_pos (by decide)
    omega

end BlockFlow.Impl.Level.ConstantsWords
