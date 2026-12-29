import Engine.Outcomes

/-! Specifications of mutable objects. An operation may choose any permitted
reply and successor together. Subsequent operations see that successor. -/
namespace Engine

structure Protocol (I O S : Type) where
  initial : S
  step : I → S → O → S → Prop

namespace Protocol
variable {I O A B C : Type}

def function (initial : A) (f : I → A → O × A) : Protocol I O A :=
  ⟨initial, fun i a o b => (o,b) = f i a⟩

/-- A specification may refer to the whole request history, newest first. -/
def history (answer : List I → O → Prop) : Protocol I O (List I) :=
  ⟨[],fun i xs y ys => answer (i::xs) y ∧ ys = i::xs⟩

inductive Trace (s : Protocol I O A) : A → List I → List O → Prop
  | nil (a) : Trace s a [] []
  | cons {a b i o is os} : s.step i a o b → Trace s b is os → Trace s a (i::is) (o::os)

def accepts (s : Protocol I O A) := s.Trace s.initial

/-- A client of the outer protocol never observes the representation witness. -/
def Refines (p : Protocol I O A) (s : Protocol I O B) : Prop :=
  ∃ rep : A → B → Prop, rep p.initial s.initial ∧
    ∀ i a b o a', rep a b → p.step i a o a' → ∃ b', s.step i b o b' ∧ rep a' b'

variable {p : Protocol I O A} {s : Protocol I O B} {t : Protocol I O C}

theorem Refines.refl (p : Protocol I O A) : p.Refines p :=
  ⟨Eq,rfl,by rintro _ _ _ _ _ rfl h; exact ⟨_,h,rfl⟩⟩

theorem Refines.trans (left : p.Refines s) (right : s.Refines t) : p.Refines t := by
  obtain ⟨r,hr,move⟩ := left
  obtain ⟨q,hq,next⟩ := right
  refine ⟨fun a c => ∃ b, r a b ∧ q b c, ⟨_,hr,hq⟩, ?_⟩
  rintro i a c o a' ⟨b,hab,hbc⟩ h
  obtain ⟨b',step,hab'⟩ := move _ _ _ _ _ hab h
  obtain ⟨c',out,hbc'⟩ := next _ _ _ _ _ hbc step
  exact ⟨c',out,b',hab',hbc'⟩

theorem Refines.accepts (h : p.Refines s) {is : List I} {os : List O} :
    p.accepts is os → s.accepts is os := by
  obtain ⟨r,init,step⟩ := h
  suffices ∀ a b, r a b → p.Trace a is os → s.Trace b is os from this _ _ init
  intro a b related path
  induction path generalizing b with
  | nil => exact .nil _
  | cons move _ ih =>
    obtain ⟨_,ok,next⟩ := step _ _ _ _ _ related move
    exact .cons ok (ih _ next)

def pipe {J : Type} (left : Protocol I J A) (right : Protocol J O B) :
    Protocol I O (A × B) :=
  ⟨(left.initial,right.initial),fun i a o b =>
    ∃ j, left.step i a.1 j b.1 ∧ right.step j a.2 o b.2⟩

end Protocol

/-- An implementation may itself be a client of other components. -/
structure Object {Q : Type} (R : Q → Type) (I O A : Type) where
  initial : A
  update : I → A → Method R (O × A)

namespace Object
variable {Q K I J O A B C D : Type} {R : Q → Type} {T : K → Type}
    {p : Object R I O A} {s : Protocol I O B}

def behavior (p : Object R I O A) : Protocol I O A :=
  ⟨p.initial,fun i a o b => (p.update i a).Returns (o,b)⟩

def Realizes (p : Object R I O A) (s : Protocol I O B) := p.behavior.Refines s

theorem via (rep : A → B → Prop) (init : rep p.initial s.initial)
    (step : ∀ i a b, rep a b → (p.update i a).Ensures
      (fun r => ∃ b', s.step i b r.1 b' ∧ rep r.2 b')) : p.Realizes s :=
  ⟨rep,init,fun i a b o a' h move => (Method.ensures_iff _ _).mp (step i a b h) (o,a') move⟩

theorem summarize {answer : List I → O → Prop} (summary : List I → A)
    (init : p.initial = summary [])
    (step : ∀ i xs, (p.update i (summary xs)).Ensures
      (fun r => answer (i::xs) r.1 ∧ r.2 = summary (i::xs))) :
    p.Realizes (.history answer) := by
  apply via (fun a xs => a = summary xs) init
  rintro i _ xs rfl
  exact (step i xs).weaken fun _ h => ⟨_,⟨h.1,rfl⟩,h.2⟩

theorem Realizes.trans {t : Protocol I O C} (h : p.Realizes s) (sub : s.Refines t) :
    p.Realizes t := Protocol.Refines.trans h sub

def link (p : Object R I O A) (impl : Method.Reduction R T) : Object T I O A :=
  ⟨p.initial,fun i a => (p.update i a).link impl⟩

theorem Realizes.link (h : p.Realizes s) (impl : Method.Reduction R T) :
    (p.link impl).Realizes s := by
  apply Protocol.Refines.trans _ h
  refine ⟨Eq,rfl,?_⟩
  rintro i a _ o b rfl move
  exact ⟨b,Method.Returns.link move,rfl⟩

def pipe (p : Object R I J A) (q : Object R J O C) : Object R I O (A × C) where
  initial := (p.initial,q.initial)
  update i state := do
    let l ← p.update i state.1
    let r ← q.update l.1 state.2
    return (r.1,(l.2,r.2))

theorem Realizes.pipe {p : Object R I J A} {q : Object R J O C}
    {s : Protocol I J B} {t : Protocol J O D} (h : p.Realizes s) (g : q.Realizes t) :
    (p.pipe q).Realizes (s.pipe t) := by
  obtain ⟨r,hi,left⟩ := h
  obtain ⟨v,hj,right⟩ := g
  refine via (fun a b => r a.1 b.1 ∧ v a.2 b.2) ⟨hi,hj⟩ ?_
  intro i a b rep
  simp only [Object.pipe,Method.ensures_bind,Method.ensures_pure]
  apply (Method.ensures_iff _ _).mpr
  rintro ⟨j,a'⟩ ha
  obtain ⟨b',first,hr⟩ := left i _ _ j a' rep.1 ha
  apply (Method.ensures_iff _ _).mpr
  rintro ⟨o,c'⟩ hc
  obtain ⟨d',second,hv⟩ := right j _ _ o c' rep.2 hc
  exact ⟨(b',d'),⟨j,first,second⟩,hr,hv⟩

end Object
end Engine
