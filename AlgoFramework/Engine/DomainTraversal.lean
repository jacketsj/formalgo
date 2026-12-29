import Engine.Domain
import Engine.RecodeTraversal

/-! Domain views recode traversals by recoding the local step. A changed
item type uses the list domain induced by its element encoding. A list
whose elements keep their representation stays literally unchanged. -/
namespace Engine.Kernel.Recode
variable {S T A B X Y : Type}

/-- Recode a fold's state and items through their respective domains. -/
theorem viaFold (s : Domain S T) (a : Domain A X) (f : S → A → S) :
    Recode (fun x => (a.list.encode x.1, s.encode x.2))
      (fun y => (a.list.encode y.1, s.encode y.2))
      (Kernel.fold f) (Kernel.fold (fun t x => s.encode (f (s.decode t) (a.decode x)))) :=
  fold s.encode a.encode f _ (by intro u x; simp only [s.left, a.left])

/-- Retain the original item list when only the fold state changes. -/
theorem viaFoldState (s : Domain S T) (f : S → A → S) :
    Recode (fun x => (x.1, s.encode x.2)) (fun y => (y.1, s.encode y.2))
      (Kernel.fold f) (Kernel.fold (fun t x => s.encode (f (s.decode t) x))) :=
  fold_state s.encode f _ (by intro u x; simp only [s.left])

/-- Recode the state, source elements and result elements of a scan. -/
theorem viaScan (s : Domain S T) (a : Domain A X) (b : Domain B Y) (f : S → A → S × B) :
    Recode (fun x => (a.list.encode x.1, s.encode x.2))
      (fun y => (b.list.encode y.1, s.encode y.2))
      (Kernel.scan f) (Kernel.scan (fun t x => (s.encode (f (s.decode t) (a.decode x)).1,
        b.encode (f (s.decode t) (a.decode x)).2))) :=
  scan s.encode a.encode b.encode f _ (by intro u x; simp only [s.left, a.left])

theorem viaScanState (s : Domain S T) (f : S → A → S × B) :
    Recode (fun x => (x.1, s.encode x.2)) (fun y => (y.1, s.encode y.2))
      (Kernel.scan f)
      (Kernel.scan (fun t x => (s.encode (f (s.decode t) x).1, (f (s.decode t) x).2))) :=
  scan_state s.encode f _ (by intro u x; simp only [s.left])

theorem viaScanInput (s : Domain S T) (a : Domain A X) (f : S → A → S × B) :
    Recode (fun x => (a.list.encode x.1, s.encode x.2)) (fun y => (y.1, s.encode y.2))
      (Kernel.scan f) (Kernel.scan (fun t x => (s.encode (f (s.decode t) (a.decode x)).1,
        (f (s.decode t) (a.decode x)).2))) := by
  simpa only [Domain.list, List.map_id] using scan s.encode a.encode (id : B → B) f
    (fun t x => (s.encode (f (s.decode t) (a.decode x)).1, (f (s.decode t) (a.decode x)).2))
    (by intro u x; simp only [s.left, a.left, id_eq])

theorem viaScanOutput (s : Domain S T) (b : Domain B Y) (f : S → A → S × B) :
    Recode (fun x => (x.1, s.encode x.2)) (fun y => (b.list.encode y.1, s.encode y.2))
      (Kernel.scan f) (Kernel.scan (fun t x => (s.encode (f (s.decode t) x).1,
        b.encode (f (s.decode t) x).2))) := by
  simpa only [Domain.list, List.map_id] using scan s.encode (id : A → A) b.encode f
    (fun t x => (s.encode (f (s.decode t) x).1, b.encode (f (s.decode t) x).2))
    (by intro u x; simp only [s.left, id_eq])

/-- Recode a request-response conversation using the local call recoding. -/
theorem viaBatch (s : Domain S T) (a : Domain A X) (b : Domain B Y)
    {p : Kernel (S × A) (S × B)} {q : Kernel (T × X) (T × Y)}
    (h : Recode (s.prod a).encode (s.prod b).encode p q) :
    Recode (fun x => (a.list.encode x.1, s.encode x.2))
      (fun y => (b.list.encode y.1, s.encode y.2)) p.batch q.batch :=
  batch s.encode a.encode b.encode h

theorem viaBatchState (s : Domain S T) {p : Kernel (S × A) (S × B)} {q : Kernel (T × A) (T × B)}
    (h : Recode (fun x => (s.encode x.1, x.2)) (fun y => (s.encode y.1, y.2)) p q) :
    Recode (fun x => (x.1, s.encode x.2)) (fun y => (y.1, s.encode y.2)) p.batch q.batch :=
  batch_state s.encode h

theorem viaBatchInput (s : Domain S T) (a : Domain A X)
    {p : Kernel (S × A) (S × B)} {q : Kernel (T × X) (T × B)}
    (h : Recode (s.prod a).encode (fun y => (s.encode y.1, y.2)) p q) :
    Recode (fun x => (a.list.encode x.1, s.encode x.2))
      (fun y => (y.1, s.encode y.2)) p.batch q.batch := by
  simpa only [Domain.list, List.map_id] using batch s.encode a.encode (id : B → B) h

theorem viaBatchOutput (s : Domain S T) (b : Domain B Y)
    {p : Kernel (S × A) (S × B)} {q : Kernel (T × A) (T × Y)}
    (h : Recode (fun x => (s.encode x.1, x.2)) (s.prod b).encode p q) :
    Recode (fun x => (x.1, s.encode x.2))
      (fun y => (b.list.encode y.1, s.encode y.2)) p.batch q.batch := by
  simpa only [Domain.list, List.map_id] using batch s.encode (id : A → A) b.encode h

end Engine.Kernel.Recode
