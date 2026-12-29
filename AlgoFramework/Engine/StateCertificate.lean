import Engine.RuleSound
import Engine.AccessView
import Engine.Stream

/-! Reuse the checked stateful lowerings with different machine targets. -/
namespace Engine.Access
open MachineKit.Portable

theorem Tree.certificate (t : Tree) :
    Certificate (driver (t.emit 0)) (spec t.request) MachineKit.length :=
  Access.certificate t.implements

theorem Tree.certificateAs (f : Request) (t : Tree) (h : t.request = f) :
    Certificate (driver (t.emit 0)) (spec f) MachineKit.length := by
  subst f
  exact t.certificate

namespace View

theorem certificate (t : Tree) :
    Certificate (driver (t.emit 0)) (spec (request t)) MachineKit.length :=
  t.certificate.refine (refines t)

end View

namespace Traversal

theorem certificateAs (p : Traversal) (b t e : Tree) (ok : algorithm b t e = p) :
    Certificate (driver (code b t e)) p.spec p.budget := by
  subst p
  exact (metered b t e).certificate (algorithm b t e).count_le

theorem certificateLinear (p : Traversal) (b t e : Tree) (ok : algorithm b t e = p)
    (h : p.Linear) : Certificate (driver (code b t e)) h.spec MachineKit.length :=
  (certificateAs p b t e ok).bound h

theorem certificateInferred (p : Traversal) (b t e : Tree) (ok : algorithm b t e = p)
    (h : (algorithm b t e).Linear) :
    Certificate (driver (code b t e)) p.spec MachineKit.length := by
  subst p
  exact certificateLinear _ b t e rfl h

end Traversal

namespace Offline

theorem certificate (f : Request) (b t e : Tree) (hb : b.request = beginRequest)
    (ht : t.request = f) (he : e.request = endRequest) :
    Certificate (driver (Traversal.code b t e)) (spec f) MachineKit.length := by
  subst f
  have ok : Traversal.algorithm b t e = program t.request := by
    simp only [Traversal.algorithm, program, hb, he]
  exact (Traversal.certificateLinear _ b t e ok (linear t)).refine (correct t.request)

end Offline
end Engine.Access

namespace Engine
open Access MachineKit.Portable

theorem ruleCertificate (f : Rule) (t : Tree) (h : interpret t = f) :
    Certificate (driver (t.emit 0)) (Rule.spec f) MachineKit.length := by
  subst f
  exact t.certificate.refine (ruleRefines t)

theorem sweepCertificate (f : Sweep) (b t e : Tree) (hb : b.request = Offline.beginRequest)
    (ht : (fun i s => interpret t i 0 s) = f) (he : e.request = Offline.endRequest) :
    Certificate (driver (Traversal.code b t e)) (Sweep.spec f) MachineKit.length := by
  subst f
  exact (Offline.certificate t.request b t e hb rfl he).refine (sweepRefines t)

theorem streamCertificate {S : Type} [Fields S] (f : Transition S) (t : Tree)
    (h : interpret t = pack f) :
    Certificate (driver (t.emit 0)) (stream f) MachineKit.length :=
  (ruleCertificate _ t h).refine (pack_correct f)

end Engine
