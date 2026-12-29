import Lean

/-! Mark implementation arguments explicitly. A theorem's other arguments
remain opaque to the lowering pass. -/
register_label_attr method_adapter
register_label_attr method_source
register_label_attr method_inline
register_label_attr method_rewrite

namespace Engine
/-- An adapter marks every closed term it wants normalized. -/
def exposeCode {A : Type} (a : A) : A := a
end Engine
