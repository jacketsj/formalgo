import Applications.PortableMethod
import Engine.MethodCompiler

namespace PortableMethod
open Engine
def product {V : Type} [Mul V] : Provider (Product (V := V)) Unit :=
  .stateless fun q => .event 1 ⟨q.1 * q.2, rfl⟩

compile_method integers from (correct (V := ℤ)) using product
compile_method reals from (correct (V := ℝ)) using product

end PortableMethod
