import MachineKit.RealExpanded.Publish
import Engine.Library.NaturalIncidenceEndpoint
import Engine.Library.IndexedSortCSR
import Engine.Library.FamilyTranspose
import Engine.Library.SegmentTranspose

/-!
# Reuse the installed sparse structural regions on real RAM

The existing word-compiled endpoint incidence, stable indexed sort,
family transpose and segment transpose already contain portable
certificates. Recover those exact programs and instantiate the
expanded real region theorem. Every region retains arbitrary real
payloads at the caller's dynamic base and charges its actual
structural execution plus the logarithmic natural-quotient work.
-/

namespace Engine.Library.NaturalIncidence.Endpoint
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
expose_portable native from compiled

publish_real_region realRegion_spec from native.certificate
end Engine.Library.NaturalIncidence.Endpoint

namespace Engine.Library.IndexedSortCSR
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
expose_portable native from compiled

publish_real_region realRegion_spec from native.certificate
end Engine.Library.IndexedSortCSR

namespace Engine.Library.FamilyTranspose
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
expose_portable native from compiled

publish_real_region realRegion_spec from native.certificate
end Engine.Library.FamilyTranspose

namespace Engine.Library.SegmentTranspose
set_option maxHeartbeats 10000000 in
set_option maxRecDepth 8192 in
expose_portable native from compiled

publish_real_region realRegion_spec from native.certificate
end Engine.Library.SegmentTranspose
