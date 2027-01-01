import Mathlib
import RecognitionPhysics.Derivation.Foundation.PhiForcingDerived
import RecognitionPhysics.Derivation.Foundation.PhiForcing

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace HierarchyMinimality

open PhiForcingDerived
open PhiForcing

structure MinimalHierarchy where
  scales : GeometricScaleSequence
  minimalClosure : scales.isClosed

theorem hierarchy_forces_golden_equation (H : MinimalHierarchy) :
    H.scales.ratio ^ 2 = H.scales.ratio + 1 :=
  closure_forces_golden_equation H.scales H.minimalClosure

theorem hierarchy_forces_phi (H : MinimalHierarchy) :
    H.scales.ratio = φ :=
  closed_ratio_is_phi H.scales H.minimalClosure

end HierarchyMinimality
end Foundation
end RecognitionPhysics.Derivation
