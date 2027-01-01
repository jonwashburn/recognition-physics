import RecognitionPhysics.Derivation.Foundation.OperatorCore.ComplexStructureForcing
import RecognitionPhysics.Derivation.Foundation.RecognitionOperator

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace OperatorCore

noncomputable section

abbrev cyclic_shift := RecognitionPhysics.Spectral.cyclic_shift

abbrev neutralRegister := RecognitionPhysics.Derivation.Foundation.neutralRegister
abbrev quarterTurnCore := RecognitionPhysics.Derivation.Foundation.quarterTurnCore
abbrev StructuredSector := RecognitionPhysics.Derivation.Foundation.StructuredSector
abbrev quarterTurnModes := RecognitionPhysics.Derivation.Foundation.quarterTurnModes
abbrev quarterTurnSector := RecognitionPhysics.Derivation.Foundation.quarterTurnSector
abbrev RecognitionOperator := RecognitionPhysics.Derivation.Foundation.RecognitionOperator
abbrev shiftLinear := RecognitionPhysics.Derivation.Foundation.shiftLinear
abbrev sectorProject := RecognitionPhysics.Derivation.Foundation.sectorProject
abbrev recognitionUpdate := RecognitionPhysics.Derivation.Foundation.recognitionUpdate
abbrev cyclicShiftIter := RecognitionPhysics.Derivation.Foundation.cyclicShiftIter

abbrev quarterTurnCore_le_neutralRegister := RecognitionPhysics.Derivation.Foundation.quarterTurnCore_le_neutralRegister
abbrev shift_mem_quarterTurnCore {f : Signal8} :=
  RecognitionPhysics.Derivation.Foundation.shift_mem_quarterTurnCore (f := f)
abbrev shift_four_eq_neg_on_quarterTurnCore {f : Signal8} :=
  RecognitionPhysics.Derivation.Foundation.shift_four_eq_neg_on_quarterTurnCore (f := f)
abbrev twoBeat_square_eq_neg_on_quarterTurnCore {f : Signal8} :=
  RecognitionPhysics.Derivation.Foundation.twoBeat_square_eq_neg_on_quarterTurnCore (f := f)
abbrev sectorProject_eq_id_on_quarterTurnCore :=
  RecognitionPhysics.Derivation.Foundation.sectorProject_eq_id_on_quarterTurnCore
abbrev recognitionUpdate_eq_shift_on_quarterTurnCore :=
  RecognitionPhysics.Derivation.Foundation.recognitionUpdate_eq_shift_on_quarterTurnCore
abbrev evolve_eq_shift_on_quarterTurnCore :=
  RecognitionPhysics.Derivation.Foundation.RecognitionOperator.evolve_eq_shift_on_quarterTurnCore

end

end OperatorCore
end Foundation
end RecognitionPhysics.Derivation
