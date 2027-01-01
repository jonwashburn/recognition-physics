import RecognitionPhysics.Derivation.Foundation.OperatorCore.RecognitionOperator
import RecognitionPhysics.Derivation.Foundation.SpectralOperator

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace OperatorCore

noncomputable section

abbrev spectralOperator := RecognitionPhysics.Derivation.Foundation.RecognitionHamiltonian.spectralOperator
abbrev quarterTurnBeatWeight := RecognitionPhysics.Derivation.Foundation.RecognitionHamiltonian.quarterTurnBeatWeight
abbrev quarterTurnBeat := RecognitionPhysics.Derivation.Foundation.RecognitionHamiltonian.quarterTurnBeat
abbrev principalQuarterTurnPhase := RecognitionPhysics.Derivation.Foundation.RecognitionHamiltonian.principalQuarterTurnPhase
abbrev quarterTurnHamiltonianEigenvalue :=
  RecognitionPhysics.Derivation.Foundation.RecognitionHamiltonian.quarterTurnHamiltonianEigenvalue
abbrev quarterTurnHamiltonian := RecognitionPhysics.Derivation.Foundation.RecognitionHamiltonian.quarterTurnHamiltonian
abbrev quarterTurnHamiltonian_mode :=
  RecognitionPhysics.Derivation.Foundation.RecognitionHamiltonian.quarterTurnHamiltonian_mode
abbrev quarterTurnBeat_eq_shift_on_quarterTurnCore {f : Signal8} :=
  RecognitionPhysics.Derivation.Foundation.RecognitionHamiltonian.quarterTurnBeat_eq_shift_on_quarterTurnCore (f := f)
abbrev quarterTurnHamiltonian_mem_quarterTurnCore {f : Signal8} :=
  RecognitionPhysics.Derivation.Foundation.RecognitionHamiltonian.quarterTurnHamiltonian_mem_quarterTurnCore (f := f)

end

end OperatorCore
end Foundation
end RecognitionPhysics.Derivation
