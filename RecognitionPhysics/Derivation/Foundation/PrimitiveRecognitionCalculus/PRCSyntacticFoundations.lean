import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.PRCSyntacticArithmeticQ
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.PRCSyntacticZF
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.PRCSyntacticSTLC
import RecognitionPhysics.Derivation.Foundation.PrimitiveRecognitionCalculus.PRCSyntacticHOL

/-!
# Distinct terms in four calculi

The rules of each calculus are those of the corresponding imported
module. The non-derivability and separation results concern the
displayed pairs in these specific calculi.
-/

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace PrimitiveRecognitionCalculus
namespace SyntacticFoundations

theorem four_syntactic_foundations_realize_delta :
    Nonempty (PRCEmbeddingInto SyntacticArithmeticQ.qSyntacticSystem)
      ∧ Nonempty (PRCEmbeddingInto SyntacticZFParse.zfSyntacticSystem)
      ∧ Nonempty (PRCEmbeddingInto SyntacticSTLC.stlcSystem)
      ∧ Nonempty (PRCEmbeddingInto SyntacticHOL.holSystem) :=
  ⟨SyntacticArithmeticQ.qSyntacticSystem_embeds_delta,
    SyntacticZFParse.zfSyntacticSystem_embeds_delta,
    SyntacticSTLC.stlcSystem_embeds_delta,
    SyntacticHOL.holSystem_embeds_delta⟩

theorem four_syntactic_foundations_not_degenerate :
    ¬ DistinctionDichotomy.Degenerate SyntacticArithmeticQ.qSyntacticSystem
      ∧ ¬ DistinctionDichotomy.Degenerate SyntacticZFParse.zfSyntacticSystem
      ∧ ¬ DistinctionDichotomy.Degenerate SyntacticSTLC.stlcSystem
      ∧ ¬ DistinctionDichotomy.Degenerate SyntacticHOL.holSystem :=
  ⟨SyntacticArithmeticQ.qSyntacticSystem_not_degenerate,
    SyntacticZFParse.zfSyntacticSystem_not_degenerate,
    SyntacticSTLC.stlcSystem_not_degenerate,
    SyntacticHOL.holSystem_not_degenerate⟩

theorem four_foundations_derive_distinction :
    Nonempty (SyntacticArithmeticQ.QDeriv (.neg (.eq (.succ .zero) .zero)))
      ∧ Nonempty (SyntacticZFParse.ZFDeriv [] (.neg (.eq .const_e .const_s)))
      ∧ (SyntacticSTLC.Conv SyntacticSTLC.Tm.tt SyntacticSTLC.Tm.ff → False)
      ∧ Nonempty (SyntacticHOL.HOLThm
          (SyntacticHOL.HOLTerm.not
            (SyntacticHOL.HOLTerm.eq SyntacticHOL.HOLTerm.trueC SyntacticHOL.HOLTerm.falseC))) :=
  ⟨⟨SyntacticArithmeticQ.deriv_one_ne_zero⟩,
    ⟨SyntacticZFParse.deriv_e_ne_s⟩,
    SyntacticSTLC.tt_ff_not_conv,
    ⟨SyntacticHOL.deriv_T_ne_F⟩⟩

theorem four_foundations_non_vacuous :
    (SyntacticArithmeticQ.QDeriv (.eq (.succ .zero) .zero) → False)
      ∧ (SyntacticZFParse.ZFDeriv [] (.eq .const_e .const_s) → False)
      ∧ (SyntacticSTLC.evalNF SyntacticSTLC.Tm.tt ≠ SyntacticSTLC.evalNF SyntacticSTLC.Tm.ff)
      ∧ (SyntacticHOL.HOLThm
          (SyntacticHOL.HOLTerm.eq SyntacticHOL.HOLTerm.trueC SyntacticHOL.HOLTerm.falseC) → False) :=
  ⟨SyntacticArithmeticQ.qderiv_no_eq_one_zero,
    SyntacticZFParse.zfderiv_no_eq,
    SyntacticSTLC.model_separates,
    SyntacticHOL.holderiv_no_eq⟩

theorem syntactic_corpus_capstone :
    (Nonempty (SyntacticArithmeticQ.QDeriv (.neg (.eq (.succ .zero) .zero)))
        ∧ Nonempty (SyntacticZFParse.ZFDeriv [] (.neg (.eq .const_e .const_s)))
        ∧ (SyntacticSTLC.Conv SyntacticSTLC.Tm.tt SyntacticSTLC.Tm.ff → False)
        ∧ Nonempty (SyntacticHOL.HOLThm
            (SyntacticHOL.HOLTerm.not
              (SyntacticHOL.HOLTerm.eq SyntacticHOL.HOLTerm.trueC SyntacticHOL.HOLTerm.falseC))))
      ∧ (Nonempty (PRCEmbeddingInto SyntacticArithmeticQ.qSyntacticSystem)
          ∧ Nonempty (PRCEmbeddingInto SyntacticZFParse.zfSyntacticSystem)
          ∧ Nonempty (PRCEmbeddingInto SyntacticSTLC.stlcSystem)
          ∧ Nonempty (PRCEmbeddingInto SyntacticHOL.holSystem))
      ∧ (¬ DistinctionDichotomy.Degenerate SyntacticArithmeticQ.qSyntacticSystem
          ∧ ¬ DistinctionDichotomy.Degenerate SyntacticZFParse.zfSyntacticSystem
          ∧ ¬ DistinctionDichotomy.Degenerate SyntacticSTLC.stlcSystem
          ∧ ¬ DistinctionDichotomy.Degenerate SyntacticHOL.holSystem) :=
  ⟨four_foundations_derive_distinction,
    four_syntactic_foundations_realize_delta,
    four_syntactic_foundations_not_degenerate⟩

end SyntacticFoundations
end PrimitiveRecognitionCalculus
end Foundation
end RecognitionPhysics.Derivation
