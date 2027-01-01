import RecognitionPhysics.Derivation.Foundation.SingularPrism
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequence

namespace RecognitionPhysics.Derivation
namespace Foundation
namespace SingularPair

open CategoryTheory Category Limits AlgebraicTopology Simplicial Opposite
open SingularPrism

variable {A X : TopCat.{0}}

lemma toSSet_map_app_injective (f : A ⟶ X) (hf : Function.Injective f.hom) (n : ℕ) :
    Function.Injective ((TopCat.toSSet.map f).app (op ⦋n⦌)) := by
  intro a b hab
  have h1 : f.hom.comp (A.toSSetObjEquiv (op ⦋n⦌) a) =
      f.hom.comp (A.toSSetObjEquiv (op ⦋n⦌) b) := by
    rw [← toSSetObjEquiv_map f a, ← toSSetObjEquiv_map f b, hab]
  have h2 : A.toSSetObjEquiv (op ⦋n⦌) a = A.toSSetObjEquiv (op ⦋n⦌) b := by
    ext t
    apply hf
    simpa only [ContinuousMap.comp_apply] using ContinuousMap.congr_fun h1 t
  exact (A.toSSetObjEquiv (op ⦋n⦌)).injective h2

open Classical in

noncomputable def genRetract (f : A ⟶ X) (n : ℕ) : Cgrp X n ⟶ Cgrp A n :=
  Sigma.desc fun x =>
    if hx : ∃ a : Idx A n, (TopCat.toSSet.map f).app (op ⦋n⦌) a = x then
      gen A n hx.choose
    else 0

lemma gen_comp_genRetract (f : A ⟶ X) (hf : Function.Injective f.hom) (n : ℕ)
    (a : Idx A n) :
    gen X n ((TopCat.toSSet.map f).app (op ⦋n⦌) a) ≫ genRetract f n = gen A n a := by
  unfold genRetract
  rw [Sigma.ι_desc]
  have hx : ∃ a' : Idx A n, (TopCat.toSSet.map f).app (op ⦋n⦌) a' =
      (TopCat.toSSet.map f).app (op ⦋n⦌) a := ⟨a, rfl⟩
  rw [dif_pos hx]
  exact congrArg (gen A n) (toSSet_map_app_injective f hf n hx.choose_spec)

lemma chainMap_comp_genRetract (f : A ⟶ X) (hf : Function.Injective f.hom) (n : ℕ) :
    chainMap f n ≫ genRetract f n = 𝟙 (Cgrp A n) := by
  apply Sigma.hom_ext
  intro a
  rw [comp_id, ← assoc, gen_map f n a]
  exact gen_comp_genRetract f hf n a

lemma chainMap_mono (f : A ⟶ X) (hf : Function.Injective f.hom) (n : ℕ) :
    Mono (chainMap f n) :=
  mono_of_mono_fac (chainMap_comp_genRetract f hf n)

lemma sChainMap_mono (f : A ⟶ X) (hf : Function.Injective f.hom) :
    Mono (sChainMap f) :=
  HomologicalComplex.mono_of_mono_f _ fun n => chainMap_mono f hf n

noncomputable def relSC (f : A ⟶ X) : ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  cokernel (sChainMap f)

noncomputable def relπ (f : A ⟶ X) : SC X ⟶ relSC f :=
  cokernel.π (sChainMap f)

noncomputable def pairSES (f : A ⟶ X) :
    ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  ShortComplex.mk (sChainMap f) (relπ f) (cokernel.condition _)

lemma pairSES_shortExact (f : A ⟶ X) (hf : Function.Injective f.hom) :
    (pairSES f).ShortExact where
  exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (sChainMap f))
  mono_f := sChainMap_mono f hf
  epi_g := by
    show Epi (cokernel.π (sChainMap f))
    infer_instance

lemma pairSES_degreewise_shortExact (f : A ⟶ X) (hf : Function.Injective f.hom)
    (n : ℕ) :
    ((pairSES f).map
      (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n)).ShortExact :=
  (pairSES_shortExact f hf).map_of_exact _

noncomputable def pairδ (f : A ⟶ X) (hf : Function.Injective f.hom) (n : ℕ) :
    (relSC f).homology (n + 1) ⟶ (SC A).homology n :=
  (pairSES_shortExact f hf).δ (n + 1) n (ComplexShape.down_mk _ _ rfl)

lemma pairδ_comp (f : A ⟶ X) (hf : Function.Injective f.hom) (n : ℕ) :
    pairδ f hf n ≫ HomologicalComplex.homologyMap (sChainMap f) n = 0 :=
  (pairSES_shortExact f hf).δ_comp (n + 1) n (ComplexShape.down_mk _ _ rfl)

lemma comp_pairδ (f : A ⟶ X) (hf : Function.Injective f.hom) (n : ℕ) :
    HomologicalComplex.homologyMap (relπ f) (n + 1) ≫ pairδ f hf n = 0 :=
  (pairSES_shortExact f hf).comp_δ (n + 1) n (ComplexShape.down_mk _ _ rfl)

lemma pair_homologyMap_comp_zero (f : A ⟶ X) (n : ℕ) :
    HomologicalComplex.homologyMap (sChainMap f) n ≫
      HomologicalComplex.homologyMap (relπ f) n = 0 := by
  rw [← HomologicalComplex.homologyMap_comp, relπ, cokernel.condition,
    HomologicalComplex.homologyMap_zero]

lemma pair_les_exact₁ (f : A ⟶ X) (hf : Function.Injective f.hom) (n : ℕ) :
    (ShortComplex.mk (pairδ f hf n)
      (HomologicalComplex.homologyMap (sChainMap f) n)
      (pairδ_comp f hf n)).Exact :=
  (pairSES_shortExact f hf).homology_exact₁ (n + 1) n (ComplexShape.down_mk _ _ rfl)

lemma pair_les_exact₂ (f : A ⟶ X) (hf : Function.Injective f.hom) (n : ℕ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap (sChainMap f) n)
      (HomologicalComplex.homologyMap (relπ f) n)
      (pair_homologyMap_comp_zero f n)).Exact :=
  (pairSES_shortExact f hf).homology_exact₂ n

lemma pair_les_exact₃ (f : A ⟶ X) (hf : Function.Injective f.hom) (n : ℕ) :
    (ShortComplex.mk (HomologicalComplex.homologyMap (relπ f) (n + 1))
      (pairδ f hf n)
      (comp_pairδ f hf n)).Exact :=
  (pairSES_shortExact f hf).homology_exact₃ (n + 1) n (ComplexShape.down_mk _ _ rfl)

noncomputable def subInc (X : TopCat.{0}) (S : Set X) : TopCat.of S ⟶ X :=
  TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩

lemma subInc_injective (X : TopCat.{0}) (S : Set X) :
    Function.Injective (subInc X S).hom :=
  fun _ _ h => Subtype.ext h

lemma subpair_shortExact (X : TopCat.{0}) (S : Set X) :
    (pairSES (subInc X S)).ShortExact :=
  pairSES_shortExact _ (subInc_injective X S)

lemma relSC_id_isZero (X : TopCat.{0}) : IsZero (relSC (𝟙 X)) := by
  have h : sChainMap (𝟙 X) = 𝟙 (SC X) := CategoryTheory.Functor.map_id _ _
  have : Epi (sChainMap (𝟙 X)) := by rw [h]; infer_instance
  exact isZero_cokernel_of_epi _

theorem relative_homology_id_isZero (X : TopCat.{0}) (n : ℕ) :
    IsZero ((relSC (𝟙 X)).homology n) :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
    (ComplexShape.down ℕ) n).map_isZero (relSC_id_isZero X)

end SingularPair
end Foundation
end RecognitionPhysics.Derivation
