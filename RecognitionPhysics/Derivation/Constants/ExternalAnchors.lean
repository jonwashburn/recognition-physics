import Mathlib

/-!
# Input values for comparisons

This table specifies the decimal inputs and uncertainties used in
comparisons. Lean treats each decimal literally. The positivity proofs
concern those entries and do not establish measurement accuracy.
-/

namespace RecognitionPhysics.Derivation
namespace Constants
namespace ExternalAnchors

abbrev ExternalAnchorMarker := Unit

section CODATAFundamental

@[simp]
noncomputable def c_SI : ℝ := 299792458

@[simp]
noncomputable def hbar_SI : ℝ := 1.054571817e-34

@[simp]
noncomputable def h_SI : ℝ := 6.62607015e-34

@[simp]
noncomputable def e_SI : ℝ := 1.602176634e-19

@[simp]
noncomputable def kB_SI : ℝ := 1.380649e-23

@[simp]
noncomputable def NA_SI : ℝ := 6.02214076e23

@[simp]
noncomputable def G_SI : ℝ := 6.67430e-11

noncomputable def G_SI_uncertainty : ℝ := 0.00015e-11

end CODATAFundamental

section FineStructure

@[simp]
noncomputable def alpha_CODATA : ℝ := 7.2973525643e-3

noncomputable def alpha_CODATA_uncertainty : ℝ := 0.0000000011e-3

@[simp]
noncomputable def alpha_inv_CODATA : ℝ := 137.035999177

noncomputable def alpha_inv_CODATA_uncertainty : ℝ := 0.000000021

structure AlphaInvBounds where
  lower : ℝ := 137.035999114
  upper : ℝ := 137.035999240
  codata_year : Nat := 2022

def alpha_inv_bounds : AlphaInvBounds := {}

end FineStructure

section MassRatios

@[simp]
noncomputable def electron_mass_kg : ℝ := 9.1093837139e-31

@[simp]
noncomputable def electron_mass_MeV : ℝ := 0.51099895069

@[simp]
noncomputable def muon_mass_MeV : ℝ := 105.6583755

@[simp]
noncomputable def proton_mass_MeV : ℝ := 938.27208943

@[simp]
noncomputable def electron_muon_ratio_CODATA : ℝ := 4.83633169e-3

noncomputable def electron_muon_ratio_uncertainty : ℝ := 0.00000011e-3

@[simp]
noncomputable def proton_electron_ratio_CODATA : ℝ := 1836.15267343

noncomputable def proton_electron_ratio_uncertainty : ℝ := 0.00000011

structure MassRatioBounds where
  electron_muon_lower : ℝ := 4.83633136e-3
  electron_muon_upper : ℝ := 4.83633202e-3
  proton_electron_lower : ℝ := 1836.15267310
  proton_electron_upper : ℝ := 1836.15267376
  codata_year : Nat := 2022

def mass_ratio_bounds : MassRatioBounds := {}

end MassRatios

structure EmpiricalAnchors where

  alpha_inv : ℝ := alpha_inv_CODATA
  alpha_inv_sigma : ℝ := alpha_inv_CODATA_uncertainty

  electron_muon : ℝ := electron_muon_ratio_CODATA
  electron_muon_sigma : ℝ := electron_muon_ratio_uncertainty

  proton_electron : ℝ := proton_electron_ratio_CODATA
  proton_electron_sigma : ℝ := proton_electron_ratio_uncertainty

  codata_year : Nat := 2022

noncomputable def empiricalAnchors : EmpiricalAnchors := {}

def withinSigma (predicted empirical sigma : ℝ) (n : ℝ) : Prop :=
  |predicted - empirical| ≤ n * sigma

def within3Sigma (predicted empirical sigma : ℝ) : Prop :=
  withinSigma predicted empirical sigma 3

lemma c_SI_pos : 0 < c_SI := by norm_num [c_SI]
lemma hbar_SI_pos : 0 < hbar_SI := by norm_num [hbar_SI]
lemma G_SI_pos : 0 < G_SI := by norm_num [G_SI]
lemma alpha_inv_CODATA_pos : 0 < alpha_inv_CODATA := by norm_num [alpha_inv_CODATA]
lemma electron_mass_MeV_pos : 0 < electron_mass_MeV := by norm_num [electron_mass_MeV]
lemma muon_mass_MeV_pos : 0 < muon_mass_MeV := by norm_num [muon_mass_MeV]
lemma proton_mass_MeV_pos : 0 < proton_mass_MeV := by norm_num [proton_mass_MeV]

end ExternalAnchors
end Constants
end RecognitionPhysics.Derivation
