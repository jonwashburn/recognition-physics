import Mathlib

namespace RecognitionPhysics
namespace Foundation
namespace PreTemporalForcingOrder

inductive Stage where
  | distinction
  | recognitionInterface
  | singleValuedPredicate
  | symmetricComparison
  | compositionConsistency
  | rcl
  | jCost
  | arithmeticObject
  | timeTick
  | spacetime
  | lightCone
  | photonEM
  | embodiedObserver
  deriving DecidableEq, Repr

def rank : Stage → ℕ
  | .distinction => 0
  | .recognitionInterface => 1
  | .singleValuedPredicate => 2
  | .symmetricComparison => 3
  | .compositionConsistency => 4
  | .rcl => 5
  | .jCost => 6
  | .arithmeticObject => 7
  | .timeTick => 8
  | .spacetime => 9
  | .lightCone => 10
  | .photonEM => 11
  | .embodiedObserver => 12

def Before (a b : Stage) : Prop := rank a < rank b

instance (a b : Stage) : Decidable (Before a b) := Nat.decLt _ _

theorem distinction_first (s : Stage) (h : s ≠ Stage.distinction) :
    Before Stage.distinction s := by
  cases s <;> simp [Before, rank] at h ⊢

theorem recognition_before_predicate :
    Before Stage.recognitionInterface Stage.singleValuedPredicate := by
  decide

theorem predicate_before_symmetry :
    Before Stage.singleValuedPredicate Stage.symmetricComparison := by
  decide

theorem symmetry_before_composition :
    Before Stage.symmetricComparison Stage.compositionConsistency := by
  decide

theorem composition_before_rcl :
    Before Stage.compositionConsistency Stage.rcl := by
  decide

theorem rcl_before_jCost :
    Before Stage.rcl Stage.jCost := by
  decide

theorem jCost_before_arithmetic :
    Before Stage.jCost Stage.arithmeticObject := by
  decide

theorem arithmetic_before_time :
    Before Stage.arithmeticObject Stage.timeTick := by
  decide

theorem time_before_spacetime :
    Before Stage.timeTick Stage.spacetime := by
  decide

theorem spacetime_before_lightCone :
    Before Stage.spacetime Stage.lightCone := by
  decide

theorem lightCone_before_photonEM :
    Before Stage.lightCone Stage.photonEM := by
  decide

theorem photonEM_before_embodiedObserver :
    Before Stage.photonEM Stage.embodiedObserver := by
  decide

def RecognitionLight : Stage := Stage.recognitionInterface

def PhysicalLight : Stage := Stage.lightCone

theorem recognition_light_before_time :
    Before RecognitionLight Stage.timeTick := by
  decide

theorem recognition_light_before_spacetime :
    Before RecognitionLight Stage.spacetime := by
  decide

theorem recognition_light_before_physical_light :
    Before RecognitionLight PhysicalLight := by
  decide

theorem physical_light_after_spacetime :
    Before Stage.spacetime PhysicalLight := by
  decide

theorem physical_light_not_first :
    ¬∀ s : Stage, s ≠ PhysicalLight → Before PhysicalLight s := by
  intro h
  have hbad := h Stage.distinction (by decide)
  norm_num [Before, PhysicalLight, rank] at hbad

def PrimitiveObserver : Stage := Stage.recognitionInterface

def PhysicalObserver : Stage := Stage.embodiedObserver

theorem primitive_observer_before_time :
    Before PrimitiveObserver Stage.timeTick := by
  decide

theorem primitive_observer_before_physical_light :
    Before PrimitiveObserver PhysicalLight := by
  decide

theorem physical_observer_after_physical_light :
    Before PhysicalLight PhysicalObserver := by
  decide

structure PreTemporalOrderCert where
  recognition_light_pre_time : Before RecognitionLight Stage.timeTick
  recognition_light_pre_spacetime : Before RecognitionLight Stage.spacetime
  physical_light_post_spacetime : Before Stage.spacetime PhysicalLight
  light_cone_pre_photon : Before Stage.lightCone Stage.photonEM
  primitive_observer_pre_time : Before PrimitiveObserver Stage.timeTick
  physical_observer_post_light : Before PhysicalLight PhysicalObserver

def cert : PreTemporalOrderCert where
  recognition_light_pre_time := recognition_light_before_time
  recognition_light_pre_spacetime := recognition_light_before_spacetime
  physical_light_post_spacetime := physical_light_after_spacetime
  light_cone_pre_photon := lightCone_before_photonEM
  primitive_observer_pre_time := primitive_observer_before_time
  physical_observer_post_light := physical_observer_after_physical_light

theorem cert_inhabited : Nonempty PreTemporalOrderCert := ⟨cert⟩

end PreTemporalForcingOrder
end Foundation
end RecognitionPhysics
