import Mathlib.Data.Fintype.Basic

namespace RecognitionPhysics
namespace Holography
namespace CellGluedPair

abbrev CellPairCfg := Fin 4096

def vbit (c : CellPairCfg) (i : Fin 12) : Bool := Nat.testBit c.val i.val

def closedOn (c : CellPairCfg) (i j k l : Fin 12) : Bool :=
  ! (vbit c i ^^ vbit c j ^^ vbit c k ^^ vbit c l)

def faceRecord (c : CellPairCfg) : List Bool :=
  [ closedOn c 0 1 2 3
  , closedOn c 8 9 10 11
  , closedOn c 0 2 4 6
  , closedOn c 1 3 5 7
  , closedOn c 0 1 4 5
  , closedOn c 2 3 6 7
  , closedOn c 4 6 8 10
  , closedOn c 5 7 9 11
  , closedOn c 4 5 8 9
  , closedOn c 6 7 10 11 ]

def seamClosed (c : CellPairCfg) : Bool := closedOn c 4 5 6 7

private theorem seam_identity :
    ∀ a b c d e f g h : Bool,
      (!(e ^^ f ^^ g ^^ h)) =
        ((!(a ^^ b ^^ c ^^ d)) ^^ (!(a ^^ c ^^ e ^^ g)) ^^ (!(b ^^ d ^^ f ^^ h))) := by
  decide +kernel

/-- The first four vertices occur twice in the three readings and cancel. -/
theorem seam_readable :
    ∀ c : CellPairCfg,
      seamClosed c = (closedOn c 0 1 2 3 ^^ closedOn c 0 2 4 6 ^^ closedOn c 1 3 5 7) := by
  intro c
  exact seam_identity (vbit c 0) (vbit c 1) (vbit c 2) (vbit c 3)
    (vbit c 4) (vbit c 5) (vbit c 6) (vbit c 7)

def readSeam : List Bool → Bool
  | a :: _ :: b :: d :: _ => a ^^ b ^^ d
  | _ => false

theorem readSeam_faceRecord (c : CellPairCfg) :
    readSeam (faceRecord c) = seamClosed c := (seam_readable c).symm

theorem seam_determined {c d : CellPairCfg} (h : faceRecord c = faceRecord d) :
    seamClosed c = seamClosed d := by
  rw [← readSeam_faceRecord c, h, readSeam_faceRecord]

end CellGluedPair
end Holography
end RecognitionPhysics
