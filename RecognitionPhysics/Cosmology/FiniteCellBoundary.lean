import Mathlib

namespace RecognitionPhysics
namespace Cosmology
namespace FiniteCellBoundary

structure PeriodicRing (n : Nat) where
  n_pos : 0 < n

structure OpenPatch (nx ny : Nat) where
  nx_pos : 0 < nx
  ny_pos : 0 < ny

structure BoundedVoxel (nx ny nz : Nat) where
  nx_pos : 0 < nx
  ny_pos : 0 < ny
  nz_pos : 0 < nz

theorem periodic_ring_n_pos {n : Nat} (c : PeriodicRing n) : 0 < n := c.n_pos

end FiniteCellBoundary
end Cosmology
end RecognitionPhysics
