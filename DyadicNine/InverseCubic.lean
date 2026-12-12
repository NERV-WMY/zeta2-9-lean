module

public import DyadicNine.InverseBound
public import DyadicNine.CubicLattice
public import DyadicNine.PolynomialOrders
public import DyadicNine.TraceRoots
public import DyadicNine.TracePolynomials
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The inverse Laurent part is a cubic element of bounded upper exponent.
The first embedding detects equality once all low coefficients agree.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

open LevelTwo LaurentSign Ramanujan Differential Polynomial NewtonTrace FiniteTrace
local notation "L" => LaurentSeries ℚ
local notation "ξ" => AdjoinRoot.root (CubicCover.cover J)
local notation "ι" => algebraMap base E
attribute [local instance] diffL diffK diffKL diffE diffKE
local instance charE : CharZero E := charZero_of_injective_algebraMap (algebraMap base E).injective
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

theorem upper_root_deriv : Upper ξ 3 ξ′ := by
  have one := (Upper.one ξ).mono lattice_root_ne (show 0 ≤ 1 by decide)
  have h (n : ℕ) : Upper ξ 1 ((n:E)*ξ) := (Upper.nat ξ n).mul (Upper.self ξ)
  rw [delta_root]
  exact ((one.add (h 256)).mul ((h 512).sub one)).mul (one.add (h 64))

theorem upper_coord : Upper ξ 2 (ι J) := by
  refine ⟨(X+256)^3, ?_⟩
  rw [map_pow, map_add, aeval_X, map_ofNat]
  have hn := lattice_root_ne
  apply mul_right_cancel₀ hn
  rw [← lattice_cover]
  field_simp

theorem upper_invRoot : Upper ξ 0 (invRoot ξ) := by
  have h := Upper.rat ξ ((256:ℚ)⁻¹)
  rw [map_inv₀, map_ofNat] at h
  rw [invRoot, mul_inv_rev]
  exact (Upper.inverse ξ).mul h

theorem upper_piece (b : ℕ → ℚ) (N : ℕ) : Upper ξ 8 (piece b N (ι J) (invRoot ξ)) := by
  have hp : Upper ξ 2 (1728:E) :=
    (Upper.nat ξ 1728).mono lattice_root_ne (by decide)
  have ht := (upper_coord.mul (upper_coord.sub hp)).pow 2
  refine ht.mul (n := 0) ?_
  apply Upper.sum
  intro i _
  rw [BinaryTrace.term]
  apply (Upper.rat ξ _).mul_left
  simpa only [zero_mul, add_zero] using
    (((Upper.one ξ).add upper_invRoot).pow 2).mul (upper_invRoot.pow i)

def invColumn (b : ℕ → ℚ) (N i k : ℕ) : E :=
  (ι J)^k * (fun w : E => w′)^[i] (piece b N (ι J) (invRoot ξ))

theorem upper_invColumn (b : ℕ → ℚ) (N d : ℕ) (i : Fin 9) (k : Fin d) :
    Upper ξ (2*(d+12)) (invColumn b N i.val k.val) := by
  have h := (upper_coord.pow k.val).mul
    ((upper_piece b N).iterate lattice_root_ne upper_root_deriv i.val)
  exact h.mono lattice_root_ne (by omega)

theorem upper_algebraic (d : ℕ) (a : Fin 3) (k : Fin (d+12)) :
    Upper ξ (2*(d+12)) ((ι J)^k.val * ξ^a.val) :=
  ((upper_coord.pow k.val).mul ((Upper.self ξ).pow a.val)).mono lattice_root_ne (by omega)

theorem upper_rigid {n : ℕ} {e : E} (hu : Upper ξ n e)
    (hl : AtLeast (2*(n:ℤ)+1) (σ₀ e)) : e = 0 := by
  let : Algebra E L := σ₀.toRingHom.toAlgebra
  have ho : ExactOrder (-2) (algebraMap E L ξ⁻¹) := by
    change ExactOrder (-2) (σ₀ ξ⁻¹)
    rw [map_inv₀, root₀]
    exact ord_x₀.inv
  obtain ⟨p, rfl⟩ := hu
  by_cases hp : p = 0
  · rw [hp, map_zero, mul_zero]
  have h := poly_order ho hp
  change ExactOrder _ (σ₀ (aeval ξ⁻¹ p)) at h
  rw [map_mul, map_pow, root₀] at hl
  have := ((ord_x₀.pow n).mul h).upper hl
  omega

#print axioms upper_root_deriv
#print axioms upper_coord
#print axioms upper_invRoot
#print axioms upper_piece
#print axioms upper_invColumn
#print axioms upper_algebraic
#print axioms upper_rigid

end DyadicNine.DoubleParameter
end
