module

public import DyadicNine.ConcreteCyclicity
public import DyadicNine.JetOrbit
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.NormNum

/-!
The extra row for the finite-window argument observes the cubic
component through the plus embedding. The top logarithmic row controls
its inhomogeneous term.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

open LevelTwo LaurentSign Polynomial Differential JetConnection
local notation "L" => LaurentSeries ℚ
attribute [local instance] LevelTwo.charL diffL diffK diffKL diffE diffKE
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def extra : V →ₗ[base] L := σ₁.toLinearMap.comp (LinearMap.fst base E (degreeLT base 9))

def factor : L := (dbl Ramanujan.Q*dbl Ramanujan.R - Ramanujan.Q*Ramanujan.R)/264

def plusRhs : L := (LevelTwo.residual - factor/512)/2

theorem factor_nine (s : ℚ) : Θ^[9] (shift s) = factor/512 := by
  change half^[9] (shift s) = _
  rw [iterate_half, shift_nine, show (2:L)^9 = 512 by norm_num]
  rfl

theorem plus_image :
    σ₁ g = b₄ * H^9 / (Nat.factorial 8) * plusRhs := by
  rw [(equations 0).plus, factor_nine]
  rfl

theorem extra_step (v : V) :
    extra (nabla v) = (extra v)′ + H * logs v 8 * plusRhs := by
  change σ₁ (v.1′ + topCoeff base v.2 • g) =
    (σ₁ v.1)′ + H * jet b₄ H z 8 v.2.val * plusRhs
  rw [map_add, algHom_deriv' σ₁ σ₁.injective, map_smul, plus_image, final_term]

def Y : V := seed base E

theorem Y_iterate (i : ℕ) (hi : i ≤ 8) :
    nabla^[i] Y = (0, transform a c i) := seed_orbit a c g i hi

theorem Y_extra (i : ℕ) (hi : i ≤ 8) : extra (nabla^[i] Y) = 0 := by
  rw [Y_iterate i hi]
  exact map_zero σ₁

theorem Y_ninth : (nabla^[9] Y).1 = (Nat.factorial 8 : base) • g :=
  ninth_fst a c g

#print axioms factor_nine
#print axioms plus_image
#print axioms extra_step
#print axioms Y_iterate
#print axioms Y_extra
#print axioms Y_ninth

end DyadicNine.DoubleParameter
end
