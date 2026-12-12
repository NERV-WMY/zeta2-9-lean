module

public import DyadicNine.NewtonTrace
public import DyadicNine.CoordinateOrders
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Reciprocal roots for the actual double Fourier coordinate. The seed
factors describe both the positive and the inverse Laurent directions.
-/

@[expose] public noncomputable section
namespace DyadicNine.NewtonTrace

open LevelTwo
variable {K : Type*} [Field K] [CharZero K]

def invRoot (x : K) := (256*x)⁻¹

theorem root_Z {x j : K} (hx : x ≠ 0) (hz : Z x = j) : Root (j/256) (invRoot x) := by
  rw [← hz]
  unfold Root Z invRoot
  field_simp
  ring

theorem invRoot_injective : Function.Injective (invRoot (K := K)) := by
  intro a b he
  unfold invRoot at he
  exact mul_left_cancel₀ (by norm_num : (256:K) ≠ 0) (inv_inj.mp he)

theorem invRoot_dual (x : K) : invRoot (dual x) = 16*x := by
  unfold invRoot dual
  rw [mul_inv_rev, inv_div, div_one]
  ring_nf

theorem dual_dual (x : K) : dual (dual x) = x := by
  unfold dual
  rw [one_div, one_div, mul_inv_rev, inv_inv]
  ring_nf

omit [CharZero K] in
theorem first_scale {x : K} (hx : x ≠ 0) :
    (Z x * (Z x - 1728))^2 * (1+256*x)^2 = DZ x ^ 4 * (1+64*x)^2 := by
  unfold Z DZ
  field_simp
  ring

theorem second_scale {x : K} (hx : x ≠ 0) :
    (Z x * (Z x - 1728))^2 * (1+invRoot x)^2 =
      DZ x ^ 4 * (1+64*dual x)^2 / 16 := by
  unfold Z DZ invRoot dual
  field_simp
  ring

theorem at_dual {x j b m : K} (hx : dual x ≠ 0) (hz : Z (dual x) = j)
    (hm : DZ (dual x) * (-b/2) = m) :
    (j * (j - 1728))^2 * (1+invRoot (dual x))^2 * b^4 = m^4 * (1+64*x)^2 := by
  rw [← hz, second_scale hx, dual_dual, ← hm]
  ring

end DyadicNine.NewtonTrace

namespace DyadicNine.DoubleParameter

open LevelTwo LaurentSign NewtonTrace Ramanujan
local notation "L" => LaurentSeries ℚ
attribute [local instance] LevelTwo.charL
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem Z₂ : Z (sign (dual x)) = dbl j := by
  have h := CubicCover.map_Z signRing (dual x)
  change sign (Z (dual x)) = Z (sign (dual x)) at h
  rw [Z_dual, sign_dbl] at h
  exact h.symm

def scaledX : L := 256*dbl x
def inv₁ : L := invRoot (dual x)
def inv₂ : L := invRoot (sign (dual x))

theorem scaledX_ne : scaledX ≠ 0 := mul_ne_zero (by norm_num) x₀_ne

theorem scaledJ : dbl j / 256 = (1+scaledX)^3/scaledX := by
  rw [← map_J, ← Z₀, Z, scaledX, div_div, mul_comm (dbl x) (256:L)]

theorem actual_triple : Triple (dbl j/256) scaledX⁻¹ inv₁ inv₂ := by
  change Triple (dbl j/256) (invRoot (dbl x)) (invRoot (dual x)) (invRoot (sign (dual x)))
  refine ⟨root_Z x₀_ne Z₀, root_Z dual_ne Z_dual, root_Z ord_x₂.ne Z₂, ?_, ?_, ?_⟩
  · exact invRoot_injective.ne (Ne.symm (sub_ne_zero.mp ord_diff₁₀.ne))
  · exact invRoot_injective.ne (Ne.symm (sub_ne_zero.mp ord_diff₂₀.ne))
  · exact invRoot_injective.ne (Ne.symm sign_dual)

theorem inv₁_val : inv₁ = 16*x := invRoot_dual _

theorem sign_inv₁ : sign inv₁ = inv₂ := by
  rw [inv₁, inv₂, invRoot, invRoot, map_inv₀, map_mul, map_ofNat]

theorem plus_scale :
    (dbl j * (dbl j - 1728))^2 * (1+inv₁)^2 * B^4 = b₄ * (1+64*x)^2 :=
  at_dual dual_ne Z_dual DZ_dual

end DyadicNine.DoubleParameter

namespace DyadicNine
#print axioms NewtonTrace.root_Z
#print axioms NewtonTrace.invRoot_injective
#print axioms NewtonTrace.invRoot_dual
#print axioms NewtonTrace.dual_dual
#print axioms NewtonTrace.first_scale
#print axioms NewtonTrace.second_scale
#print axioms NewtonTrace.at_dual
#print axioms DoubleParameter.Z₂
#print axioms DoubleParameter.scaledX_ne
#print axioms DoubleParameter.scaledJ
#print axioms DoubleParameter.actual_triple
#print axioms DoubleParameter.inv₁_val
#print axioms DoubleParameter.sign_inv₁
#print axioms DoubleParameter.plus_scale
end DyadicNine
end
