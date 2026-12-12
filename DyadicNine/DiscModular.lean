module

public import DyadicNine.DiscOperations
public import DyadicNine.ModularReciprocal
public import DyadicNine.DeltaIntegralRows
import Mathlib.Tactic.FieldSimp

/-!
The Laurent coordinate sums to the same J that supplies the modular
circle measures. Analytic convergence of the scaled derivative uses a
formal cancellation before summation, including at elliptic points.
-/

@[expose] public noncomputable section
namespace DyadicNine.DiscLaurent

open LevelTwo Ramanujan DoubleParameter DeltaIntegral
local notation "L" => LaurentSeries ℚ
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 175000

theorem conv_Q : Conv Q :=
  Conv.powerSeries fun _ ht => (ModularInput.hasSum_e4 ht).summable

theorem conv_R : Conv R :=
  Conv.powerSeries fun _ ht => (ModularInput.hasSum_e6 ht).summable

theorem conv_delta : Conv Δ :=
  Conv.powerSeries fun _ ht => (ModularInput.hasSum_delta ht).summable

theorem sum_inv_delta {r : ℂ} (hr : r ≠ 0) (ht : ‖r‖ < 1) :
    HasSum (fun n : ℤ => ((Δ⁻¹).coeff n : ℂ) * r^n) (ModularInput.delta r)⁻¹ := by
  obtain ⟨F,he,hF⟩ := ModularReciprocal.exists_reciprocal
  rw [he]
  have h := product hr (single r (-1) 1) (from_power (hF r hr ht))
  rw [Rat.cast_one, one_mul, zpow_neg_one, div_eq_mul_inv, inv_mul_cancel_left₀ hr] at h
  exact h

theorem conv_inv_delta : Conv Δ⁻¹ := fun _ hr ht => (sum_inv_delta hr ht).summable

theorem sum_j {r : ℂ} (hr : r ≠ 0) (ht : ‖r‖ < 1) :
    HasSum (fun n : ℤ => (j.coeff n : ℂ) * r^n) (ModularInput.J r) := by
  rw [j, div_eq_mul_inv, ModularInput.J, div_eq_mul_inv]
  exact product hr (power hr (from_power (ModularInput.hasSum_e4 ht)) 3) (sum_inv_delta hr ht)

theorem sum_dbl_j (r : ℂ) (hr : r ≠ 0) (ht : ‖r‖ < 1) :
    HasSum (fun n : ℤ => ((dbl j).coeff n : ℂ) * r^n) (ModularInput.J (r^2)) :=
  doubled (sum_j (pow_ne_zero _ hr) (norm_square ht))

theorem conv_x : Conv x := by
  rw [x, div_eq_mul_inv]
  exact conv_delta.doubled.mul conv_inv_delta

theorem conv_dual : Conv (dual x) := by
  have h := Conv.rat ((4096:ℚ)⁻¹)
  rw [map_inv₀, map_ofNat] at h
  rw [dual, one_div, mul_inv_rev, x, inv_div, div_eq_mul_inv, ← map_inv₀]
  exact (conv_delta.mul conv_inv_delta.doubled).mul h

theorem conv_b₄ : Conv b₄ := by
  have h : Conv j := fun _ hr ht => (sum_j hr ht).summable
  exact h.euler.doubled.pow 4

theorem multiplier_formula : multiplier = -(Q * R) / Δ := by
  rw [multiplier, j, ModularRiccati.j_sub discriminant_relation delta_ne_zero, M_formula]
  field_simp [Q_ne_zero, R_ne_zero, delta_ne_zero]

theorem conv_H : Conv H := by
  rw [H_eq, multiplier_formula, div_eq_mul_inv]
  exact ((conv_Q.mul conv_R).neg.mul conv_inv_delta).doubled

theorem conv_shift (s : ℚ) : Conv (shift s) :=
  (Conv.rat s).add (Conv.powerSeries fun _ ht => ModularReciprocal.summable_g ht)

#print axioms conv_Q
#print axioms conv_R
#print axioms conv_delta
#print axioms sum_inv_delta
#print axioms conv_inv_delta
#print axioms sum_j
#print axioms sum_dbl_j
#print axioms conv_x
#print axioms conv_dual
#print axioms conv_b₄
#print axioms multiplier_formula
#print axioms conv_H
#print axioms conv_shift

end DyadicNine.DiscLaurent
end
