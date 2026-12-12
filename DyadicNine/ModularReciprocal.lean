module

public import DyadicNine.ModularInput
public import DyadicNine.LambertSeries
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
On the open unit disc, the analytic reciprocal of the discriminant
divided by q has the coefficients of the corresponding rational unit.
The other two series are E₂ and the odd Lambert series.
-/

@[expose] public noncomputable section
namespace DyadicNine.ModularReciprocal

open ModularInput UpperHalfPlane EisensteinSeries Filter
open scoped PowerSeries Topology

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def normalized : ℚ⟦X⟧ := PowerSeries.mk fun n => Ramanujan.delta.coeff (n + 1)

def series : ℚ⟦X⟧ := normalized⁻¹

theorem delta_factor : Ramanujan.delta = PowerSeries.X * normalized := by
  ext n
  cases n with
  | zero => rw [Ramanujan.coeff_delta_zero, PowerSeries.coeff_zero_X_mul]
  | succ n => rw [PowerSeries.coeff_succ_X_mul, normalized, PowerSeries.coeff_mk]

theorem normalized_one : PowerSeries.constantCoeff normalized = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, normalized, PowerSeries.coeff_mk]
  exact Ramanujan.coeff_delta_one

theorem delta_mul_series : Ramanujan.delta * series = PowerSeries.X := by
  rw [delta_factor, series, mul_assoc, PowerSeries.mul_inv_cancel normalized
    (by rw [normalized_one]; exact one_ne_zero), mul_one]

theorem laurent :
    Ramanujan.Δ⁻¹ = HahnSeries.single (-1 : ℤ) (1 : ℚ) * (series : LaurentSeries ℚ) := by
  apply mul_left_cancel₀ Ramanujan.delta_ne_zero
  rw [mul_inv_cancel₀ Ramanujan.delta_ne_zero, mul_left_comm, Ramanujan.Δ,
    ← PowerSeries.coe_mul, delta_mul_series, PowerSeries.coe_X, HahnSeries.single_mul_single]
  simp

def reciprocal (q : ℂ) : ℂ := (dslope delta 0 q)⁻¹

theorem analytic_reciprocal : AnalyticOnNhd ℂ reciprocal (Metric.ball 0 1) := by
  intro q hq
  exact ((analytic_delta q hq).dslope 0).inv (dslope_ne (mem_ball_zero_iff.mp hq))

theorem reciprocal_eq {q : ℂ} (hne : q ≠ 0) : reciprocal q = q / delta q := by
  rw [reciprocal, dslope_eq hne, inv_div]

theorem product_near_zero : delta * reciprocal =ᶠ[𝓝 0] id := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with q hq
  change delta q * reciprocal q = q
  by_cases hn : q = 0
  · rw [hn, delta_zero, zero_mul]
  rw [reciprocal_eq hn, mul_div_cancel₀ _ (delta_ne (mem_ball_zero_iff.mp hq) hn)]

def taylor (f : ℂ → ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk fun n => (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0

theorem taylor_coeff (f : ℂ → ℂ) (n : ℕ) :
    (taylor f).coeff n = (n.factorial : ℂ)⁻¹ * iteratedDeriv n f 0 :=
  PowerSeries.coeff_mk _ _

theorem taylor_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) :
    taylor (f * g) = taylor f * taylor g := by
  ext n
  simp only [PowerSeries.coeff_mul, taylor_coeff, iteratedDeriv_mul hf.contDiffAt hg.contDiffAt,
    Finset.mul_sum, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.cast_choose _ (by grind)]
  field_simp [Nat.factorial_ne_zero]

theorem taylor_product : taylor (delta * reciprocal) = PowerSeries.X := by
  ext n
  rw [taylor_coeff, product_near_zero.iteratedDeriv_eq n, PowerSeries.coeff_X]
  by_cases h : n = 1 <;> simp [iteratedDeriv_id, h]

theorem map_series : PowerSeries.map (Rat.castHom ℂ) series = taylor reciprocal := by
  have h : PowerSeries.map (Rat.castHom ℂ) Ramanujan.delta = taylor delta :=
    Ramanujan.map_delta
  have hn : PowerSeries.map (Rat.castHom ℂ) Ramanujan.delta ≠ 0 := by
    intro he
    have ht := congrArg (PowerSeries.coeff 1) he
    rw [PowerSeries.coeff_map, Ramanujan.coeff_delta_one, map_one, map_zero] at ht
    exact one_ne_zero ht
  apply mul_left_cancel₀ hn
  rw [← map_mul, delta_mul_series, PowerSeries.map_X, h, ← taylor_mul
    (analytic_delta 0 (Metric.mem_ball_self zero_lt_one))
    (analytic_reciprocal 0 (Metric.mem_ball_self zero_lt_one)), taylor_product]

theorem coeff_series (n : ℕ) : (series.coeff n : ℂ) =
    (n.factorial : ℂ)⁻¹ * iteratedDeriv n reciprocal 0 := by
  rw [← taylor_coeff, ← map_series, PowerSeries.coeff_map]
  rfl

variable {q : ℂ}

theorem hasSum_series (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (series.coeff n : ℂ) * q^n) (reciprocal q) := by
  have hd : DifferentiableOn ℂ reciprocal (Metric.ball 0 1) :=
    fun z hz => (analytic_reciprocal z hz).differentiableAt.differentiableWithinAt
  convert! Complex.hasSum_taylorSeries_on_ball hd (mem_ball_zero_iff.mpr hq) using 2 with n
  rw [coeff_series, sub_zero, smul_eq_mul, smul_eq_mul]
  ring

theorem exists_reciprocal :
    ∃ f : ℚ⟦X⟧, Ramanujan.Δ⁻¹ = HahnSeries.single (-1 : ℤ) (1 : ℚ) * (f : LaurentSeries ℚ) ∧
      ∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 →
        HasSum (fun n : ℕ => (f.coeff n : ℂ) * q^n) (q / delta q) := by
  refine ⟨series, laurent, fun z hn hz => ?_⟩
  rw [← reciprocal_eq hn]
  exact hasSum_series hz

theorem hasSum_e2 (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (Ramanujan.e2.coeff n : ℂ) * q^n) (cuspFunction 1 E2 q) := by
  have h := UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos
    (by simpa using E2_periodic) E2_mdifferentiable isBoundedAtImInfty_E2 hq
  rw [← Ramanujan.map_e2] at h
  simpa only [PowerSeries.coeff_map, Rat.coe_castHom, smul_eq_mul] using h

theorem summable_e2 (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (Ramanujan.e2.coeff n : ℂ) * q^n) :=
  (hasSum_e2 hq).summable

theorem norm_coeff_g (n : ℕ) : ‖(Lambert.g.coeff n : ℂ)‖ ≤ n := by
  rw [Lambert.coeff_g, Rat.cast_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _m ∈ n.divisors, (1 : ℝ) := by
      refine Finset.sum_le_sum fun m hm => ?_
      split
      · have h : (1 : ℝ) ≤ m := by exact_mod_cast Nat.pos_of_mem_divisors hm
        rw [Rat.cast_inv, Rat.cast_pow, Rat.cast_natCast, norm_inv, norm_pow,
          Complex.norm_natCast]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ h)
      simp
    _ ≤ n := by simpa using (Nat.card_divisors_le_self n)

theorem summable_g (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (Lambert.g.coeff n : ℂ) * q^n) := by
  apply Summable.of_norm_bounded (summable_norm_pow_mul_geometric_of_norm_lt_one 1 hq)
  intro n
  rw [norm_mul, norm_mul, pow_one, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right (norm_coeff_g n) (norm_nonneg _)

#print axioms delta_factor
#print axioms normalized_one
#print axioms delta_mul_series
#print axioms laurent
#print axioms analytic_reciprocal
#print axioms reciprocal_eq
#print axioms product_near_zero
#print axioms taylor_coeff
#print axioms taylor_mul
#print axioms taylor_product
#print axioms map_series
#print axioms coeff_series
#print axioms hasSum_series
#print axioms exists_reciprocal
#print axioms hasSum_e2
#print axioms summable_e2
#print axioms norm_coeff_g
#print axioms summable_g

end DyadicNine.ModularReciprocal
end
