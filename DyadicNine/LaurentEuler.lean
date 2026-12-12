module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.Derivation.DifferentialRing
import Mathlib.Tactic.Ring

/-!
The Euler derivation on formal Laurent series. The coefficient formulas
use integer exponents throughout, including at a pole.
-/

@[expose] public noncomputable section

namespace DyadicNine.LaurentEuler

open HahnSeries
open scoped LaurentSeries PowerSeries

variable {K : Type*} [Field K]

/-- The operator multiplying the coefficient at exponent n by n. -/
def thetaLinear : K⸨X⸩ →ₗ[K] K⸨X⸩ where
  toFun f := ⟨fun n => (n : K) * f.coeff n, f.isPWO_support.mono <| by
    intro n hn
    exact right_ne_zero_of_mul hn⟩
  map_add' f g := by
    ext n
    change (n : K) * (f + g).coeff n = (n : K) * f.coeff n + (n : K) * g.coeff n
    rw [coeff_add, mul_add]
  map_smul' r f := by
    ext n
    change (n : K) * (r • f).coeff n = r * ((n : K) * f.coeff n)
    rw [coeff_smul, smul_eq_mul, mul_left_comm]

theorem coeff_thetaLinear (f : K⸨X⸩) (n : ℤ) :
    (thetaLinear f).coeff n = (n : K) * f.coeff n := rfl

theorem support_thetaLinear (f : K⸨X⸩) : (thetaLinear f).support ⊆ f.support := by
  intro n hn
  rw [mem_support, coeff_thetaLinear] at hn
  exact right_ne_zero_of_mul hn

/-- Both product sums can be taken on the original pair of supports. -/
theorem thetaLinear_mul (f g : K⸨X⸩) :
    thetaLinear (f * g) = f * thetaLinear g + thetaLinear f * g := by
  ext n
  rw [coeff_thetaLinear, coeff_mul, coeff_add,
    coeff_mul_right' g.isPWO_support (support_thetaLinear g),
    coeff_mul_left' f.isPWO_support (support_thetaLinear f),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [← (Finset.mem_antidiagonal.mp hij).2.2, Int.cast_add,
    coeff_thetaLinear, coeff_thetaLinear]
  ring

/-- The derivation X d/dX on K((X)). -/
def theta : Derivation K K⸨X⸩ K⸨X⸩ where
  toFun := thetaLinear
  map_add' := thetaLinear.map_add
  map_smul' r f := by
    rw [Algebra.smul_def, LaurentSeries.algebraMap_apply, C_apply, single_zero_mul_eq_smul]
    exact thetaLinear.map_smul r f
  map_one_eq_zero' := by
    change thetaLinear (1 : K⸨X⸩) = 0
    ext n
    rw [coeff_thetaLinear, coeff_one, coeff_zero]
    by_cases hn : n = 0
    · rw [hn, Int.cast_zero, zero_mul]
    rw [ite_eq_right hn, mul_zero]
  leibniz' f g := by
    change thetaLinear (f * g) = f * thetaLinear g + g * thetaLinear f
    rw [mul_comm g, thetaLinear_mul]

@[simp] theorem coeff_theta (f : K⸨X⸩) (n : ℤ) :
    (theta f).coeff n = (n : K) * f.coeff n := rfl

theorem coeff_iterate_theta (f : K⸨X⸩) (k : ℕ) (n : ℤ) :
    (theta^[k] f).coeff n = (n : K) ^ k * f.coeff n := by
  induction k with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_theta, ih, pow_succ', mul_assoc]

theorem theta_eq_X_mul_derivative (f : K⸨X⸩) :
    theta f = single 1 1 * LaurentSeries.derivative K f := by
  ext n
  rw [coeff_theta, coeff_single_mul, one_mul, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_coeff, Nat.cast_one, sub_add_cancel, Ring.choose_one_right,
    zsmul_eq_mul]

theorem orderTop_le_iterate_theta (f : K⸨X⸩) (k : ℕ) :
    f.orderTop ≤ (theta^[k] f).orderTop := by
  refine le_orderTop_iff_forall.mpr fun n hn => ?_
  rw [coeff_iterate_theta, coeff_eq_zero_of_lt_orderTop hn, mul_zero]

theorem orderTop_le_theta (f : K⸨X⸩) : f.orderTop ≤ (theta f).orderTop :=
  orderTop_le_iterate_theta f 1

@[simp] theorem coeff_theta_zero (f : K⸨X⸩) : (theta f).coeff 0 = 0 := by
  rw [coeff_theta, Int.cast_zero, zero_mul]

theorem coeff_smul_theta_zero (a : K) (f : K⸨X⸩) :
    (a • theta f).coeff 0 = 0 := by
  rw [coeff_smul, coeff_theta_zero, smul_zero]

theorem smul_theta_ne_one (a : K) (f : K⸨X⸩) : a • theta f ≠ 1 := by
  intro h
  have he := coeff_smul_theta_zero a f
  rw [h, coeff_one, ite_eq_left rfl] at he
  exact one_ne_zero he

theorem theta_ne_one (f : K⸨X⸩) : theta f ≠ 1 := by
  simpa only [one_smul] using smul_theta_ne_one (1 : K) f

theorem theta_eq_algebraMap_imp {f : K⸨X⸩} {a : K}
    (h : theta f = algebraMap K K⸨X⸩ a) : a = 0 := by
  have he := coeff_theta_zero f
  rw [h, LaurentSeries.algebraMap_apply, C_apply, coeff_single_same] at he
  exact he

/-- The restriction to the power series subring. -/
theorem theta_coe_powerSeries (f : K⟦X⟧) :
    theta (f : K⸨X⸩) = ((PowerSeries.X * PowerSeries.derivative f : K⟦X⟧) : K⸨X⸩) := by
  ext n
  rw [coeff_theta]
  cases n with
  | negSucc n =>
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, ite_eq_left (Int.negSucc_lt_zero _),
      ite_eq_left (Int.negSucc_lt_zero _), mul_zero]
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, LaurentSeries.coeff_coe_powerSeries,
      LaurentSeries.coeff_coe_powerSeries, Int.cast_natCast]
    cases n with
    | zero => rw [Nat.cast_zero, zero_mul, PowerSeries.coeff_zero_X_mul]
    | succ n =>
      rw [mul_comm PowerSeries.X, ← pow_one (PowerSeries.X : K⟦X⟧),
        PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_derivative, Nat.cast_succ, mul_comm]

theorem theta_subst (f g : K⟦X⟧) (hg : PowerSeries.HasSubst g) :
    theta ((f.subst g : K⟦X⟧) : K⸨X⸩) =
      (((PowerSeries.derivative f).subst g : K⟦X⟧) : K⸨X⸩) * theta (g : K⸨X⸩) := by
  rw [theta_coe_powerSeries, theta_coe_powerSeries, PowerSeries.derivative_subst hg,
    mul_left_comm, PowerSeries.coe_mul]

section Expansion

variable {d : ℤ} (hd : 0 < d)

/-- Substitution X ↦ X^d, including at negative exponents. -/
def expand : K⸨X⸩ →ₐ[K] K⸨X⸩ where
  toRingHom := embDomainRingHom (AddMonoidHom.mulLeft d)
    (fun _ _ h => mul_left_cancel₀ hd.ne' h) (fun _ _ => mul_le_mul_iff_right₀ hd)
  commutes' a := by
    rw [LaurentSeries.algebraMap_apply]
    exact embDomainRingHom_C

theorem coeff_expand (f : K⸨X⸩) (n : ℤ) : (expand hd f).coeff (d * n) = f.coeff n :=
  embDomain_coeff (f := ⟨⟨fun j => d * j, fun _ _ h => mul_left_cancel₀ hd.ne' h⟩,
    mul_le_mul_iff_right₀ hd⟩)

theorem coeff_expand_of_not_dvd (f : K⸨X⸩) {n : ℤ} (hn : ¬ d ∣ n) :
    (expand hd f).coeff n = 0 :=
  embDomain_of_notMem_range (f := ⟨⟨fun j => d * j, fun _ _ h => mul_left_cancel₀ hd.ne' h⟩,
    mul_le_mul_iff_right₀ hd⟩) (fun ⟨j, hj⟩ => hn ⟨j, hj.symm⟩)

theorem theta_expand (f : K⸨X⸩) :
    theta (expand hd f) = (d : K) • expand hd (theta f) := by
  ext n
  rw [coeff_theta, coeff_smul, smul_eq_mul]
  by_cases hn : d ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [coeff_expand, coeff_expand, coeff_theta, Int.cast_mul, mul_assoc]
  rw [coeff_expand_of_not_dvd hd f hn, coeff_expand_of_not_dvd hd _ hn, mul_zero, mul_zero]

theorem half_theta_expand_two [CharZero K] (f : K⸨X⸩) :
    (2 : K)⁻¹ • theta (expand (d := 2) (by decide) f) =
      expand (d := 2) (by decide) (theta f) := by
  rw [theta_expand, Int.cast_ofNat, inv_smul_smul₀ two_ne_zero]

end Expansion

/-- Package an additive Leibniz map over the integers and divide by M. -/
@[instance_reducible] def scaledDifferential {F : Type*} [Field F] (M : F)
    (D : F →+ F) (h : ∀ a b, D (a * b) = a * D b + b * D a) : Differential F :=
  ⟨M⁻¹ • Derivation.mk' D.toIntLinearMap h⟩

/-- A local choice of derivation with a change of independent variable.
    For M = theta j it acts as differentiation with respect to j. -/
@[instance_reducible] def normalized (M : K⸨X⸩) : Differential K⸨X⸩ :=
  scaledDifferential M (thetaLinear (K := K)).toAddMonoidHom (theta (K := K)).leibniz

open scoped Differential

theorem normalized_apply (M f : K⸨X⸩) :
    letI := normalized M
    f′ = M⁻¹ * theta f := rfl

theorem mul_normalized {M : K⸨X⸩} (hM : M ≠ 0) (f : K⸨X⸩) :
    letI := normalized M
    M * f′ = theta f := by
  change M * (M⁻¹ * theta f) = theta f
  rw [mul_inv_cancel_left₀ hM]

theorem normalized_no_primitive {M : K⸨X⸩} (hM : M ≠ 0) :
    letI := normalized M
    ¬ ∃ f : K⸨X⸩, M * f′ = 1 := by
  rintro ⟨f, hf⟩
  exact theta_ne_one f ((mul_normalized hM f).symm.trans hf)

theorem normalized_coordinate {j : K⸨X⸩} (h : theta j ≠ 0) :
    letI := normalized (theta j)
    j′ = 1 := by
  change (theta j)⁻¹ * theta j = 1
  exact inv_mul_cancel₀ h

section CharacteristicZero

variable [CharZero K]

/-- Every iterate preserves the first nonzero term's exponent away from zero. -/
theorem order_iterate_theta_eq {f : K⸨X⸩} (ho : f.order ≠ 0) (k : ℕ) :
    (theta^[k] f).order = f.order := by
  have hf : f ≠ 0 := by
    rintro rfl
    exact ho order_zero
  have hc : (theta^[k] f).coeff f.order ≠ 0 := by
    rw [coeff_iterate_theta]
    exact mul_ne_zero (pow_ne_zero k (Int.cast_ne_zero.mpr ho)) (coeff_order_eq_zero.not.mpr hf)
  refine le_antisymm (order_le_of_coeff_ne_zero hc) ?_
  have h := orderTop_le_iterate_theta f k
  rw [← order_eq_orderTop_of_ne_zero hf,
    ← order_eq_orderTop_of_ne_zero (ne_zero_of_coeff_ne_zero hc), WithTop.coe_le_coe] at h
  exact h

theorem order_le_theta (f : K⸨X⸩) : f.order ≤ (theta f).order := by
  by_cases ho : f.order = 0
  · rw [ho, ← zero_le_orderTop_iff]
    exact le_trans (zero_le_orderTop_iff.mpr ho.ge) (orderTop_le_theta f)
  exact (order_iterate_theta_eq ho 1).ge

theorem theta_eq_zero_iff (f : K⸨X⸩) :
    theta f = 0 ↔ ∃ a : K, algebraMap K K⸨X⸩ a = f := by
  constructor
  · intro hf
    refine ⟨f.coeff 0, ?_⟩
    ext n
    rw [LaurentSeries.algebraMap_apply, C_apply]
    by_cases hn : n = 0
    · rw [hn, coeff_single_same]
    rw [coeff_single_of_ne hn]
    apply Eq.symm
    apply (mul_eq_zero.mp (show (n : K) * f.coeff n = 0 by
      rw [← coeff_theta, hf, coeff_zero])).resolve_left
    exact Int.cast_ne_zero.mpr hn
  · rintro ⟨a, rfl⟩
    exact theta.map_algebraMap a

theorem smul_theta_eq_zero_iff {a : K} (ha : a ≠ 0) (f : K⸨X⸩) :
    a • theta f = 0 ↔ ∃ b : K, algebraMap K K⸨X⸩ b = f := by
  rw [smul_eq_zero_iff_right ha, theta_eq_zero_iff]

theorem normalized_eq_zero_iff {M : K⸨X⸩} (hM : M ≠ 0) (f : K⸨X⸩) :
    letI := normalized M
    f′ = 0 ↔ ∃ a : K, algebraMap K K⸨X⸩ a = f := by
  change M⁻¹ * theta f = 0 ↔ _
  rw [mul_eq_zero, or_iff_right (inv_ne_zero hM), theta_eq_zero_iff]

theorem normalized_containConstants {M : K⸨X⸩} (hM : M ≠ 0) :
    letI := normalized M
    Differential.ContainConstants K K⸨X⸩ :=
  letI := normalized M
  ⟨fun {x} h => (normalized_eq_zero_iff hM x).mp h⟩

/-- A primitive exists precisely for series with vanishing coefficient at zero. -/
theorem exists_theta_iff (f : K⸨X⸩) : (∃ g, theta g = f) ↔ f.coeff 0 = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact coeff_theta_zero g
  · intro hf
    let g : K⸨X⸩ := ⟨fun n => f.coeff n / (n : K), f.isPWO_support.mono <| by
      intro n hn
      change f.coeff n / (n : K) ≠ 0 at hn
      exact fun h => hn (by rw [h, zero_div])⟩
    refine ⟨g, ?_⟩
    ext n
    rw [coeff_theta]
    change (n : K) * (f.coeff n / (n : K)) = f.coeff n
    by_cases hn : n = 0
    · rw [hn, hf, zero_div, mul_zero]
    exact mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hn)

end CharacteristicZero

#print axioms thetaLinear
#print axioms coeff_thetaLinear
#print axioms support_thetaLinear
#print axioms thetaLinear_mul
#print axioms theta
#print axioms coeff_theta
#print axioms coeff_iterate_theta
#print axioms theta_eq_X_mul_derivative
#print axioms orderTop_le_iterate_theta
#print axioms orderTop_le_theta
#print axioms order_iterate_theta_eq
#print axioms order_le_theta
#print axioms coeff_theta_zero
#print axioms coeff_smul_theta_zero
#print axioms smul_theta_ne_one
#print axioms theta_ne_one
#print axioms theta_eq_algebraMap_imp
#print axioms theta_coe_powerSeries
#print axioms theta_subst
#print axioms expand
#print axioms coeff_expand
#print axioms coeff_expand_of_not_dvd
#print axioms theta_expand
#print axioms half_theta_expand_two
#print axioms scaledDifferential
#print axioms normalized
#print axioms normalized_apply
#print axioms mul_normalized
#print axioms normalized_no_primitive
#print axioms normalized_coordinate
#print axioms normalized_eq_zero_iff
#print axioms normalized_containConstants
#print axioms theta_eq_zero_iff
#print axioms smul_theta_eq_zero_iff
#print axioms exists_theta_iff

end DyadicNine.LaurentEuler
end
