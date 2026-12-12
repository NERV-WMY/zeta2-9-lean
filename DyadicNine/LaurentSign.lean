module

public import DyadicNine.LaurentEuler
public import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Algebra.Ring.CharZero
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The quadratic change of parameter q = r² in the Laurent field.
The sign substitution interchanges the two choices of r, while
the Euler derivation in q acts as half the Euler derivation in r.
-/

@[expose] public noncomputable section
namespace DyadicNine.LaurentSign

open HahnSeries LaurentEuler
open scoped PowerSeries

local notation "L" => LaurentSeries ℚ

def signLinear : L →ₗ[ℚ] L where
  toFun f := ⟨fun n => (-1 : ℚ) ^ n * f.coeff n, f.isPWO_support.mono <| by
    intro n hn
    exact right_ne_zero_of_mul hn⟩
  map_add' f g := by
    ext n
    change (-1 : ℚ) ^ n * (f + g).coeff n =
      (-1 : ℚ) ^ n * f.coeff n + (-1 : ℚ) ^ n * g.coeff n
    rw [coeff_add, mul_add]
  map_smul' a f := by
    ext n
    change (-1 : ℚ) ^ n * (a • f).coeff n = a * ((-1 : ℚ) ^ n * f.coeff n)
    rw [coeff_smul, smul_eq_mul, mul_left_comm]

theorem coeff_signLinear (f : L) (n : ℤ) :
    (signLinear f).coeff n = (-1 : ℚ) ^ n * f.coeff n := rfl

theorem support_signLinear (f : L) : (signLinear f).support = f.support := by
  ext n
  rw [mem_support, mem_support, coeff_signLinear, mul_ne_zero_iff,
    and_iff_right (zpow_ne_zero n (by norm_num : (-1 : ℚ) ≠ 0))]

theorem signLinear_mul (f g : L) : signLinear (f * g) = signLinear f * signLinear g := by
  ext n
  rw [coeff_signLinear, coeff_mul, coeff_mul, Finset.mul_sum]
  refine Finset.sum_congr ?_ fun ij hij => ?_
  · ext ij
    simp only [Finset.mem_antidiagonal, support_signLinear]
  rw [← (Finset.mem_antidiagonal.mp hij).2.2,
    zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0), coeff_signLinear, coeff_signLinear]
  ring

def sign : L →ₐ[ℚ] L where
  toFun := signLinear
  map_zero' := signLinear.map_zero
  map_one' := by
    change signLinear 1 = 1
    ext n
    rw [coeff_signLinear, coeff_one]
    by_cases hn : n = 0
    · rw [hn, zpow_zero, one_mul]
    rw [ite_eq_right hn, mul_zero]
  map_add' := signLinear.map_add
  map_mul' := signLinear_mul
  commutes' a := by
    change signLinear (algebraMap ℚ L a) = _
    rw [LaurentSeries.algebraMap_apply, C_apply]
    ext n
    rw [coeff_signLinear]
    by_cases hn : n = 0
    · rw [hn, zpow_zero, one_mul]
    rw [coeff_single_of_ne hn, mul_zero]

@[simp] theorem coeff_sign (f : L) (n : ℤ) :
    (sign f).coeff n = (-1 : ℚ) ^ n * f.coeff n := rfl

theorem support_sign (f : L) : (sign f).support = f.support :=
  support_signLinear f

@[simp] theorem sign_sign (f : L) : sign (sign f) = f := by
  ext n
  rw [coeff_sign, coeff_sign, ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℚ) ≠ 0),
    (Even.add_self n).neg_one_zpow, one_mul]

theorem sign_comp_sign : sign.comp sign = AlgHom.id ℚ L :=
  AlgHom.ext sign_sign

theorem order_sign (f : L) : (sign f).order = f.order := by
  by_cases hf : f = 0
  · rw [hf, map_zero]
  have hn : sign f ≠ 0 := by
    intro he
    apply hf
    rw [← sign_sign f, he, map_zero]
  refine le_antisymm (order_le_of_coeff_ne_zero ?_) (order_le_of_coeff_ne_zero ?_)
  · rw [← mem_support, support_sign, mem_support]
    exact coeff_order_eq_zero.not.mpr hf
  rw [← mem_support, ← support_sign f, mem_support]
  exact coeff_order_eq_zero.not.mpr hn

theorem sign_coe_powerSeries (f : ℚ⟦X⟧) :
    sign (f : L) = ((PowerSeries.rescale (-1) f : ℚ⟦X⟧) : L) := by
  ext n
  rw [coeff_sign]
  cases n with
  | negSucc n =>
    rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, ite_eq_left (Int.negSucc_lt_zero _),
      ite_eq_left (Int.negSucc_lt_zero _), mul_zero]
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, LaurentSeries.coeff_coe_powerSeries,
      LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_rescale, zpow_natCast]

theorem coeff_odd_of_fixed {f : L} (hf : sign f = f) {n : ℤ} (hn : Odd n) :
    f.coeff n = 0 := by
  have he := coeff_sign f n
  rw [hf, hn.neg_one_zpow, neg_one_mul] at he
  exact CharZero.eq_neg_self_iff.mp he

theorem sign_ne_of_odd_order {f : L} (hf : Odd f.order) : sign f ≠ f := by
  intro he
  have hz := coeff_order_eq_zero.mp (coeff_odd_of_fixed he hf)
  rw [hz, order_zero] at hf
  simp at hf

@[simp] theorem sign_expand_two (f : L) :
    sign (expand (d := 2) (by decide) f) = expand (d := 2) (by decide) f := by
  ext n
  rw [coeff_sign]
  by_cases hn : 2 ∣ n
  · rw [(even_iff_two_dvd.mpr hn).neg_one_zpow, one_mul]
  rw [coeff_expand_of_not_dvd _ f hn, mul_zero]

/-- Extract the even coefficients. A lower bound suffices for Laurent support. -/
def evenPart (f : L) : L :=
  ⟨fun n => f.coeff (2 * n), Set.IsWF.isPWO <| BddBelow.isWF <| by
    refine ⟨min 0 f.order, fun n hn => ?_⟩
    have h : f.order ≤ 2 * n := order_le_of_coeff_ne_zero hn
    omega⟩

theorem coeff_evenPart (f : L) (n : ℤ) :
    (evenPart f).coeff n = f.coeff (2 * n) := rfl

theorem evenPart_expand_two (f : L) :
    evenPart (expand (d := 2) (by decide) f) = f := by
  ext n
  rw [coeff_evenPart, coeff_expand]

theorem sign_eq_self_iff (f : L) :
    sign f = f ↔ ∃ g : L, expand (d := 2) (by decide) g = f := by
  constructor
  · intro hf
    refine ⟨evenPart f, ?_⟩
    ext n
    by_cases hn : 2 ∣ n
    · obtain ⟨m, rfl⟩ := hn
      rw [coeff_expand, coeff_evenPart]
    rw [coeff_expand_of_not_dvd _ _ hn,
      coeff_odd_of_fixed hf (Int.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hn))]
  rintro ⟨g, rfl⟩
  exact sign_expand_two g

theorem order_expand_two (f : L) :
    (expand (d := 2) (by decide) f).order = 2 * f.order := by
  by_cases hf : f = 0
  · rw [hf, map_zero, order_zero, mul_zero]
  have hc : (expand (d := 2) (by decide) f).coeff (2 * f.order) ≠ 0 := by
    rw [coeff_expand]
    exact coeff_order_eq_zero.not.mpr hf
  refine le_antisymm (order_le_of_coeff_ne_zero hc) ?_
  have he := coeff_order_eq_zero.not.mpr (ne_zero_of_coeff_ne_zero hc)
  have hd : 2 ∣ (expand (d := 2) (by decide) f).order := by
    by_contra hn
    exact he (coeff_expand_of_not_dvd _ f hn)
  obtain ⟨m, hm⟩ := hd
  rw [hm, coeff_expand] at he
  rw [hm]
  exact mul_le_mul_of_nonneg_left (order_le_of_coeff_ne_zero he) (by decide)

theorem sign_theta (f : L) : sign (theta f) = theta (sign f) := by
  ext n
  rw [coeff_sign, coeff_theta, coeff_theta, coeff_sign, mul_left_comm]

def half : Derivation ℤ L L where
  toFun f := (2 : L)⁻¹ * theta f
  map_add' f g := by rw [map_add, mul_add]
  map_smul' z f := by
    rw [RingHom.id_apply, Algebra.smul_def,
      show algebraMap ℤ L = Int.castRingHom L from Subsingleton.elim _ _]
    change (2 : L)⁻¹ * theta ((z : L) * f) = z • ((2 : L)⁻¹ * theta f)
    rw [← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, mul_left_comm]
  map_one_eq_zero' := by
    change (2 : L)⁻¹ * theta 1 = 0
    rw [theta.map_one_eq_zero, mul_zero]
  leibniz' f g := by
    change (2 : L)⁻¹ * theta (f * g) =
      f * ((2 : L)⁻¹ * theta g) + g * ((2 : L)⁻¹ * theta f)
    rw [theta.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem normalized_two_apply (f : L) :
    letI := LaurentEuler.normalized (2 : L)
    Differential.deriv f = half f := rfl

theorem half_apply_div (f : L) : half f = theta f / 2 := by
  change (2 : L)⁻¹ * theta f = _
  rw [div_eq_mul_inv, mul_comm]

theorem half_apply (f : L) : half f = (2 : ℚ)⁻¹ • theta f := by
  rw [half_apply_div, ← C_mul_eq_smul, map_inv₀, map_ofNat, div_eq_mul_inv, mul_comm]

theorem coeff_half (f : L) (n : ℤ) : (half f).coeff n = (n : ℚ) / 2 * f.coeff n := by
  rw [half_apply, coeff_smul, smul_eq_mul, coeff_theta]
  ring

theorem sign_half (f : L) : sign (half f) = half (sign f) := by
  rw [half_apply_div, half_apply_div, map_div₀, map_ofNat, sign_theta]

theorem half_expand_two (f : L) :
    half (expand (d := 2) (by decide) f) = expand (d := 2) (by decide) (theta f) := by
  rw [half_apply, half_theta_expand_two]

theorem iterate_half_expand_two (f : L) (k : ℕ) :
    half^[k] (expand (d := 2) (by decide) f) = expand (d := 2) (by decide) (theta^[k] f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' half k, Function.iterate_succ_apply' theta k, ih,
      half_expand_two]

theorem coeff_iterate_half (f : L) (k : ℕ) (n : ℤ) :
    (half^[k] f).coeff n = ((n : ℚ) / 2) ^ k * f.coeff n := by
  induction k with
  | zero => rw [Function.iterate_zero_apply, pow_zero, one_mul]
  | succ k ih =>
    rw [Function.iterate_succ_apply', coeff_half, ih, pow_succ', mul_assoc]

theorem iterate_half (f : L) (k : ℕ) :
    half^[k] f = theta^[k] f / (2 : L) ^ k := by
  have hs : half^[k] f = ((2 : ℚ) ^ k)⁻¹ • theta^[k] f := by
    ext n
    rw [coeff_iterate_half, coeff_smul, smul_eq_mul, coeff_iterate_theta, div_pow]
    ring
  rw [hs, ← C_mul_eq_smul, map_inv₀, map_pow, map_ofNat, div_eq_mul_inv, mul_comm]

theorem sign_iterate_half (f : L) (k : ℕ) :
    sign (half^[k] f) = half^[k] (sign f) := by
  ext n
  rw [coeff_sign, coeff_iterate_half, coeff_iterate_half, coeff_sign, mul_left_comm]

theorem half_eq_zero_iff (f : L) :
    half f = 0 ↔ ∃ a : ℚ, algebraMap ℚ L a = f := by
  rw [half_apply, smul_theta_eq_zero_iff (inv_ne_zero two_ne_zero)]

theorem sign_of_half_eq_zero {f : L} (hf : half f = 0) : sign f = f := by
  obtain ⟨a, rfl⟩ := (half_eq_zero_iff f).mp hf
  exact sign.commutes a

theorem sign_of_mul_half_eq_zero {a f : L} (ha : a ≠ 0) (hf : a * half f = 0) :
    sign f = f :=
  sign_of_half_eq_zero ((mul_eq_zero.mp hf).resolve_left ha)

theorem coeff_half_zero (f : L) : (half f).coeff 0 = 0 := by
  rw [half_apply, coeff_smul_theta_zero]

theorem half_ne_of_coeff_zero_ne {f : L} (hf : f.coeff 0 ≠ 0) (g : L) : half g ≠ f := by
  rintro rfl
  exact hf (coeff_half_zero g)

theorem half_ne_one (f : L) : half f ≠ 1 := by
  rw [half_apply]
  exact smul_theta_ne_one _ f

theorem exists_half_iff (f : L) : (∃ g : L, half g = f) ↔ f.coeff 0 = 0 := by
  constructor
  · rintro ⟨g, rfl⟩
    exact coeff_half_zero g
  intro hf
  have h : ((2 : ℚ) • f).coeff 0 = 0 := by rw [coeff_smul, hf, smul_zero]
  obtain ⟨g, hg⟩ := (exists_theta_iff _).mpr h
  exact ⟨g, by rw [half_apply, hg, inv_smul_smul₀ two_ne_zero]⟩

#print axioms signLinear
#print axioms coeff_signLinear
#print axioms support_signLinear
#print axioms signLinear_mul
#print axioms sign
#print axioms coeff_sign
#print axioms support_sign
#print axioms sign_sign
#print axioms sign_comp_sign
#print axioms order_sign
#print axioms sign_coe_powerSeries
#print axioms coeff_odd_of_fixed
#print axioms sign_ne_of_odd_order
#print axioms sign_expand_two
#print axioms evenPart
#print axioms coeff_evenPart
#print axioms evenPart_expand_two
#print axioms sign_eq_self_iff
#print axioms order_expand_two
#print axioms sign_theta
#print axioms half
#print axioms normalized_two_apply
#print axioms half_apply_div
#print axioms half_apply
#print axioms coeff_half
#print axioms sign_half
#print axioms half_expand_two
#print axioms iterate_half_expand_two
#print axioms coeff_iterate_half
#print axioms iterate_half
#print axioms sign_iterate_half
#print axioms half_eq_zero_iff
#print axioms sign_of_half_eq_zero
#print axioms sign_of_mul_half_eq_zero
#print axioms coeff_half_zero
#print axioms half_ne_of_coeff_zero_ne
#print axioms half_ne_one
#print axioms exists_half_iff

end DyadicNine.LaurentSign
end
