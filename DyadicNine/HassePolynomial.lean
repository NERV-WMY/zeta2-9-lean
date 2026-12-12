module

public import DyadicNine.HasseBasis
import Mathlib.Tactic.Ring

/-!
From the homogeneous expansion to a polynomial in j with prescribed
degree and leading coefficient. All equalities after evaluation take
place in the rational Laurent series field.
-/

@[expose] public noncomputable section
namespace DyadicNine.Hasse

open Ramanujan Polynomial
open scoped PowerSeries

def reversePoly (s : ℕ) (c : ℕ → ℚ) : ℚ[X] :=
  ∑ i ∈ Finset.range (s + 1), C (c i) * X ^ (s - i)

theorem coeff_reversePoly (s : ℕ) (c : ℕ → ℚ) (n : ℕ) :
    (reversePoly s c).coeff n = if n ≤ s then c (s - n) else 0 := by
  rw [reversePoly, finsetSum_coeff]
  split
  next hn =>
    rw [Finset.sum_eq_single_of_mem (s - n) (Finset.mem_range.mpr (by omega))]
    · rw [coeff_C_mul_X_pow, ite_eq_left (by omega)]
    · intro i hi h
      have := Finset.mem_range.mp hi
      rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]
  next hn =>
    apply Finset.sum_eq_zero
    intro i _
    rw [coeff_C_mul_X_pow, ite_eq_right (by omega)]

theorem degree_reversePoly (s : ℕ) {c : ℕ → ℚ} (hc : c 0 = 1) :
    (reversePoly s c).natDegree = s ∧ (reversePoly s c).leadingCoeff = 1 := by
  have h : (reversePoly s c).coeff s = 1 := by simp [coeff_reversePoly, hc]
  have hd : (reversePoly s c).natDegree = s := by
    apply natDegree_eq_of_le_of_coeff_ne_zero _ (h.trans_ne one_ne_zero)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro n hn
    rw [coeff_reversePoly, ite_eq_right (not_le.mpr hn)]
  exact ⟨hd, by rw [leadingCoeff, hd, h]⟩

def factor (a b s : ℕ) : ℚ⟦X⟧ := e4 ^ a * e6 ^ b * delta ^ s

theorem coe_factor (a b s : ℕ) :
    (factor a b s : LaurentSeries ℚ) = Q ^ a * R ^ b * Δ ^ s := by
  rw [factor, PowerSeries.coe_mul, PowerSeries.coe_mul, PowerSeries.coe_pow,
    PowerSeries.coe_pow, PowerSeries.coe_pow]
  rfl

theorem coe_term (a b : ℕ) {s i : ℕ} (hi : i ≤ s) :
    (term a b s i : LaurentSeries ℚ) = (factor a b s : LaurentSeries ℚ) * j ^ (s - i) := by
  rw [coe_factor, term, PowerSeries.coe_mul, PowerSeries.coe_mul,
    PowerSeries.coe_pow, PowerSeries.coe_pow, PowerSeries.coe_pow]
  change Δ ^ i * (Q ^ (a + 3 * (s - i)) * R ^ b) = _
  rw [pow_add, pow_mul Q, ← j_mul_delta, mul_pow]
  calc
    _ = Q ^ a * R ^ b * Δ ^ (s - i + i) * j ^ (s - i) := by rw [pow_add Δ]; ring
    _ = _ := by rw [Nat.sub_add_cancel hi]

theorem evaluate_homogeneous (a b s : ℕ) (c : ℕ → ℚ) :
    ((∑ i ∈ Finset.range (s + 1), PowerSeries.C (c i) * term a b s i : ℚ⟦X⟧) :
        LaurentSeries ℚ) = (factor a b s : LaurentSeries ℚ) * aeval j (reversePoly s c) := by
  rw [reversePoly, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [PowerSeries.coe_mul, PowerSeries.coe_C,
    coe_term _ _ (Nat.le_of_lt_succ (Finset.mem_range.mp hi)), map_mul, aeval_C,
    LaurentSeries.algebraMap_apply, map_pow, aeval_X, mul_left_comm]

theorem elliptic_delta : (j - 1728) * Δ = R ^ 2 := by
  rw [sub_mul, j_mul_delta, ← discriminant_relation, sub_sub_cancel]

theorem sign_delta (m : ℕ) :
    (-1 : LaurentSeries ℚ) ^ m * M ^ m * Δ ^ m = Q ^ (2 * m) * R ^ m := by
  rw [← mul_pow, ← mul_pow, M_formula, neg_one_mul, ← neg_div, neg_neg,
    div_mul_cancel₀ _ delta_ne_zero, mul_pow, pow_mul]

variable {p : ℕ} [Fact p.Prime]

theorem factor_mem (hp : 11 ≤ p) (a b s : ℕ) : factor a b s ∈ series p :=
  mul_mem (mul_mem (pow_mem e4_mem _) (pow_mem e6_mem _)) (pow_mem (delta_mem hp) _)

theorem normalization (hp : 11 ≤ p) :
    j ^ alpha p * (j - 1728) ^ beta p *
      (factor (a4 p) (a6 p) (p / 12) : LaurentSeries ℚ) = (-1) ^ half p * M ^ half p := by
  obtain ⟨_, ha, hb, _, _, hs, _, _⟩ := weight_data hp
  apply mul_right_cancel₀ (pow_ne_zero (half p) delta_ne_zero)
  rw [sign_delta, coe_factor]
  calc
    _ = (j * Δ) ^ alpha p * ((j - 1728) * Δ) ^ beta p * Q ^ a4 p * R ^ a6 p := by
      rw [mul_pow, mul_pow (j - 1728)]
      have h : Δ ^ (p / 12) * Δ ^ half p = Δ ^ alpha p * Δ ^ beta p := by
        rw [← pow_add, ← pow_add, hs, add_comm]
      rw [mul_assoc (_ * _) (Q ^ _ * R ^ _ * _), mul_assoc (Q ^ _ * R ^ _), h]
      ring
    _ = Q ^ (3 * alpha p + a4 p) * R ^ (2 * beta p + a6 p) := by
      rw [j_mul_delta, elliptic_delta, pow_add Q, pow_add R, pow_mul, pow_mul R]
      ring
    _ = _ := by rw [← ha, ← hb]

def IsLift (p : ℕ) [Fact p.Prime] (B : ℚ[X]) : Prop :=
  B ≠ 0 ∧ B.natDegree = p / 12 ∧ B.leadingCoeff = (-1) ^ half p ∧
    (∀ n, B.coeff n ∈ integers p) ∧
    aeval j B = j ^ alpha p * (j - 1728) ^ beta p *
      (expansion p : LaurentSeries ℚ) / M ^ half p

theorem exists_lift (hp : 11 ≤ p) : ∃ B : ℚ[X], IsLift p B := by
  obtain ⟨c, hc, h0, he⟩ := eisenstein_homogeneous hp
  obtain ⟨hd, hl⟩ := degree_reversePoly (p / 12) h0
  have hsg : (-1 : ℚ) ^ half p ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  let B := C ((-1 : ℚ) ^ half p) * reversePoly (p / 12) c
  have hlB : B.leadingCoeff = (-1) ^ half p := by
    unfold B
    rw [leadingCoeff_mul, leadingCoeff_C, hl, mul_one]
  refine ⟨B, ?_, ?_, hlB, ?_, ?_⟩
  · exact leadingCoeff_ne_zero.mp (hlB.trans_ne hsg)
  · unfold B
    rw [natDegree_C_mul hsg, hd]
  · intro n
    unfold B
    rw [coeff_C_mul, coeff_reversePoly]
    apply mul_mem (pow_mem (neg_mem (one_mem _)) _)
    split
    · exact hc _
    · exact zero_mem _
  · unfold B
    rw [map_mul, aeval_C, map_pow, map_neg, map_one, he, evaluate_homogeneous,
      ← mul_assoc, normalization hp]
    apply (eq_div_iff (pow_ne_zero _ M_ne_zero)).mpr
    ring

#print axioms coeff_reversePoly
#print axioms degree_reversePoly
#print axioms coe_factor
#print axioms coe_term
#print axioms evaluate_homogeneous
#print axioms elliptic_delta
#print axioms sign_delta
#print axioms factor_mem
#print axioms normalization
#print axioms exists_lift

end DyadicNine.Hasse
end

