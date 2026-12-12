module

public import DyadicNine.DuplicationSystem
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
Coefficient induction for the duplication identities. The second
coefficient is supplied explicitly because of the resonance at two.
-/

@[expose] public noncomputable section
namespace DyadicNine.Duplication

open PowerSeries
open scoped PowerSeries

def euler : Derivation ℤ ℚ⟦X⟧ ℚ⟦X⟧ :=
  (X : ℚ⟦X⟧) • ((PowerSeries.derivative (R := ℚ)).restrictScalars ℤ)

theorem coeff_euler (f : ℚ⟦X⟧) (n : ℕ) :
    coeff n (euler f) = n * coeff n f := by
  change coeff n (X * PowerSeries.derivative f) = _
  cases n with
  | zero => simp
  | succ n =>
    rw [mul_comm X, ← pow_one (X : ℚ⟦X⟧), coeff_mul_X_pow, coeff_derivative, Nat.cast_succ,
      mul_comm]

def twice : ℚ⟦X⟧ →ₐ[ℚ] ℚ⟦X⟧ := PowerSeries.expand 2 (by decide)

theorem euler_twice (f : ℚ⟦X⟧) : euler (twice f) = 2 * twice (euler f) := by
  ext n
  rw [coeff_euler, coeff_ofNat_mul, twice, coeff_expand, coeff_expand]
  split
  · next h =>
      have he : (2:ℚ) * ((n/2 : ℕ) : ℚ) = n := by
        exact_mod_cast Nat.mul_div_cancel' h
      rw [coeff_euler, ← mul_assoc, he]
  · rw [mul_zero, mul_zero]

theorem coeff_product {n : ℕ} {g : ℚ⟦X⟧} (h : ∀ i < n, coeff i g = 0) (f : ℚ⟦X⟧) :
    coeff n (f*g) = constantCoeff f * coeff n g := by
  rw [coeff_mul, Finset.sum_eq_single (0,n)]
  · rw [coeff_zero_eq_constantCoeff_apply]
  · rintro ⟨i,j⟩ hm hne
    rw [Finset.mem_antidiagonal] at hm
    have hj : j < n := by
      simp only [ne_eq, Prod.mk.injEq] at hne
      dsimp at hm
      omega
    exact mul_eq_zero_of_right _ (h j hj)
  · exact fun h => (h (Finset.mem_antidiagonal.mpr (zero_add n))).elim

theorem coeff_two_mul (f g : ℚ⟦X⟧) :
    coeff 2 (f*g) = constantCoeff f * coeff 2 g +
      coeff 1 f * coeff 1 g + coeff 2 f * constantCoeff g := by
  have h : Finset.antidiagonal (2 : ℕ) = {(0,2),(1,1),(2,0)} := by decide
  rw [coeff_mul, h]
  simp [coeff_zero_eq_constantCoeff, add_assoc]

def Initial (f : ℚ⟦X⟧) (b c : ℚ) : Prop :=
  constantCoeff f = 1 ∧ coeff 1 f = b ∧ coeff 2 f = c

theorem twice_initial {f : ℚ⟦X⟧} {b c : ℚ} (h : Initial f b c) :
    Initial (twice f) 0 b := by
  unfold Initial twice
  rw [constantCoeff_expand, coeff_expand, coeff_expand]
  norm_num [h.1, h.2.1]

variable {P Q R B Q₂ R₂ : ℚ⟦X⟧}

theorem B_initial (hp : Initial P (-24) (-72)) : Initial (2 * twice P - P) 24 24 := by
  have h2 := twice_initial hp
  unfold Initial at *
  rw [map_sub, map_mul, map_ofNat, map_sub, map_sub, coeff_ofNat_mul, coeff_ofNat_mul]
  norm_num [hp.1, hp.2.1, hp.2.2, h2.1, h2.2.1, h2.2.2]

theorem start (hb : Initial B 24 24)
    (hq : Initial Q 240 2160) (hr : Initial R (-504) (-16632))
    (hq₂ : Initial Q₂ 0 240) (hr₂ : Initial R₂ 0 (-504)) (n : ℕ) (hn : n ≤ 2) :
    coeff n (U B Q R) = 0 ∧ coeff n (V B Q Q₂) = 0 ∧ coeff n (W B Q R₂) = 0 := by
  have hb2 : coeff 2 (B^2) = 624 := by
    rw [sq, coeff_two_mul, hb.1, hb.2.1, hb.2.2]
    norm_num
  have hb3 : coeff 2 (B^3) = 1800 := by
    rw [pow_succ B 2, coeff_two_mul, hb2, map_pow, coeff_one_pow, hb.1, hb.2.1, hb.2.2]
    norm_num
  interval_cases n <;>
    norm_num [U, V, W, mul_assoc, map_ofNat, coeff_two_mul, coeff_one_mul, coeff_one_pow,
      coeff_zero_eq_constantCoeff, hb.1, hb.2.1, hb.2.2, hb2, hb3,
      hq.1, hq.2.1, hq.2.2, hr.1, hr.2.1, hr.2.2, hq₂.1, hq₂.2.1, hq₂.2.2,
      hr₂.1, hr₂.2.1, hr₂.2.2]

theorem vanishing {u v w : ℚ⟦X⟧} (hb : constantCoeff B = 1) (hp : constantCoeff P = 1)
    (hq : constantCoeff Q = 1)
    (h₁ : 12 * euler u = (6*P-12*B)*u - 3*(4*B^2-Q)*v)
    (h₂ : 6 * euler v = 2*u + (2*P+7*B)*v - 2*w)
    (h₃ : 4 * euler w =
      4*B*u + ((-9)*B^2+3*Q-2*v)*v + 2*(P+B)*w)
    (hstart : ∀ n ≤ 2, coeff n u = 0 ∧ coeff n v = 0 ∧ coeff n w = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  have hv : constantCoeff v = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (hstart 0 (by decide)).2.1
  have he (n : ℕ) : coeff n u = 0 ∧ coeff n v = 0 ∧ coeff n w = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hs : n ≤ 2
      · exact hstart n hs
      have cu := coeff_product (g := u) (n := n) (fun i hi => (ih i hi).1)
      have cv := coeff_product (g := v) (n := n) (fun i hi => (ih i hi).2.1)
      have cw := coeff_product (g := w) (n := n) (fun i hi => (ih i hi).2.2)
      have h1 := congrArg (coeff n) h₁
      have h2 := congrArg (coeff n) h₂
      have h3 := congrArg (coeff n) h₃
      rw [coeff_ofNat_mul, coeff_euler, map_sub, cu, cv] at h1
      rw [coeff_ofNat_mul, coeff_euler, map_sub, map_add, cu, cv, cw] at h2
      rw [coeff_ofNat_mul, coeff_euler, map_add, map_add, cu, cv, cw] at h3
      norm_num [hb, hp, hq, hv, map_ofNat] at h1 h2 h3
      have hn : (2 : ℚ) < n := by exact_mod_cast Nat.lt_of_not_le hs
      refine coefficient_kernel hn ?_ ?_ ?_
      · linear_combination h1
      · linear_combination h2
      · linear_combination h3
  refine ⟨PowerSeries.ext fun n => ?_, PowerSeries.ext fun n => ?_,
    PowerSeries.ext fun n => ?_⟩
  · rw [map_zero]; exact (he n).1
  · rw [map_zero]; exact (he n).2.1
  · rw [map_zero]; exact (he n).2.2

#print axioms coeff_euler
#print axioms euler_twice
#print axioms coeff_product
#print axioms coeff_two_mul
#print axioms twice_initial
#print axioms B_initial
#print axioms start
#print axioms vanishing

end DyadicNine.Duplication
end
