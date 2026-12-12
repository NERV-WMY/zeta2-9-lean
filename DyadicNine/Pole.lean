module

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic.Ring

/-!
The local cancellation at odd primes follows by Gauss's lemma.
The Taylor expansion is taken in the outer polynomial variable.
-/

@[expose] public noncomputable section
open Polynomial

namespace DyadicNine.Pole

variable {A : Type*} [CommRing A] {F : Type*} [Field F] [Algebra A F]
  {g h : A} {P Q : A[X]} {n m : ℕ}

/-- Evaluation of the Hasse derivative at the indicated fraction. -/
def jet (F : Type*) [Field F] [Algebra A F] (g h : A) (P : A[X]) (n : ℕ) : F :=
  (hasseDeriv n (P.map (algebraMap A F))).eval (algebraMap A F g / algebraMap A F h)

/-- The numerator after multiplying the evaluation by the denominator to power m. -/
def numerator (g h : A) (P : A[X]) (m : ℕ) : A :=
  ∑ i ∈ P.support, P.coeff i * g ^ i * h ^ (m - i)

theorem linear_primitive (hc : IsCoprime g h) : (C h * X - C g).IsPrimitive := by
  intro a ha
  have hd := (C_dvd_iff_dvd_coeff _ _).mp ha
  exact hc.isUnit_of_dvd' (by simpa using hd 0) (by simpa using hd 1)

theorem natDegree_linear (hh : h ≠ 0) : (C h * X - C g).natDegree = 1 := by
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_C_mul_X h hh]
  rw [natDegree_C, natDegree_C_mul_X h hh]
  exact zero_lt_one

theorem pow_dvd_of_vanishing {r : F} {f : F[X]}
    (hz : ∀ i < n, (hasseDeriv i f).eval r = 0) : (X - C r) ^ n ∣ f := by
  have ht : X ^ n ∣ taylor r f :=
    X_pow_dvd_iff.mpr fun i hi => by rw [taylor_coeff, hz i hi]
  obtain ⟨q, hq⟩ := ht
  refine ⟨taylor (-r) q, ?_⟩
  apply taylor_injective r
  rw [hq, taylor_mul, taylor_pow, taylor_X_sub_C, taylor_taylor, add_neg_cancel, taylor_zero]

variable [IsFractionRing A F]

theorem map_den_ne (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
    (hh : h ≠ 0) : algebraMap A F h ≠ 0 :=
  (map_eq_zero_iff _ (IsFractionRing.injective A F)).not.mpr hh

theorem map_linear (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
    (g : A) (hh : h ≠ 0) :
    (C h * X - C g).map (algebraMap A F) =
      C (algebraMap A F h) * (X - C (algebraMap A F g / algebraMap A F h)) := by
  rw [Polynomial.map_sub, Polynomial.map_mul, map_X, map_C, map_C, mul_sub, ← C_mul,
    mul_div_cancel₀ _ (map_den_ne F hh)]

theorem map_numerator (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
    (g : A) (hh : h ≠ 0) (hP : P.natDegree ≤ m) :
    algebraMap A F (numerator g h P m) =
      algebraMap A F h ^ m *
        (P.map (algebraMap A F)).eval (algebraMap A F g / algebraMap A F h) := by
  rw [numerator, map_sum, eval_map, eval₂_eq_sum, sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him := (le_natDegree_of_mem_supp i hi).trans hP
  rw [map_mul, map_mul, map_pow, map_pow, div_pow,
    pow_sub₀ _ (map_den_ne F hh) him, div_eq_mul_inv]
  ring

theorem jet_of_factor (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
    (hh : h ≠ 0) (he : P = (C h * X - C g) ^ n * Q) :
    jet F g h P n = algebraMap A F h ^ n *
      (Q.map (algebraMap A F)).eval (algebraMap A F g / algebraMap A F h) := by
  rw [jet, ← taylor_coeff, he, Polynomial.map_mul, Polynomial.map_pow, map_linear F g hh,
    taylor_mul, taylor_pow, taylor_mul, taylor_C, taylor_X_sub_C, mul_pow, mul_assoc,
    ← C_pow, coeff_C_mul, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, taylor_coeff_zero]

variable [IsGCDMonoid A]

theorem linear_pow_primitive (hc : IsCoprime g h) (n : ℕ) :
    ((C h * X - C g) ^ n).IsPrimitive := by
  let : NormalizedGCDMonoid A := Nonempty.some inferInstance
  induction n with
  | zero => rw [pow_zero]; exact isPrimitive_one
  | succ n ih => rw [pow_succ]; exact ih.mul (linear_primitive hc)

variable [IsDomain A]

/-- Descent of the power of the coprime linear factor from the fraction field. -/
theorem linear_pow_dvd (hc : IsCoprime g h) (hh : h ≠ 0)
    (hd : (X - C (algebraMap A F g / algebraMap A F h)) ^ n ∣ P.map (algebraMap A F)) :
    (C h * X - C g) ^ n ∣ P := by
  apply (linear_pow_primitive hc n).dvd_of_fraction_map_dvd_fraction_map (K := F)
  rw [Polynomial.map_pow, map_linear F g hh, mul_pow]
  have hu : IsUnit (C (algebraMap A F h) ^ n) :=
    ((isUnit_iff_ne_zero.mpr (map_den_ne F hh)).map C).pow n
  simpa only [one_mul] using mul_dvd_mul (isUnit_iff_dvd_one.mp hu) hd

theorem linear_pow_dvd_of_jets (hc : IsCoprime g h) (hh : h ≠ 0)
    (hz : ∀ i < n, jet F g h P i = 0) : (C h * X - C g) ^ n ∣ P :=
  linear_pow_dvd (F := F) hc hh (pow_dvd_of_vanishing hz)

omit [IsGCDMonoid A] in
/-- The quotient has outer degree at most m − n, so the n-th jet has two
factors of h per vanishing order after clearing the original denominator. -/
theorem jet_cancellation (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
    (hh : h ≠ 0) (hP : P.natDegree ≤ m) (hn : n ≤ m)
    (hd : (C h * X - C g) ^ n ∣ P) :
    ∃ b : A, algebraMap A F h ^ m * jet F g h P n =
      algebraMap A F h ^ (2 * n) * algebraMap A F b := by
  obtain ⟨Q, hQ⟩ := hd
  have hdeg : Q.natDegree ≤ m - n := by
    by_cases h0 : Q = 0
    · simp [h0]
    have hl : C h * X - C g ≠ 0 := by
      intro he
      have ha := natDegree_linear (g := g) hh
      simp [he] at ha
    rw [hQ, natDegree_mul (pow_ne_zero _ hl) h0, natDegree_pow,
      natDegree_linear hh, mul_one] at hP
    omega
  refine ⟨numerator g h Q (m - n), ?_⟩
  rw [jet_of_factor F hh hQ, map_numerator F g hh hdeg, ← mul_assoc, ← mul_assoc,
    ← pow_add, ← pow_add, show 2 * n + (m - n) = m + n by omega]

theorem of_multiplicity (hc : IsCoprime g h) (hh : h ≠ 0)
    (hP : P.natDegree ≤ m) (hn : n ≤ m)
    (hm : n ≤ rootMultiplicity (algebraMap A F g / algebraMap A F h) (P.map (algebraMap A F))) :
    (C h * X - C g) ^ n ∣ P ∧
    ∃ b : A, algebraMap A F h ^ m * jet F g h P n =
      algebraMap A F h ^ (2 * n) * algebraMap A F b := by
  have hd := linear_pow_dvd (P := P) (F := F) hc hh
    ((pow_dvd_pow _ hm).trans (pow_rootMultiplicity_dvd _ _))
  exact ⟨hd, jet_cancellation F hh hP hn hd⟩

#print axioms linear_primitive
#print axioms natDegree_linear
#print axioms pow_dvd_of_vanishing
#print axioms map_den_ne
#print axioms map_linear
#print axioms map_numerator
#print axioms jet_of_factor
#print axioms linear_pow_primitive
#print axioms linear_pow_dvd
#print axioms linear_pow_dvd_of_jets
#print axioms jet_cancellation
#print axioms of_multiplicity

end DyadicNine.Pole
end
