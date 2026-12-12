module

public import DyadicNine.Ramanujan
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.NormNum

/-!
Rational descent of the homogeneous level-one expansion. Projection
onto the weight component precedes the Fourier expansion. A rational
linear retraction of complex numbers acts on the coefficients only
after each product of rational forms has been expanded.
-/

@[expose] public noncomputable section
namespace DyadicNine.EisensteinWeight

open UpperHalfPlane hiding I σ
open ModularForm EisensteinSeries Ramanujan
open scoped PowerSeries MatrixGroups ArithmeticFunction.sigma
set_option maxHeartbeats 800000

def retract : ℂ →ₗ[ℚ] ℚ := (Algebra.linearMap ℚ ℂ).leftInverse

theorem retract_cast (r : ℚ) : retract ((Rat.castHom ℂ) r) = r := by
  have h : Function.Injective (Algebra.linearMap ℚ ℂ) := (algebraMap ℚ ℂ).injective
  exact LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr h) r

theorem retract_mul (c : ℂ) (r : ℚ) :
    retract (c * (Rat.castHom ℂ) r) = retract c * r := by
  have h : c * (Rat.castHom ℂ) r = r • c := by
    rw [mul_comm, Algebra.smul_def]
    rfl
  rw [h, map_smul, smul_eq_mul, mul_comm]

def descend : ℂ⟦X⟧ →+ ℚ⟦X⟧ where
  toFun f := PowerSeries.mk fun n => retract (f.coeff n)
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp

theorem coeff_descend (f : ℂ⟦X⟧) (n : ℕ) :
    (descend f).coeff n = retract (f.coeff n) := by
  change (PowerSeries.mk fun i => retract (f.coeff i)).coeff n = _
  rw [PowerSeries.coeff_mk]

theorem descend_map (f : ℚ⟦X⟧) : descend (PowerSeries.map (Rat.castHom ℂ) f) = f := by
  ext n
  rw [coeff_descend, PowerSeries.coeff_map, retract_cast]

theorem descend_smul_map (c : ℂ) (f : ℚ⟦X⟧) :
    descend (c • PowerSeries.map (Rat.castHom ℂ) f) = PowerSeries.C (retract c) * f := by
  ext n
  rw [coeff_descend, PowerSeries.coeff_smul, smul_eq_mul, PowerSeries.coeff_map,
    retract_mul, PowerSeries.coeff_C_mul]

abbrev Graded := DirectSum ℤ (ModularForm 𝒮ℒ)

def component (k : ℤ) : Graded →+ Graded where
  toFun f := DirectSum.of _ k (f k)
  map_zero' := by rw [DirectSum.zero_apply, map_zero]
  map_add' f g := by rw [DirectSum.add_apply, map_add]

theorem component_of (k : ℤ) (f : ModularForm 𝒮ℒ k) :
    component k (DirectSum.of _ k f) = DirectSum.of _ k f := by
  change DirectSum.of _ k ((DirectSum.of _ k f) k) = _
  rw [DirectSum.of_eq_same]

def grade (d : Fin 2 →₀ ℕ) : ℤ := d 0 • (4 : ℤ) + d 1 • (6 : ℤ)

theorem monomial_eval (d : Fin 2 →₀ ℕ) (c : ℂ) :
    evalE₄E₆ (MvPolynomial.monomial d c) = c •
      ((DirectSum.of (ModularForm 𝒮ℒ) 4 E₄)^d 0 *
       (DirectSum.of (ModularForm 𝒮ℒ) 6 E₆)^d 1) := by
  rw [MvPolynomial.monomial_fin_two, mul_assoc, MvPolynomial.C_mul', map_smul, map_mul,
    map_pow, map_pow, evalE₄E₆_X_zero, evalE₄E₆_X_one]

theorem component_monomial (k : ℤ) (d : Fin 2 →₀ ℕ) (c : ℂ) :
    component k (evalE₄E₆ (MvPolynomial.monomial d c)) =
      if k = grade d then evalE₄E₆ (MvPolynomial.monomial d c) else 0 := by
  rw [monomial_eval, DirectSum.ofPow, DirectSum.ofPow, DirectSum.of_mul_of,
    ← DirectSum.of_smul]
  split
  · rename_i h
    subst k
    exact component_of _ _
  · rename_i h
    unfold grade at h
    simp only [component, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      DirectSum.of_eq_of_ne _ _ _ h, map_zero]

theorem descend_monomial (d : Fin 2 →₀ ℕ) (c : ℂ) :
    descend (qExpansionAlgHom 1 one_pos one_mem_strictPeriods_SL
      (evalE₄E₆ (MvPolynomial.monomial d c))) =
      PowerSeries.C (retract c) * (e4^d 0 * e6^d 1) := by
  rw [monomial_eval, map_smul, map_mul, map_pow, map_pow,
    qExpansionAlgHom_apply, qExpansionAlgHom_apply, ← map_e4, ← map_e6,
    ← map_pow, ← map_pow, ← map_mul, descend_smul_map]

/-- Descent for any level-one form whose Fourier coefficients are rational. -/
theorem homogeneous {k : ℕ} (f : ModularForm 𝒮ℒ k) (F : ℚ⟦X⟧)
    (hf : PowerSeries.map (Rat.castHom ℂ) F = qExpansion 1 f)
    (S : ℚ⟦X⟧ → Prop) (hz : S 0)
    (ha : ∀ u v, S u → S v → S (u+v))
    (hm : ∀ (c : ℚ) (a b : ℕ), 4*a+6*b = k → S (PowerSeries.C c * (e4^a * e6^b))) :
    S F := by
  obtain ⟨p, hp⟩ := evalE₄E₆_surjective (DirectSum.of _ (k:ℤ) f)
  have he : descend (qExpansionAlgHom 1 one_pos one_mem_strictPeriods_SL
      (component k (evalE₄E₆ p))) = F := by
    rw [hp, component_of, qExpansionAlgHom_apply, ← hf, descend_map]
  rw [← he, p.as_sum, map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_induction _ S ha hz
  intro d _
  rw [component_monomial]
  split
  · rename_i h
    rw [descend_monomial]
    apply hm
    unfold grade at h
    simp only [nsmul_eq_mul] at h
    omega
  · rw [map_zero, map_zero]
    exact hz

def series (k : ℕ) : ℚ⟦X⟧ := eisenstein (-(2*k/bernoulli k)) (k-1)

theorem map_series {k : ℕ} (hk : 3 ≤ k) (he : Even k) :
    PowerSeries.map (Rat.castHom ℂ) (series k) = qExpansion 1 (E hk) := by
  ext n
  rw [PowerSeries.coeff_map, series, coeff_eisenstein, E_qExpansion_coeff hk he]
  split <;> simp

theorem series_homogeneous {k : ℕ} (hk : 3 ≤ k) (he : Even k)
    (S : ℚ⟦X⟧ → Prop) (hz : S 0)
    (ha : ∀ u v, S u → S v → S (u+v))
    (hm : ∀ (c : ℚ) (a b : ℕ), 4*a+6*b = k → S (PowerSeries.C c * (e4^a * e6^b))) :
    S (series k) := homogeneous (E hk) _ (map_series hk he) S hz ha hm

#print axioms retract_cast
#print axioms retract_mul
#print axioms coeff_descend
#print axioms descend_map
#print axioms descend_smul_map
#print axioms component_of
#print axioms monomial_eval
#print axioms component_monomial
#print axioms descend_monomial
#print axioms homogeneous
#print axioms map_series
#print axioms series_homogeneous

end DyadicNine.EisensteinWeight
end
