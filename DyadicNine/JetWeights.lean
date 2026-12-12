module

public import DyadicNine.JetOrbit
public import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum

/-!
Independence of the nine polynomials and of the inner powers of a
transcendental element.
-/

@[expose] public noncomputable section
namespace DyadicNine.JetConnection

open Polynomial
variable {K : Type*} [Field K] [CharZero K]

theorem power_coefficients {J : K} (hJ : Transcendental ℚ J) {d : ℕ} (w : Fin d → ℚ)
    (hw : (∑ i, algebraMap ℚ K (w i) * J^i.val) = 0) (i : Fin d) : w i = 0 := by
  let p : ℚ[X] := ∑ j : Fin d, C (w j) * X^j.val
  have hp : p = 0 := by
    apply transcendental_iff_injective.mp hJ
    simp only [p, map_sum, map_mul, map_pow, aeval_C, aeval_X, map_zero]
    exact hw
  have h := congrArg (fun P : ℚ[X] => P.coeff i.val) hp
  change p.coeff i.val = _ at h
  simp only [p, finsetSum_coeff, C_mul_X_pow_eq_monomial, coeff_monomial, Finsupp.single_apply,
    Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, coeff_zero] at h
  exact h

variable [Differential K] (a c : K)

theorem transform_diagonal_ne (j : Fin 9) :
    (transform a c j.val).val.coeff j.val ≠ 0 := by
  have hj : j.val ≤ 8 := by omega
  rw [transform_coeff _ _ _ hj]
  exact Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hj).ne'

theorem transform_independent :
    LinearIndependent K (fun i : Fin 9 => transform a c i.val) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro w hw i
  by_contra hi
  let s := Finset.univ.filter (fun j => w j ≠ 0)
  have hs : s.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s Fin.val hs
  have hm0 : w m ≠ 0 := (Finset.mem_filter.mp hm).2
  have h : (∑ j : Fin 9, w j * (transform a c j.val).val.coeff m.val) = 0 := by
    have hval := congrArg (fun p : degreeLT K 9 => p.val) hw
    change (↑(∑ j : Fin 9, w j • transform a c j.val) : K[X]) = 0 at hval
    rw [Submodule.coe_sum] at hval
    have hc := congrArg (fun p : K[X] => p.coeff m.val) hval
    simpa only [finsetSum_coeff, Submodule.coe_smul_of_tower, smul_eq_C_mul, coeff_C_mul,
      coeff_zero] using hc
  rw [Finset.sum_eq_single m] at h
  · exact mul_ne_zero hm0 (transform_diagonal_ne a c m) h
  · intro j _ hj
    by_cases hz : w j = 0
    · rw [hz, zero_mul]
    have hl := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
    have hlt : j.val < m.val := lt_of_le_of_ne hl (mt Fin.ext hj)
    rw [coeff_eq_zero_of_natDegree_lt ((transform_degree a c j.val).trans_lt hlt), mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

#print axioms power_coefficients
#print axioms transform_diagonal_ne
#print axioms transform_independent

end DyadicNine.JetConnection
end
