module

public import DyadicNine.PoleRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The grade formula for the rational layers follows by Taylor translation.
The natural number multiplier has no denominator and the factor 2 is
kept in the translation parameter.
-/

@[expose] public noncomputable section
open Polynomial Finset

namespace DyadicNine.Pole

variable {F L : Type*} [Field F] [Field L] {n i : ℕ} {P : F[X]}

/-- The integral factor in the translation coefficient. -/
def multiplier (n i : ℕ) : ℕ := i.choose n * (8 - n).descFactorial (i - n)

theorem translated_hasse [Algebra F L] (hP : P.natDegree ≤ 8) (r : F) (y : L) (n : ℕ) :
    aeval (algebraMap F L r + y) (hasseDeriv n P) =
      ∑ i ∈ range 9, (i.choose n : L) *
        algebraMap F L ((hasseDeriv i P).eval r) * y ^ (i - n) := by
  have ht : ((taylor r P).map (algebraMap F L)).natDegree < 9 := by
    apply natDegree_map_le.trans_lt
    rw [natDegree_taylor]
    exact Nat.lt_succ_of_le hP
  rw [← eval_map_algebraMap, ← hasseDeriv_map, ← taylor_coeff, add_comm,
    ← taylor_taylor, ← map_taylor, taylor_coeff, hasseDeriv_apply,
    sum_over_range' _ (by simp) 9 ht, eval_finsetSum]
  simp only [eval_monomial, coeff_map, taylor_coeff]

theorem jet_hasse [Algebra F L] [CharZero L] (B H z : L) (P : F[X]) (hn : n ≤ 8) :
    JetConnection.jet B H z n P =
      B * H ^ n / ((8 : ℕ).descFactorial n : L) * aeval z (hasseDeriv n P) := by
  rw [JetConnection.jet_apply, ← factorial_smul_hasseDeriv, LinearMap.smul_apply,
    nsmul_eq_mul, map_mul, aeval_natCast, JetConnection.scale, JetConnection.denom, Nat.cast_mul]
  have h₁ : (n.factorial : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h₂ : ((8 : ℕ).descFactorial n : L) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hn).ne'
  field_simp

theorem translate_summand [CharZero L] (B t H p w x : L) (hn : n ≤ 8) (hi : i ≤ 8) :
    p ^ n * (B * (t * H) ^ n / ((8 : ℕ).descFactorial n : L) *
      ((i.choose n : L) * x * (H * (p * w)) ^ (i - n))) =
    p ^ i * (multiplier n i : L) * B * t ^ n * w ^ (i - n) *
      (H ^ i / ((8 : ℕ).descFactorial i : L) * x) := by
  by_cases hni : n ≤ i
  · have hp : p ^ i = p ^ n * p ^ (i - n) := by rw [← pow_add, Nat.add_sub_of_le hni]
    have ht : H ^ i = H ^ n * H ^ (i - n) := by rw [← pow_add, Nat.add_sub_of_le hni]
    have h₁ : ((8 : ℕ).descFactorial n : L) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hn).ne'
    have h₂ : ((8 - n : ℕ).descFactorial (i - n) : L) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
    rw [hp, ht, multiplier, Nat.cast_mul, ← Nat.descFactorial_mul_descFactorial hni, Nat.cast_mul]
    simp only [mul_pow]
    field_simp
  · simp [multiplier, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hni)]

/-- Extension of the n-th scaled jet as a sum of powers p^i times the rational layers. -/
theorem translate_jet [Algebra F L] [CharZero F] [CharZero L]
    (hP : P.natDegree ≤ 8) (H r : F) (B t p w : L) (hn : n ≤ 8) :
    let φ := algebraMap F L
    p ^ n * JetConnection.jet B (t * φ H) (φ r + φ H * (p * w)) n P =
      ∑ i ∈ Icc n 8, p ^ i * (multiplier n i : L) * B * t ^ n * w ^ (i - n) *
        φ (JetConnection.jet (K := F) 1 H r i P) := by
  dsimp only
  have hsub : Icc n 8 ⊆ range 9 :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2)
  rw [jet_hasse _ _ _ P hn, translated_hasse hP, mul_sum, mul_sum,
    sum_subset hsub]
  · refine sum_congr rfl fun i hi => ?_
    have hi8 : i ≤ 8 := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [jet_hasse _ _ _ P hi8, coe_aeval_eq_eval, one_mul, map_mul, map_div₀, map_pow, map_natCast]
    exact translate_summand _ _ _ _ _ _ hn hi8
  · intro i hi hni
    have hlt : i < n := by
      rw [mem_range] at hi
      rw [mem_Icc] at hni
      omega
    simp [multiplier, Nat.choose_eq_zero_of_lt hlt]

section Coordinates

variable {K : Type*} [Field K] {d : ℕ}

/-- Matrix coefficients grouped in nine blocks, each written in increasing powers of j. -/
def pack (K : Type*) [Field K] (d : ℕ) :
    ((Fin 9 × Fin d) → K) ≃ₗ[K] (Fin 9 → degreeLT K d) where
  toFun v i := (degreeLTEquiv K d).symm fun k => v (i,k)
  invFun w ik := degreeLTEquiv K d (w ik.1) ik.2
  left_inv v := by funext ik; simp
  right_inv w := by funext i; simp
  map_add' v w := by
    funext i
    exact map_add (degreeLTEquiv K d).symm (fun k => v (i,k)) (fun k => w (i,k))
  map_smul' a v := by
    funext i
    exact map_smul (degreeLTEquiv K d).symm a (fun k => v (i,k))

theorem pack_coeff (v : (Fin 9 × Fin d) → K) (i : Fin 9) (k : Fin d) :
    ((pack K d v i).val).coeff k = v (i,k) :=
  congrFun ((degreeLTEquiv K d).apply_symm_apply (fun l => v (i,l))) k

variable [Algebra K F]

theorem joint_pack (f : ℕ → (Fin 9 → degreeLT K d) →ₗ[K] F) (j : ℕ) :
    LinearMap.range (joint (fun i => (f i).comp (pack K d).toLinearMap) j) =
      LinearMap.range (joint f j) := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    exact ⟨pack K d v, rfl⟩
  · rintro _ ⟨w, rfl⟩
    obtain ⟨v, rfl⟩ := (pack K d).surjective w
    exact ⟨v, rfl⟩

variable [Algebra K[X] F] [IsScalarTower K K[X] F] [Differential F]

theorem columns_degree (a c : F) (v : Fin 9 → degreeLT K d) :
    (columns K d a c v).natDegree ≤ 8 := by
  have h (m : ℕ) : ((JetConnection.act a c)^[m] 1).natDegree ≤ 8 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact JetConnection.degree_act a c ih
  rw [columns, LinearMap.sum_apply]
  apply natDegree_sum_le_of_forall_le
  intro i _
  rw [LinearMap.smulRight_apply]
  exact (natDegree_smul_le _ _).trans (h i)

/-- The homogeneous jet is a sum of terms through the very same layers used by columns_rank. -/
theorem column_grades [Algebra F L] [CharZero F] [CharZero L]
    (a c H r : F) (B t p w : L) (v : Fin 9 → degreeLT K d)
    (hn : n ≤ 8) :
    let φ := algebraMap F L
    p ^ n * JetConnection.jet B (t * φ H) (φ r + φ H * (p * w)) n (columns K d a c v) =
      ∑ i ∈ Icc n 8, p ^ i * (multiplier n i : L) * B * t ^ n * w ^ (i - n) *
        φ (layers K d a c H r i v) :=
  translate_jet (columns_degree a c v) H r B t p w hn

end Coordinates

#print axioms translated_hasse
#print axioms jet_hasse
#print axioms translate_summand
#print axioms translate_jet
#print axioms pack_coeff
#print axioms joint_pack
#print axioms columns_degree
#print axioms column_grades

end DyadicNine.Pole
end
