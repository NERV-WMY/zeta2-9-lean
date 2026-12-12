module

public import DyadicNine.HasseRows
public import Mathlib.Data.Matrix.Mul

/-!
The homogeneous row decomposition at every Laurent coefficient, with
an explicit rational linear functional on the appropriate layer.
-/

@[expose] public noncomputable section
namespace DyadicNine.Hasse

open Ramanujan Pole Polynomial Module
local notation "L" => LaurentSeries ℚ

def weight (p : ℕ) (h : ℚ[X]) (n i : ℕ) : L :=
  (multiplier n i : L) * M ^ 4 * M⁻¹ ^ n * (xi p h / 2) ^ (i - n)

variable {p d : ℕ} {h : ℚ[X]}

theorem weight_local [Fact p.Prime] (hp : 11 ≤ p) (hx : xi p h ∈ regular p) (n i : ℕ) :
    weight p h n i ∈ localSeries p := by
  have hhalf : xi p h / 2 ∈ localSeries p := by
    rw [div_eq_mul_inv]
    exact mul_mem (regular_le hx) (small_inv_local hp 2 (by decide))
  exact mul_mem (mul_mem (mul_mem (natCast_mem _ _) (pow_mem M_local 4))
    (pow_mem (regular_le (inv_M_regular hp)) n)) (pow_mem hhalf _)

theorem coeff_scale (p n : ℕ) (f : L) (k : ℤ) :
    ((p : L) ^ n * f).coeff k = (p : ℚ) ^ n * f.coeff k := by
  have hc : algebraMap ℚ L ((p : ℚ) ^ n) = (p : L) ^ n := by rw [map_pow, map_natCast]
  rw [← hc, LaurentSeries.algebraMap_apply, HahnSeries.C_apply,
    HahnSeries.single_zero_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

theorem valuation_nonneg [Fact p.Prime] {x : ℚ} (hx : x ∈ integers p) :
    0 ≤ padicValRat p x := by
  rw [padicValRat_def, multiplicity_eq_zero_of_not_dvd (mem_integers.mp hx), Nat.cast_zero,
    sub_zero]
  exact Int.natCast_nonneg _

theorem pack_integral [Fact p.Prime] {v : (Fin 9 × Fin d) → ℚ} (hv : ∀ i, v i ∈ integers p) :
    IntegralVector p (pack ℚ d v) := by
  intro i n
  by_cases h : n < d
  · rw [pack_coeff v i ⟨n, h⟩]
    exact hv _
  · have he := mem_degreeLT.mp (pack ℚ d v i).property
    rw [coeff_eq_zero_of_degree_lt (he.trans_le (by exact_mod_cast le_of_not_gt h))]
    exact zero_mem _

theorem basis_integral [Fact p.Prime] (a : Fin 9 × Fin d) :
    IntegralVector p (pack ℚ d (Pi.single a 1)) := by
  apply pack_integral
  intro i
  rw [Pi.single_apply]
  split
  · exact one_mem _
  · exact zero_mem _

variable (F : Type*) [Field F] [Algebra ℚ[X] F] [IsFractionRing ℚ[X] F]
  [Algebra ℚ F] [IsScalarTower ℚ ℚ[X] F]

def extract (w : L) (k : ℤ) : F →ₗ[ℚ] ℚ where
  toFun y := (w * embed F y).coeff k
  map_add' y z := by rw [map_add, mul_add, HahnSeries.coeff_add]
  map_smul' a y := by
    rw [Algebra.smul_def, map_mul, RingHom.map_rat_algebraMap, mul_left_comm,
      LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.single_zero_mul_eq_smul,
      HahnSeries.coeff_smul]
    rfl

def packed (p : ℕ) (h : ℚ[X]) (d i : ℕ) :
    ((Fin 9 × Fin d) → ℚ) →ₗ[ℚ] F :=
  (graded F p h d i).comp (pack ℚ d).toLinearMap

theorem packed_joint (p : ℕ) (h : ℚ[X]) (d l : ℕ) :
    LinearMap.range (joint (packed F p h d) l) = LinearMap.range (joint (graded F p h d) l) :=
  joint_pack _ _

def gradeRow (p : ℕ) (h : ℚ[X]) (d n i : ℕ) (k : ℤ) : (Fin 9 × Fin d) → ℚ :=
  fun a => extract F (weight p h n i) k (packed F p h d i (Pi.single a 1))

theorem grade_dot (p : ℕ) (h : ℚ[X]) (n i : ℕ) (k : ℤ) (v : (Fin 9 × Fin d) → ℚ) :
    gradeRow F p h d n i k ⬝ᵥ v =
      extract F (weight p h n i) k (packed F p h d i v) := by
  have hsum : ∑ a, v a • (Pi.single a 1 : (Fin 9 × Fin d) → ℚ) = v := by
    funext b
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [← hsum, map_sum, map_sum]
  rw [dotProduct]
  exact Finset.sum_congr rfl fun a _ => by rw [map_smul, map_smul, smul_eq_mul, mul_comm]; rfl

theorem grade_factors (p : ℕ) (h : ℚ[X]) (n i : ℕ) (k : ℤ)
    {v : (Fin 9 × Fin d) → ℚ} (hv : packed F p h d i v = 0) :
    gradeRow F p h d n i k ⬝ᵥ v = 0 := by
  rw [grade_dot, hv, map_zero]

theorem grade_integral [Fact p.Prime] (hp : 11 ≤ p) (ha : approximation p h ∈ regular p)
    (hx : xi p h ∈ regular p) (n : ℕ) {i : ℕ} (hi : i ≤ 8) (k : ℤ)
    (a : Fin 9 × Fin d) : 0 ≤ padicValRat p (gradeRow F p h d n i k a) := by
  apply valuation_nonneg
  exact DeltaIntegral.mem_coeffs.mp
    (mul_mem (weight_local hp hx n i) (graded_local F hp ha (basis_integral a) hi)) k

attribute [local instance] diff

def jetSeries (n : ℕ) (v : (Fin 9 × Fin d) → ℚ) : L :=
  letI := (embed F).toAlgebra
  let φ := algebraMap ℚ[X] F
  JetConnection.jet (M ^ 4) (M⁻¹ * (j * (j - 1728))) (j * (j - 1728) * u / 2) n
    (columns ℚ d (φ A) (φ C₀) (pack ℚ d v))

variable [CharZero F]

theorem homogeneous_row (hp : 11 ≤ p) (h : ℚ[X]) {n : ℕ} (hn : n ≤ 8) (k : ℤ)
    (v : (Fin 9 × Fin d) → ℚ) :
    (p : ℚ) ^ n * (jetSeries F n v).coeff k =
      ∑ i ∈ Finset.Icc n 8, (p : ℚ) ^ i * (gradeRow F p h d n i k ⬝ᵥ v) := by
  rw [← coeff_scale, jetSeries, graded_translation F hp h _ hn, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [grade_dot]
  have hfac (x : L) :
      (p : L) ^ i * (multiplier n i : L) * M ^ 4 * M⁻¹ ^ n * (xi p h / 2) ^ (i - n) * x =
        (p : L) ^ i * (weight p h n i * x) := by simp only [weight, mul_assoc]
  rw [hfac, coeff_scale]
  rfl

theorem homogeneous_entry (hp : 11 ≤ p) (h : ℚ[X]) {n : ℕ} (hn : n ≤ 8) (k : ℤ)
    (a : Fin 9 × Fin d) :
    (p : ℚ) ^ n * (jetSeries F n (Pi.single a 1)).coeff k =
      ∑ i ∈ Finset.Icc n 8, (p : ℚ) ^ i * gradeRow F p h d n i k a := by
  simpa only [dotProduct_single_one] using homogeneous_row F hp h hn k (Pi.single a 1)

theorem ranked_rows [Fact p.Prime] (hp : 11 ≤ p) :
    ∃ B : ℚ[X], IsLift p B ∧ ∃ N : ℕ, let h := shift B p N
      Good T h ∧ h.natDegree = p / 12 ∧ h.leadingCoeff = (-1) ^ half p ∧
      (∀ n, h.coeff n ∈ integers p) ∧ approximation p h ∈ regular p ∧ xi p h ∈ regular p ∧
      (∀ d n i : ℕ, i ≤ 8 → ∀ k a, 0 ≤ padicValRat p (gradeRow F p h d n i k a)) ∧
      ∀ d l : ℕ, l ≤ 9 →
        (finrank ℚ (LinearMap.range (joint (packed F p h d) l)) : ℤ) ≤
          ∑ n ∈ Finset.range l,
            max ((d : ℤ) + 8 - n + (8 - 2 * (n : ℤ)) * ((p / 12 : ℕ) : ℤ)) 0 := by
  obtain ⟨B, hb, N, hg, hd, hl, hc, ha, hx, hr⟩ := ranked_lift F hp
  refine ⟨B, hb, N, hg, hd, hl, hc, ha, hx, fun _ n _ hi => grade_integral F hp ha hx n hi, ?_⟩
  intro d l hle
  rw [packed_joint]
  exact hr d l hle

#print axioms weight_local
#print axioms coeff_scale
#print axioms valuation_nonneg
#print axioms pack_integral
#print axioms basis_integral
#print axioms packed_joint
#print axioms grade_dot
#print axioms grade_factors
#print axioms grade_integral
#print axioms homogeneous_row
#print axioms homogeneous_entry
#print axioms ranked_rows

end DyadicNine.Hasse
end

