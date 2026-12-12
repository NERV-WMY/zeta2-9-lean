module

public import DyadicNine.HasseGrade
public import DyadicNine.DeltaIntegralRows
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Transport of the grade expansion to the actual doubled-parameter columns.
Both realizations use the polynomial recurrence over ℚ[X], evaluated at
j(q) in the first realization and at J = j(r²) in the second one.
-/

@[expose] public noncomputable section
namespace DyadicNine.HassePair

open Polynomial Differential Ramanujan LevelTwo DoubleParameter JetConnection DeltaIntegral
local notation "L" => LaurentSeries ℚ
attribute [local instance] diffL diffK diffKL diffE
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

abbrev Jets (d : ℕ) := Fin 9 × Fin d
abbrev Alg (d : ℕ) := Fin 3 × Fin (d+12)

variable {d : ℕ}

theorem pack_single (b : Jets d) (i : Fin 9) :
    (Pole.pack ℚ d (Pi.single b 1) i).val = if i = b.1 then X ^ b.2.val else 0 := by
  rcases b with ⟨j, k⟩
  ext m
  by_cases hm : m < d
  · rw [Pole.pack_coeff (Pi.single (j,k) 1) i ⟨m,hm⟩]
    by_cases hi : i = j
    · subst i
      simp [Pi.single_apply, coeff_X_pow, Fin.ext_iff, eq_comm]
    · simp [hi]
  · have he := mem_degreeLT.mp (Pole.pack ℚ d (Pi.single (j,k) 1) i).property
    rw [coeff_eq_zero_of_degree_lt (he.trans_le (by exact_mod_cast le_of_not_gt hm))]
    split
    · rw [coeff_X_pow, ite_eq_right (by omega)]
    · rw [coeff_zero]

theorem row_single (b : Jets d) :
    Pole.row Hasse.T Hasse.A Hasse.C₀ (Pole.pack ℚ d (Pi.single b 1)) =
      C (X ^ b.2.val) * (Pole.rowStep Hasse.T Hasse.A Hasse.C₀)^[b.1.val] 1 := by
  unfold Pole.row
  rw [Finset.sum_eq_single b.1]
  · rw [pack_single, ite_eq_left rfl]
  · intro i _ hi
    rw [pack_single, ite_eq_right hi, map_zero, zero_mul]
  · simp

local instance algJ : Algebra ℚ[X] base := (aeval J : ℚ[X] →ₐ[ℚ] base).toRingHom.toAlgebra

theorem at_J (b : ℚ[X]) : algebraMap ℚ[X] base b = aeval J b := rfl

attribute [local instance] LevelTwo.charL in
theorem compatible_J : Pole.Compatible Hasse.T base := by
  apply Pole.compatible_of_generators
  · rw [at_J, aeval_X, delta_J, at_J, Hasse.T, Pole.elliptic, map_mul, map_sub,
      aeval_X, aeval_C, map_ofNat]
    rfl
  · intro t
    apply (algebraMap base L).injective
    rw [at_J, aeval_C, ← deriv_algebraMap, scaled_D, RingHom.map_rat_algebraMap,
      Derivation.map_algebraMap, mul_zero, map_zero]

theorem iterate_J (i : ℕ) :
    ((Pole.rowStep Hasse.T Hasse.A Hasse.C₀)^[i] 1).map (algebraMap ℚ[X] base) =
      (transform a c i).val := by
  have ha : algebraMap ℚ[X] base Hasse.A = a := by
    rw [at_J, Hasse.A, Riccati.barX, map_add, map_sub, aeval_X, aeval_C, map_ofNat, a]
    ring
  have hc : algebraMap ℚ[X] base Hasse.C₀ = c := by
    rw [at_J, Hasse.C₀, map_mul, aeval_C, map_div₀, map_one, map_ofNat, c]
    ring
  rw [Pole.map_iterate compatible_J, ha, hc]
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', transform_succ, ih]
    rfl

theorem z_dbl : dbl (j * (j - 1728) * u / 2) = z := by
  have hu : dbl u = u₂ := by
    rw [u, map_div₀, map_mul, map_inv₀, u₂, ← half_dbl]
    rfl
  rw [map_div₀, map_mul, map_mul, map_sub, map_ofNat, map_ofNat, hu, z, map_T]

theorem H_dbl : dbl (M⁻¹ * (j * (j - 1728))) = H := by
  rw [map_mul, map_inv₀, map_mul, map_sub, map_ofNat, DoubleParameter.H, map_T,
    div_eq_mul_inv, mul_comm]

theorem aeval_J (b : ℚ[X]) :
    dbl (aeval j b) = algebraMap base L (algebraMap ℚ[X] base b) := by
  rw [at_J]
  induction b using Polynomial.induction_on with
  | C t =>
    rw [aeval_C, aeval_C, RingHom.map_rat_algebraMap]
    exact dblRing.map_rat_algebraMap t
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
  | monomial n t ih =>
    rw [pow_succ, ← mul_assoc]
    conv_lhs => rw [map_mul, map_mul, aeval_X, ih]
    conv_rhs => rw [map_mul, map_mul, aeval_X, map_J]

variable (F : Type*) [Field F] [Algebra ℚ[X] F] [IsFractionRing ℚ[X] F]

theorem aeval_dbl (P : ℚ[X][X]) :
    letI := (Hasse.embed F).toAlgebra
    dbl (aeval (j * (j - 1728) * u / 2) (P.map (algebraMap ℚ[X] F))) =
      aeval z (P.map (algebraMap ℚ[X] base)) := by
  let := (Hasse.embed F).toAlgebra
  induction P using Polynomial.induction_on with
  | C t =>
    rw [map_C, map_C, aeval_C, aeval_C]
    change dbl (Hasse.embed F (algebraMap ℚ[X] F t)) = _
    rw [Hasse.embed_poly]
    exact aeval_J t
  | add P Q hP hQ =>
    rw [Polynomial.map_add, Polynomial.map_add, map_add, map_add, map_add, hP, hQ]
  | monomial n t ih =>
    rw [pow_succ, ← mul_assoc]
    conv_lhs => rw [Polynomial.map_mul, map_X, map_mul, map_mul, aeval_X, ih, z_dbl]
    conv_rhs => rw [Polynomial.map_mul, map_X, map_mul, aeval_X]

theorem jet_dbl (n : ℕ) (P : ℚ[X][X]) :
    letI := (Hasse.embed F).toAlgebra
    dbl (jet (M^4) (M⁻¹ * (j * (j - 1728))) (j * (j - 1728) * u / 2) n
      (P.map (algebraMap ℚ[X] F))) =
      jet b₄ H z n (P.map (algebraMap ℚ[X] base)) := by
  let := (Hasse.embed F).toAlgebra
  rw [jet_apply, jet_apply, iterate_derivative_map, iterate_derivative_map, map_mul,
    aeval_dbl F, scale, scale, map_div₀, map_mul, map_pow, map_pow, H_dbl, map_natCast, b₄]

variable [Algebra ℚ F] [IsScalarTower ℚ ℚ[X] F]
attribute [local instance] Hasse.diff

theorem jet_column (n : Fin 9) (b : Jets d) :
    dbl (Hasse.jetSeries F n.val (Pi.single b 1)) = logs (jetColumn b.1.val b.2.val) n := by
  dsimp only [Hasse.jetSeries]
  rw [← Pole.row_map (Hasse.compatible F), jet_dbl F, row_single,
    Polynomial.map_mul, map_C, map_pow, at_J X, aeval_X, iterate_J, ← smul_eq_C_mul, map_smul,
    jetColumn, nabla, seed_orbit a c g _ (by omega : b.1.val ≤ 8), map_smul, Pi.smul_apply]
  rfl

theorem jet_local (n : Fin 9) (b : Jets d) :
    Hasse.jetSeries F n.val (Pi.single b 1) ∈ laurent := by
  obtain ⟨w, hw, he⟩ := logs_jet b.1.val b.2.val n
  rw [← jet_column F n b] at he
  rwa [← dbl.injective he]

#print axioms pack_single
#print axioms row_single
#print axioms at_J
#print axioms compatible_J
#print axioms iterate_J
#print axioms z_dbl
#print axioms H_dbl
#print axioms aeval_J
#print axioms aeval_dbl
#print axioms jet_dbl
#print axioms jet_column
#print axioms jet_local

end DyadicNine.HassePair
end

