module

public import DyadicNine.HasseRank
public import DyadicNine.DeltaIntegral
import Mathlib.Data.Nat.Prime.Factorial

/-!
Integrality on the polynomial vectors. The Laurent coefficient subring
is stable under the scaled Euler derivative, so all nine columns and
their rational jets have integral coefficients.
-/

@[expose] public noncomputable section
namespace DyadicNine.Hasse

open Ramanujan LaurentEuler Pole Polynomial Differential
open scoped PowerSeries
local notation "L" => LaurentSeries ℚ

def localSeries (p : ℕ) [Fact p.Prime] := DeltaIntegral.coeffs (integers p)

variable {p : ℕ} [Fact p.Prime]

theorem regular_le : regular p ≤ localSeries p :=
  fun _ hf n => (coeff_regular hf n).1

theorem rational_mem {x : ℚ} (hx : x ∈ integers p) :
    algebraMap ℚ L x ∈ localSeries p := by
  rw [LaurentSeries.algebraMap_apply, ← PowerSeries.coe_C]
  exact regular_le (coe_regular (C_mem hx))

theorem j_local : j ∈ localSeries p := DeltaIntegral.laurent_le _ DeltaIntegral.j_mem

theorem M_local : M ∈ localSeries p := DeltaIntegral.laurent_le _ DeltaIntegral.M_mem

theorem inv_local {n : ℕ} (hn : ¬p ∣ n) : (n : L)⁻¹ ∈ localSeries p := by
  have hn0 : n ≠ 0 := fun h => hn (h.symm ▸ dvd_zero _)
  have hx : (n : ℚ)⁻¹ ∈ integers p := by
    rw [mem_integers, Rat.den_inv_of_ne_zero (Nat.cast_ne_zero.mpr hn0),
      Rat.num_natCast, Int.natAbs_natCast]
    exact hn
  simpa only [map_inv₀, map_natCast] using rational_mem hx

theorem small_inv_local (hp : 11 ≤ p) (n : ℕ) (hn : n ∣ Nat.factorial 8) :
    (n : L)⁻¹ ∈ localSeries p :=
  inv_local fun h => (show ¬p ≤ 8 by omega)
    ((Fact.out : p.Prime).dvd_factorial.mp (dvd_trans h hn))

theorem jet_denom_unit (hp : 11 ≤ p) {n : ℕ} (hn : n ≤ 8) :
    (JetConnection.denom n : L)⁻¹ ∈ localSeries p := by
  have hpr : p.Prime := Fact.out
  apply inv_local
  unfold JetConnection.denom
  intro h
  rcases hpr.dvd_mul.mp h with h | h
  · have := hpr.dvd_factorial.mp h
    omega
  · have hd : p ∣ Nat.factorial 8 := by
      rw [← Nat.factorial_mul_descFactorial hn]
      exact dvd_mul_of_dvd_right h _
    have := hpr.dvd_factorial.mp hd
    omega

theorem deltaJ_local {f : L} (hf : f ∈ localSeries p) : deltaJ f ∈ localSeries p := by
  change aeval j T * M⁻¹ * theta f ∈ localSeries p
  rw [T, elliptic, map_mul, map_sub, aeval_X, aeval_C, map_ofNat, ← div_eq_mul_inv]
  exact mul_mem (DeltaIntegral.laurent_le _ DeltaIntegral.delta_multiplier_mem)
    (DeltaIntegral.theta_mem hf)

def over {K : Type*} [Field K] (S : Subring K) : Subring K[X] where
  carrier := {P | ∀ n, P.coeff n ∈ S}
  zero_mem' n := by rw [coeff_zero]; exact zero_mem _
  one_mem' n := by rw [coeff_one]; split; exact one_mem _; exact zero_mem _
  add_mem' := by
    intro a b ha hb n
    rw [coeff_add]
    exact add_mem (ha n) (hb n)
  neg_mem' := by
    intro a ha n
    rw [coeff_neg]
    exact neg_mem (ha n)
  mul_mem' := by
    intro a b ha hb n
    rw [coeff_mul]
    exact S.sum_mem fun i _ => mul_mem (ha i.1) (hb i.2)

section Over
variable {K : Type*} [Field K] {S : Subring K} {x : K} {P : K[X]}

theorem over_C (hx : x ∈ S) : C x ∈ over S := by
  intro n
  rw [coeff_C]
  split
  · exact hx
  · exact zero_mem _

theorem over_X (S : Subring K) : X ∈ over S := by
  intro n
  rw [coeff_X]
  split
  · exact one_mem _
  · exact zero_mem _

theorem over_derivative (hP : P ∈ over S) : derivative P ∈ over S := by
  intro n
  rw [coeff_derivative]
  exact mul_mem (hP (n + 1)) (add_mem (natCast_mem _ _) (one_mem _))

theorem over_iterate (hP : P ∈ over S) (n : ℕ) : derivative^[n] P ∈ over S := by
  induction n with
  | zero => exact hP
  | succ n ih => rw [Function.iterate_succ_apply']; exact over_derivative ih

theorem over_eval (hP : P ∈ over S) (hx : x ∈ S) : aeval x P ∈ S := by
  rw [coe_aeval_eq_eval, eval_eq_sum_range]
  exact S.sum_mem fun i _ => mul_mem (hP i) (pow_mem hx i)

end Over

variable (F : Type*) [Field F] [Algebra ℚ[X] F] [IsFractionRing ℚ[X] F]

def lattice (p : ℕ) [Fact p.Prime] : Subring F :=
  (localSeries p).comap (embed F)

theorem lattice_poly (b : ℚ[X]) (hb : ∀ i, b.coeff i ∈ integers p) :
    algebraMap ℚ[X] F b ∈ lattice F p := by
  change embed F _ ∈ localSeries p
  rw [embed_poly, aeval_def, eval₂_eq_sum_range]
  exact (localSeries p).sum_mem fun i _ => mul_mem (rational_mem (hb i)) (pow_mem j_local i)

theorem A_mem : algebraMap ℚ[X] F A ∈ lattice F p := by
  change embed F _ ∈ localSeries p
  rw [embed_poly, A, Riccati.barX, map_add, map_sub, aeval_X, aeval_C, map_ofNat]
  exact add_mem j_local (sub_mem j_local (ofNat_mem _ _))

theorem C₀_mem (hp : 11 ≤ p) : algebraMap ℚ[X] F C₀ ∈ lattice F p := by
  change embed F _ ∈ localSeries p
  simp only [embed_poly, C₀, Riccati.potential, Riccati.barX, map_mul, map_add, map_sub, aeval_X,
    aeval_C, map_inv₀, map_neg, map_ofNat, map_one, div_eq_mul_inv]
  have h : j - 1728 ∈ localSeries p := sub_mem j_local (ofNat_mem _ _)
  exact mul_mem (add_mem (add_mem
    (mul_mem (mul_mem h h) (mul_mem (neg_mem (ofNat_mem _ _)) (small_inv_local hp 9 (by decide))))
    (mul_mem (mul_mem j_local j_local)
      (mul_mem (neg_mem (ofNat_mem _ _)) (small_inv_local hp 4 (by decide)))))
    (mul_mem (mul_mem j_local h) (mul_mem (ofNat_mem _ _) (small_inv_local hp 36 (by decide)))))
    (mul_mem (one_mem _) (small_inv_local hp 4 (by decide)))

theorem T_mem : algebraMap ℚ[X] F T ∈ lattice F p := by
  change embed F _ ∈ localSeries p
  rw [embed_T]
  exact mul_mem j_local (sub_mem j_local (ofNat_mem _ _))

theorem center_mem (hp : 11 ≤ p) {h : ℚ[X]} (ha : approximation p h ∈ regular p) :
    center F p h ∈ lattice F p := by
  change embed F _ ∈ localSeries p
  rw [embed_center, div_eq_mul_inv]
  exact mul_mem (mul_mem (mul_mem j_local (sub_mem j_local (ofNat_mem _ _))) (regular_le ha))
    (small_inv_local hp 2 (by decide))

attribute [local instance] diff

theorem over_act (hp : 11 ≤ p) {P : F[X]} (hP : P ∈ over (lattice F p)) :
    JetConnection.act (algebraMap ℚ[X] F A) (algebraMap ℚ[X] F C₀) P ∈ over (lattice F p) := by
  have hmap : mapCoeffs P ∈ over (lattice F p) := by
    intro n
    rw [coeff_mapCoeffs]
    change embed F (fieldDelta F (P.coeff n)) ∈ localSeries p
    rw [embed_delta]
    exact deltaJ_local (hP n)
  have hx := over_X (lattice F p)
  exact add_mem (add_mem hmap (mul_mem (sub_mem
    (add_mem (over_C (C₀_mem F hp)) (mul_mem (over_C (A_mem F)) hx))
    (pow_mem hx 2)) (over_derivative hP)))
    (mul_mem (mul_mem (over_C (ofNat_mem _ _)) hx) hP)

theorem over_column (hp : 11 ≤ p) (i : ℕ) :
    (JetConnection.act (algebraMap ℚ[X] F A) (algebraMap ℚ[X] F C₀))^[i] 1 ∈
      over (lattice F p) := by
  induction i with
  | zero => exact one_mem _
  | succ i ih => rw [Function.iterate_succ_apply']; exact over_act F hp ih

variable [Algebra ℚ F] [IsScalarTower ℚ ℚ[X] F] {d : ℕ}

def IntegralVector (p : ℕ) [Fact p.Prime] (v : Fin 9 → degreeLT ℚ d) : Prop :=
  ∀ i n, (v i).val.coeff n ∈ integers p

theorem over_columns (hp : 11 ≤ p) {v : Fin 9 → degreeLT ℚ d} (hv : IntegralVector p v) :
    columns ℚ d (algebraMap ℚ[X] F A) (algebraMap ℚ[X] F C₀) v ∈ over (lattice F p) := by
  rw [columns, LinearMap.sum_apply]
  apply (over (lattice F p)).sum_mem
  intro i _
  rw [LinearMap.smulRight_apply, smul_eq_C_mul]
  exact mul_mem (over_C (lattice_poly F (v i).val (hv i))) (over_column F hp i.val)

theorem graded_local (hp : 11 ≤ p) {h : ℚ[X]} (ha : approximation p h ∈ regular p)
    {v : Fin 9 → degreeLT ℚ d} (hv : IntegralVector p v) {n : ℕ} (hn : n ≤ 8) :
    embed F (graded F p h d n v) ∈ localSeries p := by
  have hd : (JetConnection.denom n : F)⁻¹ ∈ lattice F p := by
    change embed F _ ∈ localSeries p
    rw [map_inv₀, map_natCast]
    exact jet_denom_unit hp hn
  change graded F p h d n v ∈ lattice F p
  rw [graded, layers, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    JetConnection.jet_apply, JetConnection.scale, one_mul, div_eq_mul_inv]
  exact mul_mem (mul_mem (pow_mem (T_mem F) n) hd)
    (over_eval (over_iterate (over_columns F hp hv) n) (center_mem F hp ha))

#print axioms regular_le
#print axioms rational_mem
#print axioms j_local
#print axioms M_local
#print axioms inv_local
#print axioms small_inv_local
#print axioms jet_denom_unit
#print axioms deltaJ_local
#print axioms over_C
#print axioms over_X
#print axioms over_derivative
#print axioms over_iterate
#print axioms over_eval
#print axioms lattice_poly
#print axioms A_mem
#print axioms C₀_mem
#print axioms T_mem
#print axioms center_mem
#print axioms over_act
#print axioms over_column
#print axioms over_columns
#print axioms graded_local

end DyadicNine.Hasse
end

