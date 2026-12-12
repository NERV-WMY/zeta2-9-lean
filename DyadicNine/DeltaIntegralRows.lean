module

public import DyadicNine.DeltaIntegralWindow
public import DyadicNine.ConcreteCyclicity
public import DyadicNine.JetOrbit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
The coefficient denominators on the algebraic, jet and divided-logarithm
evaluations of the concrete connection. The parameter in the row functions
is r, with q = r².
-/

@[expose] public noncomputable section
namespace DyadicNine.DeltaIntegral

open LaurentEuler LaurentSign Ramanujan LevelTwo OddRanges DoubleParameter JetConnection
open OddRound (l₀ l₁)
open Polynomial

local notation "L" => LaurentSeries ℚ
attribute [local instance] LevelTwo.charL DoubleParameter.diffL
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d i k t p : ℕ} {f g : L} {s y : ℚ} {v : V}

theorem H_eq : H = dbl multiplier := by
  rw [H, map_T, multiplier, map_div₀, map_mul, map_sub, map_ofNat]

theorem step_dbl (f : L) : step₁ (dbl f) = dbl (step₀ f) := by
  rw [step₁, step₀, map_mul, show half (dbl f) = dbl (theta f) from half_expand_two f]

theorem jet_one_zero (n : ℕ) : jet b₄ H z (n+1) (1 : base[X]) = 0 := by
  rw [jet_apply, Function.iterate_succ_apply, derivative_one,
    iterate_derivative_zero, map_zero, mul_zero]

theorem pairing_one_poly (S : L) (n : ℕ) :
    pairing b₄ H z Θ S (n+1) (1 : base[X]) = b₄ * S := by
  induction n with
  | zero => rw [pairing_one, jet_zero, map_one, mul_one]
  | succ n ih => rw [pairing_succ, ih, jet_one_zero, zero_mul, add_zero]

theorem row₀_seed (s : ℚ) : row₀ s (seed base E) = dbl (M^4 * shift s) := by
  rw [row₀, realization_apply]
  change σ₀ (0 : E) + pairing b₄ H z Θ (dbl (shift s)) 9 (1 : base[X]) = _
  rw [map_zero, zero_add, pairing_one_poly _ 8, b₄, map_mul, map_pow]

theorem row₁_seed (s : ℚ) : row₁ s (seed base E) = b₄ * oddShift s := by
  rw [row₁, realization_apply]
  change companion (0 : E) + pairing b₄ H z Θ (oddShift s) 9 (1 : base[X]) = _
  rw [map_zero, zero_add, pairing_one_poly _ 8]

theorem row₀_orbit (s : ℚ) (i : ℕ) :
    row₀ s (nabla^[i] (seed base E)) = dbl (step₀^[i] (M^4 * shift s)) := by
  induction i with
  | zero => exact row₀_seed _
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', row₀_step, ih,
      scaled, H_eq, ← step_dbl]
    rfl

theorem row₁_orbit (s : ℚ) (i : ℕ) :
    row₁ s (nabla^[i] (seed base E)) = step₁^[i] (b₄ * oddShift s) := by
  induction i with
  | zero => exact row₁_seed _
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', row₁_step, ih,
      scaled, H_eq]
    rfl

def jetColumn (i k : ℕ) : V := J^k • nabla^[i] (seed base E)

def algebraicColumn (a k : ℕ) : V := J^k • ((AdjoinRoot.root (CubicCover.cover J))^a, 0)

theorem row₀_jet (s : ℚ) (i k : ℕ) : row₀ s (jetColumn i k) = dbl (firstJet s i k) := by
  rw [jetColumn, map_smul, row₀_orbit, Algebra.smul_def, map_pow, map_J,
    firstJet, map_mul, map_pow]

theorem row₁_jet (s : ℚ) (i k : ℕ) : row₁ s (jetColumn i k) = secondJet s i k := by
  rw [jetColumn, map_smul, row₁_orbit, Algebra.smul_def, map_pow, map_J]
  rfl

theorem row₀_algebraic (s : ℚ) (a k : ℕ) :
    row₀ s (algebraicColumn a k) = dbl (j^k * x^a) := by
  rw [algebraicColumn, map_smul, Algebra.smul_def, map_pow, map_J, row₀, realization_apply]
  change (dbl j)^k * (σ₀ ((AdjoinRoot.root (CubicCover.cover J))^a) +
    pairing b₄ H z Θ (dbl (shift s)) 9 (0 : base[X])) = _
  rw [map_zero, add_zero, map_pow, root₀, map_mul, map_pow, map_pow]

theorem row₁_algebraic (s : ℚ) (a k : ℕ) :
    row₁ s (algebraicColumn a k) = (dbl j)^k * (sign ((dual x)^a) - (dual x)^a) := by
  rw [algebraicColumn, map_smul, Algebra.smul_def, map_pow, map_J, row₁, realization_apply]
  change (dbl j)^k * (companion ((AdjoinRoot.root (CubicCover.cover J))^a) +
    pairing b₄ H z Θ (oddShift s) 9 (0 : base[X])) = _
  rw [map_zero, add_zero, companion, LinearMap.sub_apply, AlgHom.toLinearMap_apply,
    AlgHom.toLinearMap_apply, ← swap, map_pow σ₁, root₁]

theorem logs_algebraic (a k : ℕ) : logs (algebraicColumn a k) = 0 := by
  rw [algebraicColumn, map_smul]
  change J^k • evaluate b₄ H z (0 : degreeLT base 9) = _
  rw [map_zero, smul_zero]

def Doubled (f : L) : Prop := ∃ g ∈ laurent, dbl g = f

theorem Doubled.zero : Doubled 0 := ⟨0, laurent.zero_mem, map_zero _⟩

theorem Doubled.add (hf : Doubled f) (hg : Doubled g) : Doubled (f + g) := by
  obtain ⟨f, hf, rfl⟩ := hf
  obtain ⟨g, hg, rfl⟩ := hg
  exact ⟨f + g, laurent.add_mem hf hg, map_add _ _ _⟩

theorem Doubled.mul (hf : Doubled f) (hg : Doubled g) : Doubled (f * g) := by
  obtain ⟨f, hf, rfl⟩ := hf
  obtain ⟨g, hg, rfl⟩ := hg
  exact ⟨f * g, laurent.mul_mem hf hg, map_mul _ _ _⟩

theorem Doubled.half (hf : Doubled f) : Doubled (Θ f) := by
  obtain ⟨f, hf, rfl⟩ := hf
  exact ⟨theta f, theta_mem hf, (half_expand_two f).symm⟩

theorem Doubled.mem (hf : Doubled f) : f ∈ laurent := by
  obtain ⟨f, hf, rfl⟩ := hf
  exact dbl_mem hf

theorem logs_seed (u : Fin 9) : Doubled (logs (seed base E) u) := by
  change Doubled (jet b₄ H z u.val (1 : base[X]))
  cases u.val with
  | zero =>
    rw [jet_zero, map_one, mul_one]
    exact ⟨M^4, laurent.pow_mem M_mem 4, map_pow _ _ _⟩
  | succ i =>
    rw [jet_one_zero]
    exact Doubled.zero

theorem logs_orbit (i : ℕ) (u : Fin 9) : Doubled (logs (nabla^[i] (seed base E)) u) := by
  induction i generalizing u with
  | zero => exact logs_seed u
  | succ i ih =>
    rw [Function.iterate_succ_apply', logs_step, Pi.smul_apply, smul_eq_mul, JetSpan.step]
    refine Doubled.mul ⟨multiplier, delta_multiplier_mem, H_eq.symm⟩ ((ih u).half.add ?_)
    unfold JetSpan.shift
    split
    · exact ih _
    exact Doubled.zero

theorem logs_jet (i k : ℕ) (u : Fin 9) : Doubled (logs (jetColumn i k) u) := by
  rw [jetColumn, map_smul, Pi.smul_apply, Algebra.smul_def, map_pow, map_J]
  exact Doubled.mul ⟨j^k, laurent.pow_mem j_mem k, map_pow _ _ _⟩ (logs_orbit i u)

theorem cleared_of_mem (d : ℕ) (s : ℚ) (hf : f ∈ laurent) (n : ℤ) :
    Cleared d s (f.coeff n) := by
  have hd : (f.coeff n).den ∣ 1 := den_dvd_of_scaled (by
    rw [Nat.cast_one, one_mul]
    exact mem_coeffs.mp hf _)
  exact ⟨0, hd.trans (one_dvd _)⟩

theorem scaled_dual (a : ℕ) (n : ℤ) : Scaled n (2 ^ (12*a)) ((dual x)^a) := by
  have he : ((↑(2 ^ (12*a) : ℕ) : ℚ) • (dual x)^a) = (x⁻¹)^a := by
    rw [← HahnSeries.C_mul_eq_smul, pow_mul, Nat.cast_pow, map_pow, ← mul_pow]
    have ht : (HahnSeries.C (Γ := ℤ) (↑(2 ^ 12 : ℕ) : ℚ) : L) = 4096 := by
      rw [show (↑(2 ^ 12 : ℕ) : ℚ) = 4096 by norm_num, map_ofNat]
    rw [ht, dual, one_div, mul_inv, mul_inv_cancel_left₀ (by norm_num : (4096 : L) ≠ 0)]
  unfold Scaled
  rw [he]
  exact through_of_mem (laurent.pow_mem x_inv_mem _) _

theorem row₁_algebraic_den (s : ℚ) (a k : ℕ) (n : ℤ) :
    ((row₁ s (algebraicColumn a k)).coeff n).den ∣ 2 ^ (12*a) := by
  rw [row₁_algebraic]
  have h := scaled_dual a (n - ((dbl j)^k).order)
  exact ((h.sign.sub h).mul (laurent.pow_mem (dbl_mem j_mem) k) le_rfl).den_dvd
    (by rw [sub_add_cancel])

def Column (d : ℕ) (v : V) : Prop :=
  (∃ a ≤ 2, ∃ k < d + 12, v = algebraicColumn a k) ∨
  ∃ i ≤ 8, ∃ k < d, v = jetColumn i k

theorem Column.logs_mem (hv : Column d v) (u : Fin 9) : logs v u ∈ laurent := by
  rcases hv with ⟨a, _, k, _, rfl⟩ | ⟨i, _, k, _, rfl⟩
  · rw [logs_algebraic, Pi.zero_apply]
    exact laurent.zero_mem
  exact (logs_jet i k u).mem

theorem Column.first (hv : Column d v) (s : ℚ) (ht : t < l₀ d) :
    Cleared d s ((row₀ s v).coeff (2 * offset d t)) := by
  rcases hv with ⟨a, _, k, _, rfl⟩ | ⟨i, hi, k, hk, rfl⟩
  · rw [row₀_algebraic]
    exact cleared_of_mem d s (dbl_mem (laurent.mul_mem (laurent.pow_mem j_mem k)
      (laurent.pow_mem (power_le x_mem) a))) _
  rw [row₀_jet, dbl, LaurentEuler.coeff_expand]
  exact firstJet_cleared s hi hk ht

theorem Column.second (hv : Column d v) (s : ℚ) (ht : t < l₁ d) :
    Cleared d s ((row₁ s v).coeff (2 * offset d t - 1)) := by
  rcases hv with ⟨a, _, k, _, rfl⟩ | ⟨i, hi, k, hk, rfl⟩
  · exact ⟨12*a, (row₁_algebraic_den _ _ _ _).trans (dvd_mul_right _ _)⟩
  rw [row₁_jet]
  exact secondJet_cleared s hi hk ht

theorem Column.homogeneous (hv : Column d v) (s : ℚ) (u : Fin 9) (n : ℤ) :
    Cleared d s ((logs v u).coeff n) :=
  cleared_of_mem d s (hv.logs_mem u) n

def Entry (d : ℕ) (s : ℚ) (v : V) (y : ℚ) : Prop :=
  (∃ t < l₀ d, y = (row₀ s v).coeff (2 * offset d t)) ∨
  (∃ t < l₁ d, y = (row₁ s v).coeff (2 * offset d t - 1)) ∨
  ∃ u : Fin 9, ∃ t < OddRound.H d u.val, y = (logs v u).coeff (2 * offset d t)

theorem Entry.cleared (h : Entry d s v y) (hv : Column d v) : Cleared d s y := by
  rcases h with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨u, t, _, rfl⟩
  · exact hv.first s ht
  · exact hv.second s ht
  exact hv.homogeneous s u _

theorem det_of_columns {ι : Type*} [Fintype ι] [DecidableEq ι] (hp : p.Prime) (ho : p ≠ 2)
    (A : Matrix ι ι ℚ) (cols : ι → V) (hsize : Fintype.card ι ≤ 12 * d + 36)
    (hc : ∀ b, Column d (cols b)) (he : ∀ a b, Entry d s (cols b) (A a b)) :
    DetBound d p s A.det :=
  det_of_cleared hp ho A hsize fun a b => (he a b).cleared (hc b)

#print axioms H_eq
#print axioms step_dbl
#print axioms jet_one_zero
#print axioms pairing_one_poly
#print axioms row₀_seed
#print axioms row₁_seed
#print axioms row₀_orbit
#print axioms row₁_orbit
#print axioms jetColumn
#print axioms algebraicColumn
#print axioms row₀_jet
#print axioms row₁_jet
#print axioms row₀_algebraic
#print axioms row₁_algebraic
#print axioms logs_algebraic
#print axioms Doubled
#print axioms Doubled.zero
#print axioms Doubled.add
#print axioms Doubled.mul
#print axioms Doubled.half
#print axioms Doubled.mem
#print axioms logs_seed
#print axioms logs_orbit
#print axioms logs_jet
#print axioms cleared_of_mem
#print axioms scaled_dual
#print axioms row₁_algebraic_den
#print axioms Column
#print axioms Column.logs_mem
#print axioms Column.first
#print axioms Column.second
#print axioms Column.homogeneous
#print axioms Entry
#print axioms Entry.cleared
#print axioms det_of_columns

end DyadicNine.DeltaIntegral
end
