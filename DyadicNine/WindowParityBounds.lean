module

public import DyadicNine.WindowParity
public import DyadicNine.RankThreshold
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Algebra.Rat

/-!
Passing from rational combinations of columns to the integer order
thresholds at the ends of the eleven coefficient windows.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

open LaurentSign
open OddRound (l₀ l₁)
local notation "L" => LaurentSeries ℚ
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d : ℕ} {s : ℚ} {w : Column d → ℚ} {f : L} {n : ℤ}

theorem combination_apply (R : V →ₗ[base] L) (w : Column d → ℚ) :
    R (combination d w) = ∑ b, w b • R (column d b) := by
  rw [combination, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have he : (algebraMap base L).comp (algebraMap ℚ base) = HahnSeries.C :=
    Subsingleton.elim _ _
  have hc : algebraMap base L (algebraMap ℚ base (w b)) = HahnSeries.C (w b) :=
    DFunLike.congr_fun he (w b)
  rw [map_smul, Algebra.smul_def, hc, HahnSeries.C_mul_eq_smul]

theorem combination_coeff (R : V →ₗ[base] L) (w : Column d → ℚ) (n : ℤ) :
    (R (combination d w)).coeff n = ∑ b, (R (column d b)).coeff n * w b := by
  rw [combination_apply, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [HahnSeries.coeff_smul, smul_eq_mul, mul_comm]

theorem combination_lower (R : V →ₗ[base] L) (w : Column d → ℚ)
    (h : ∀ b, AtLeast n (R (column d b))) : AtLeast n (R (combination d w)) := by
  apply atLeast_iff.mpr
  intro m hm
  rw [combination_coeff]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [(h b).coeff hm, zero_mul]

theorem sign_rat_smul (r : ℚ) (g : L) : sign (r • g) = r • sign g := by
  ext m
  rw [coeff_sign, HahnSeries.coeff_smul, HahnSeries.coeff_smul, coeff_sign,
    smul_eq_mul, smul_eq_mul, mul_left_comm]

theorem combination_fixed (R : V →ₗ[base] L) (w : Column d → ℚ)
    (h : ∀ b, sign (R (column d b)) = R (column d b)) :
    sign (R (combination d w)) = R (combination d w) := by
  rw [combination_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sign_rat_smul, h]

theorem combination_neg (R : V →ₗ[base] L) (w : Column d → ℚ)
    (h : ∀ b, sign (R (column d b)) = -R (column d b)) :
    sign (R (combination d w)) = -R (combination d w) := by
  rw [combination_apply, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sign_rat_smul, h, smul_neg]

theorem even_window {a : ℤ} {N : ℕ} (hs : sign f = f) (hb : AtLeast (2*a) f)
    (hw : ∀ t : ℕ, t < N → f.coeff (2 * (a + t)) = 0) :
    AtLeast (2 * (a + N)) f := by
  apply atLeast_iff.mpr
  intro m hm
  rcases lt_or_ge m (2*a) with h | h
  · exact hb.coeff h
  rcases Int.even_or_odd m with he | ho
  · obtain ⟨k, hk⟩ := he
    have h₁ : (k - a).toNat < N := by omega
    have h₂ : m = 2 * (a + ((k - a).toNat : ℤ)) := by omega
    rw [h₂]
    exact hw _ h₁
  exact coeff_odd_of_fixed hs ho

theorem odd_window {a : ℤ} {N : ℕ} (hs : sign f = -f) (hb : AtLeast (2*a-1) f)
    (hw : ∀ t : ℕ, t < N → f.coeff (2 * (a + t) - 1) = 0) :
    AtLeast (2 * (a + N) - 1) f := by
  apply atLeast_iff.mpr
  intro m hm
  rcases lt_or_ge m (2*a-1) with h | h
  · exact hb.coeff h
  rcases Int.even_or_odd m with he | ho
  · exact coeff_even_of_neg hs he
  obtain ⟨k, hk⟩ := ho
  have h₁ : (k + 1 - a).toNat < N := by omega
  have h₂ : m = 2 * (a + ((k + 1 - a).toNat : ℤ)) - 1 := by omega
  rw [h₂]
  exact hw _ h₁

def WindowZero (d : ℕ) (s : ℚ) (v : V) : Prop :=
  (∀ t : ℕ, t < l₀ d → (row₀ s v).coeff (2 * (start d + t)) = 0) ∧
  (∀ t : ℕ, t < l₁ d → (row₁ s v).coeff (2 * (start d + t) - 1) = 0) ∧
  ∀ u : Fin 9, ∀ t : ℕ, t < OddRound.H d u.val →
    (logs v u).coeff (2 * (start d + t)) = 0

theorem windowZero_iff_sums (d : ℕ) (s : ℚ) (w : Column d → ℚ) :
    WindowZero d s (combination d w) ↔
      (∀ t : ℕ, t < l₀ d →
        ∑ b, (row₀ s (column d b)).coeff (2 * (start d + t)) * w b = 0) ∧
      (∀ t : ℕ, t < l₁ d →
        ∑ b, (row₁ s (column d b)).coeff (2 * (start d + t) - 1) * w b = 0) ∧
      ∀ u : Fin 9, ∀ t : ℕ, t < OddRound.H d u.val →
        ∑ b, (logs (column d b) u).coeff (2 * (start d + t)) * w b = 0 := by
  have h (u : Fin 9) (n : ℤ) : (logs (combination d w) u).coeff n =
      ∑ b, (logs (column d b) u).coeff n * w b := combination_coeff (logMap u) w n
  simp only [WindowZero, combination_coeff, h]

theorem WindowZero.first (hw : WindowZero d s (combination d w)) :
    AtLeast (2 * ((l₀ d : ℤ) - d - 11)) (row₀ s (combination d w)) :=
  (even_window (combination_fixed (row₀ s) w (sign_row₀_column s))
    (combination_lower (row₀ s) w (lower_row₀_column s)) hw.1).mono (by unfold start; omega)

theorem WindowZero.second (hw : WindowZero d s (combination d w)) :
    AtLeast (2 * ((l₁ d : ℤ) - d - 11) - 1) (row₁ s (combination d w)) :=
  (odd_window (combination_neg (row₁ s) w (sign_row₁_column s))
    (combination_lower (row₁ s) w (lower_row₁_column s)) hw.2.1).mono (by unfold start; omega)

theorem WindowZero.log (hw : WindowZero d s (combination d w)) (u : Fin 9) :
    AtLeast (2 * ((OddRound.H d u.val : ℤ) - d - 11)) (logs (combination d w) u) :=
  (even_window (combination_fixed (logMap u) w fun b => sign_logs_column b u)
    (combination_lower (logMap u) w fun b => lower_logs_column b u) (hw.2.2 u)).mono
      (by unfold start; omega)

theorem combination_extra (w : Column d → ℚ) :
    AtLeast (-2 * (d : ℤ) - 24) (extra (combination d w)) :=
  (combination_lower extra w lower_extra_column).mono (by unfold start; omega)

theorem log_lengths_antitone (d : ℕ) : Antitone (fun u : Fin 9 => OddRound.H d u.val) :=
  fun u v huv => OddGrade.H_antitone (n := u.val) (t := v.val) d huv (by omega)

theorem WindowZero.lower_test (hw : WindowZero d s (combination d w)) :
    AtLeast (2 * ((l₀ d : ℤ) + l₁ d + ∑ i : Fin 9, (OddRound.H d i.val : ℤ)) - 24*d - 399)
      (test s (combination d w)).det :=
  lower_windows hw.first hw.second (combination_extra w) hw.log (log_lengths_antitone d)

theorem window_total_bounds (d : ℕ) :
    12 * d + 133 ≤ l₀ d + l₁ d + ∑ i : Fin 9, OddRound.H d i.val ∧
    l₀ d + l₁ d + ∑ i : Fin 9, OddRound.H d i.val ≤ 12 * d + 143 := by
  simp [Fin.sum_univ_succ, l₀, l₁, OddRound.H, OddRound.weight, OddRound.window]
  omega

theorem WindowZero.det_order (hw : WindowZero d s (combination d w)) :
    AtLeast (-133) (test s (combination d w)).det := by
  have h := (window_total_bounds d).1
  apply hw.lower_test.mono
  rw [← Nat.cast_sum]
  omega

#print axioms combination_apply
#print axioms combination_coeff
#print axioms combination_lower
#print axioms sign_rat_smul
#print axioms combination_fixed
#print axioms combination_neg
#print axioms even_window
#print axioms odd_window
#print axioms WindowZero
#print axioms windowZero_iff_sums
#print axioms WindowZero.first
#print axioms WindowZero.second
#print axioms WindowZero.log
#print axioms combination_extra
#print axioms log_lengths_antitone
#print axioms WindowZero.lower_test
#print axioms window_total_bounds
#print axioms WindowZero.det_order

end DyadicNine.DoubleParameter
end
