module

public import DyadicNine.WindowKernel
public import DyadicNine.Retention
public import DyadicNine.HassePairBound
public import DyadicNine.BranchDomain

/-!
Selection at each degree and the signed odd-prime bound. The determinant
is fixed before applying either of the two remaining estimates.
-/

@[expose] public noncomputable section
namespace DyadicNine.Selection

open Filter DoubleParameter Retention
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

theorem exists_at {d : ℕ} (hd : 16 ≤ d) (c : ℚ) :
    ∃ f : Column d → RowLabel, Certificate d c f :=
  exists_certificate hd c (window_kernel hd c) (algebraicMinor_kernel d c)

def rows (c : ℚ) (d : ℕ) : Column d → RowLabel :=
  if hd : 16 ≤ d then (exists_at hd c).choose else fun _ => Sum.inl (false, 0)

def det (c : ℚ) (d : ℕ) : ℚ := (RowLabel.matrix d c (rows c d)).det

theorem selected (c : ℚ) {d : ℕ} (hd : 16 ≤ d) : Certificate d c (rows c d) := by
  rw [rows, dite_eq_left hd]
  exact (exists_at hd c).choose_spec

theorem det_ne (c : ℚ) {d : ℕ} (hd : 16 ≤ d) : det c d ≠ 0 :=
  (selected c hd).det_ne

theorem often_odd (c : ℚ) :
    ∃ᶠ d in atTop, oddCost (det c d) ≤ 60.38 * (d : ℝ)^2 := by
  apply HassePair.frequently c (rows c)
  filter_upwards [eventually_ge_atTop 16] with d hd
  have h := selected c hd
  exact ⟨h.valid, h.covered, h.det_ne, h.retained⟩

theorem exclude_half (c : ℚ)
    (h₂ : ∀ᶠ (d : ℕ) in atTop, 143.119 * (d : ℝ)^2 ≤ (padicValRat 2 (det c d) : ℝ))
    (hArch : ∀ᶠ (d : ℕ) in atTop, Real.log |(det c d : ℝ)| ≤ 38.70 * (d : ℝ)^2) : False := by
  refine no_determinant_family (det c) ?_ h₂ (often_odd c) hArch
  filter_upwards [eventually_ge_atTop 16] with d hd
  exact det_ne c hd

theorem reduction
    (h₂ : ∀ c : ℚ, (c : ℚ_[2]) = zetaTwoNine / 2 →
      ∀ᶠ (d : ℕ) in atTop, 143.119 * (d : ℝ)^2 ≤ (padicValRat 2 (det c d) : ℝ))
    (hArch : ∀ c : ℚ, ∀ᶠ (d : ℕ) in atTop, Real.log |(det c d : ℝ)| ≤ 38.70 * (d : ℝ)^2) :
    ∀ r : ℚ, zetaTwoNine ≠ (r : ℚ_[2]) := by
  intro r hr
  have hc : ((r / 2 : ℚ) : ℚ_[2]) = zetaTwoNine / 2 := by
    rw [Rat.cast_div, Rat.cast_ofNat, hr]
  exact exclude_half (r/2) (h₂ _ hc) (hArch _)

#print axioms exists_at
#print axioms selected
#print axioms det_ne
#print axioms often_odd
#print axioms exclude_half
#print axioms reduction

end DyadicNine.Selection
end
