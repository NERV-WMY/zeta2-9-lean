module

public import DyadicNine.LocalExpansion
public import DyadicNine.Selection
public import DyadicNine.DyadicDet

/-!
The dyadic bound is on the identical determinant sequence as the
frequent odd-prime bound. The remaining premise is purely Archimedean.
-/

@[expose] public noncomputable section
namespace DyadicNine.Selection

open Filter
set_option maxHeartbeats 850000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 175000

theorem dyadic (c : ℚ) (hc : (c : ℚ_[2]) = zetaTwoNine / 2) :
    ∀ᶠ (d : ℕ) in atTop, 143.119 * (d : ℝ)^2 ≤ (padicValRat 2 (det c d) : ℝ) := by
  filter_upwards [DyadicDet.eventual, eventually_ge_atTop 16] with d h hd
  obtain ⟨e⟩ := LocalExpansion.exists_data c hc d hd
  exact h c (rows c d) (selected c hd) e

theorem of_arch
    (hArch : ∀ c : ℚ, ∀ᶠ (d : ℕ) in atTop, Real.log |(det c d : ℝ)| ≤ 38.70 * (d : ℝ)^2) :
    ∀ r : ℚ, zetaTwoNine ≠ (r : ℚ_[2]) :=
  reduction dyadic hArch

#print axioms dyadic
#print axioms of_arch

end DyadicNine.Selection
end
