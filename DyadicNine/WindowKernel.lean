module

public import DyadicNine.RankUpper
public import DyadicNine.WindowWeights
public import DyadicNine.WindowParityBounds
public import DyadicNine.AlgebraicMinor

/-!
Full column rank of the eleven original windows for every rational
shift. The extra evaluation occurs only inside the auxiliary determinant.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

open LaurentSign
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d : ℕ} {s : ℚ} {w : Column d → ℚ}

theorem WindowZero.no_jets (hw : WindowZero d s (combination d w)) :
    ∀ b, w (.inr b) = 0 := by
  apply zero_jet_weights
  by_contra h
  obtain ⟨n, hn, hu⟩ := upper_test h (integral_combination d w) s
  have hlo := hu.upper hw.det_order
  omega

theorem window_kernel (hd : 16 ≤ d) (s : ℚ) (w : Column d → ℚ)
    (hw : WindowZero d s (combination d w)) : w = 0 :=
  zero_of_jet_zero_and_first_sums hd s w hw.no_jets ((windowZero_iff_sums d s w).mp hw).1

theorem window_kernel_sums (hd : 16 ≤ d) (s : ℚ) (w : Column d → ℚ)
    (h₀ : ∀ t : ℕ, t < OddRound.l₀ d →
      ∑ b, (row₀ s (column d b)).coeff (2 * (start d + t)) * w b = 0)
    (h₁ : ∀ t : ℕ, t < OddRound.l₁ d →
      ∑ b, (row₁ s (column d b)).coeff (2 * (start d + t) - 1) * w b = 0)
    (hl : ∀ u : Fin 9, ∀ t : ℕ, t < OddRound.H d u.val →
      ∑ b, (logs (column d b) u).coeff (2 * (start d + t)) * w b = 0) :
    w = 0 :=
  window_kernel hd s w ((windowZero_iff_sums d s w).mpr ⟨h₀, h₁, hl⟩)

#print axioms WindowZero.no_jets
#print axioms window_kernel
#print axioms window_kernel_sums

end DyadicNine.DoubleParameter
end
