module

public import DyadicNine.DiscModular
public import DyadicNine.ArchExtractConvergence
public import DyadicNine.ArchExtractRealization
public import DyadicNine.ArchLeading
public import DyadicNine.OrbitCusp
public import DyadicNine.CircleEnergy
public import DyadicNine.Selection

/-!
The Laurent rows, modular orbits and sixteen circle energies all
refer to one complex coordinate. Apply the resulting ordinary bound
to the fixed selection used in the two finite-prime estimates.
-/

@[expose] public noncomputable section
namespace DyadicNine.Selection

open Filter DiscLaurent
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 175000

def realization (s : ℚ) : Arch.Realization s ModularInput.J :=
  Arch.makeRealization (Arch.raw_conv s conv_x conv_dual conv_b₄ conv_H (conv_shift s))
    sum_dbl_j

theorem arch (s : ℚ) :
    ∀ᶠ d : ℕ in atTop, Real.log |(det s d : ℝ)| ≤ 38.70 * (d : ℝ)^2 := by
  have h := OrbitCusp.coordinate
  filter_upwards [Arch.realized h (realization s) (CircleEnergy.pair h),
    eventually_ge_atTop 16] with d hd hl
  exact hd (rows s d) (selected s hl)

#print axioms realization
#print axioms arch

end DyadicNine.Selection
end
