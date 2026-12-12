module

public import DyadicNine.Branch
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Branch fidelity on a punctured odd domain, with no extension of the
interpolating map to even points or to the pole.
-/

@[expose] public noncomputable section
namespace DyadicNine

open Filter
open scoped Topology

def oddDomain : Set ℤ_[2] := {s | s ≠ 1 ∧ 2 ∣ s - 1}

def ninePoint : oddDomain :=
  ⟨9, by
    refine ⟨by norm_num, 4, ?_⟩
    norm_num⟩

theorem mem_oddDomain {k : ℕ} (hk : 2 ≤ k) (he : Even k) :
    1 - (k : ℤ_[2]) ∈ oddDomain := by
  constructor
  · intro h
    have h0 : (k : ℤ_[2]) = 0 := sub_eq_self.mp h
    exact (Nat.cast_ne_zero.mpr (show k ≠ 0 by omega)) h0
  · obtain ⟨t, rfl⟩ := he
    refine ⟨-(t : ℤ_[2]), ?_⟩
    rw [Nat.cast_add]
    ring

def interpPoint (k : ℕ) (hk : 2 ≤ k) (he : Even k) : oddDomain :=
  ⟨1 - (k : ℤ_[2]), mem_oddDomain hk he⟩

def approachingNine (a : ℕ) : oddDomain :=
  interpPoint _ ((by decide : 2 ≤ 8).trans (eight_le_weight a)) (weight_even a)

theorem tendsto_approachingNine : Tendsto approachingNine atTop (𝓝 ninePoint) :=
  tendsto_subtype_rng.mpr tendsto_interp_points

theorem eq_zetaTwoNine_on_oddDomain (f : oddDomain → ℚ_[2])
    (hc : ContinuousAt f ninePoint)
    (hi : ∀ (k : ℕ) (hk : 2 ≤ k) (he : Even k),
        f (interpPoint k hk he) = (negValue k : ℚ_[2])) :
    f ninePoint = zetaTwoNine := by
  refine tendsto_nhds_unique (hc.tendsto.comp tendsto_approachingNine)
    (tendsto_negValue_weight.congr' (Eventually.of_forall fun a => ?_))
  exact (hi _ ((by decide : 2 ≤ 8).trans (eight_le_weight a)) (weight_even a)).symm

def branchRestriction (s : oddDomain) : ℚ_[2] := trivialBranch s.val

theorem continuous_branchRestriction : Continuous branchRestriction := by
  rw [continuous_iff_continuousAt]
  intro s
  exact (continuousAt_trivialBranch s.property.1).comp continuous_subtype_val.continuousAt

theorem branchRestriction_interpolates (k : ℕ) (hk : 2 ≤ k) (he : Even k) :
    branchRestriction (interpPoint k hk he) = (negValue k : ℚ_[2]) :=
  trivialBranch_interpolates k hk

theorem branchRestriction_nine : branchRestriction ninePoint = zetaTwoNine := rfl

#print axioms mem_oddDomain
#print axioms tendsto_approachingNine
#print axioms eq_zetaTwoNine_on_oddDomain
#print axioms continuous_branchRestriction
#print axioms branchRestriction_interpolates
#print axioms branchRestriction_nine

end DyadicNine
end
