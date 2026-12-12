module

public import DyadicNine.DyadicBound
public import DyadicNine.OrdinaryBound

/-!
Individual irrationality of the value at nine on the trivial dyadic
branch, with equivalent formulations by interpolation and by a limit
of explicit Bernoulli values.
-/

@[expose] public noncomputable section
namespace DyadicNine

open Filter
open scoped Topology

/-- No rational number maps to the trivial-branch dyadic value at nine. -/
theorem zetaTwoNine_irrational : ∀ r : ℚ, zetaTwoNine ≠ (r : ℚ_[2]) :=
  Selection.of_arch Selection.arch

theorem zetaTwoNine_not_mem_range :
    zetaTwoNine ∉ Set.range (fun r : ℚ => (r : ℚ_[2])) := by
  rintro ⟨r,hr⟩
  exact zetaTwoNine_irrational r hr.symm

/-- A statement using only the interpolation domain and the even Bernoulli values. -/
theorem irrational_of_interpolation (f : oddDomain → ℚ_[2]) (hc : ContinuousAt f ninePoint)
    (hi : ∀ (k : ℕ) (hk : 2 ≤ k) (he : Even k),
      f (interpPoint k hk he) = ((-(1 - (2 : ℚ) ^ (k - 1)) * bernoulli k / k : ℚ) : ℚ_[2])) :
    ∀ r : ℚ, f ninePoint ≠ (r : ℚ_[2]) := by
  rw [eq_zetaTwoNine_on_oddDomain f hc hi]
  exact zetaTwoNine_irrational

/-- The explicit Bernoulli sequence converges to a value outside the rational image. -/
theorem irrational_bernoulli_limit :
    ∃ x : ℚ_[2],
      Tendsto (fun a : ℕ =>
        let k : ℕ := 2 ^ (a + 4) - 8
        ((-(1 - (2 : ℚ) ^ (k - 1)) * bernoulli k / k : ℚ) : ℚ_[2]))
        atTop (𝓝 x) ∧
      ∀ r : ℚ, x ≠ (r : ℚ_[2]) :=
  ⟨zetaTwoNine, tendsto_negValue_weight, zetaTwoNine_irrational⟩

#print axioms zetaTwoNine_irrational
#print axioms zetaTwoNine_not_mem_range
#print axioms irrational_of_interpolation
#print axioms irrational_bernoulli_limit

end DyadicNine
end
