module

public import DyadicNine.CubicFiber
public import DyadicNine.DoubleParameter
public import DyadicNine.JetSheets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
All three embeddings of the actual cubic and both primitive obstructions.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

open LevelTwo LaurentSign Ramanujan CubicCover
local notation "L" => LaurentSeries ℚ
attribute [local instance] LevelTwo.charL

instance cover_irred : Fact (Irreducible (cover J)) :=
  ⟨CubicCover.irreducible J trans map_J (fun t => t.property)⟩

abbrev E := Fiber J

instance cubic_finite : FiniteDimensional base E := CubicCover.finite J

theorem cubic_dim : Module.finrank base E = 3 := CubicCover.dim J

theorem x₀_ne : dbl x ≠ 0 := (map_ne_zero_iff dbl dbl.injective).mpr x_ne

theorem Z₀ : Z (dbl x) = algebraMap base L J := by
  calc
    Z (dbl x) = dbl (Z x) := (map_Z dblRing x).symm
    _ = _ := by rw [Z_x, map_J]

def σ₀ : E →ₐ[base] L := sheet J (dbl x) x₀_ne Z₀
def σ₁ : E →ₐ[base] L := sheet J (dual x) dual_ne Z_dual
def σ₂ : E →ₐ[base] L := invol.comp σ₁

theorem root₀ : σ₀ (AdjoinRoot.root (cover J)) = dbl x := sheet_root J _ _ _
theorem root₁ : σ₁ (AdjoinRoot.root (cover J)) = dual x := sheet_root J _ _ _

theorem fixed₀ : ∀ t, sign (σ₀ t) = σ₀ t := by
  apply CubicCover.fixed σ₀ invol
  rw [root₀]
  exact sign_dbl x

theorem swap : ∀ t, sign (σ₁ t) = σ₂ t := fun _ => rfl

theorem distinct₁₂ : σ₁ ≠ σ₂ := by
  apply CubicCover.distinct σ₁ invol
  rw [root₁]
  exact sign_dual

theorem all_distinct : Function.Injective ![σ₀, σ₁, σ₂] :=
  TraceRank.companions_injective distinct₁₂ signRing fixed₀ swap

def Θ := @Differential.deriv L _ (LaurentEuler.normalized (2 : L))
theorem Θ_half (f : L) : Θ f = half f := rfl

def g : E := forcing J T
def b₄ : L := (dbl M)^4

theorem b₄_ne : b₄ ≠ 0 := pow_ne_zero 4 m_ne

theorem first_expanded (c : ℚ) :
    (dbl M)^5 * force (dbl x) = half^[9] (dbl (shift c)) := by
  have h := congrArg dbl (LevelTwo.first c)
  rw [map_mul, map_pow] at h
  have hx : dbl (force x) = force (dbl x) := map_force dblRing x
  rw [hx] at h
  exact h.trans (iterate_half_expand_two (shift c) 9).symm

theorem plus_force (c : ℚ) : (dbl M)^5 * force (dual x) =
    (LevelTwo.residual - half^[9] (shift c))/2 := by
  rw [half_shift]
  ring

theorem minus_force (c : ℚ) : (dbl M)^5 * force (sign (dual x)) =
    (LevelTwo.residual - half^[9] (sign (shift c)))/2 := by
  have h := congrArg sign (plus_force c)
  have hx : sign (force (dual x)) = force (sign (dual x)) := map_force signRing _
  rw [map_mul, map_pow, sign_dbl, hx, map_div₀, map_sub, sign_residual, sign_iterate_half,
    map_ofNat] at h
  exact h

theorem equations (c : ℚ) :
    JetSheets.Equations σ₀ σ₁ σ₂ Θ b₄ H (dbl (shift c)) (shift c)
      (sign (shift c)) LevelTwo.residual g := by
  constructor
  · apply normalized σ₀ T m_ne
    rw [root₀]
    exact first_expanded c
  · apply normalized σ₁ T m_ne
    rw [root₁]
    exact plus_force c
  · apply normalized σ₂ T m_ne
    rw [← swap, root₁]
    exact minus_force c

theorem obstructions :
    (∀ t, half t ≠ σ₀ (algebraMap base E (Algebra.normalizedTrace base E g)) / (b₄ * H^9)) ∧
    (∀ t, half t ≠ σ₀ (g - algebraMap base E (Algebra.normalizedTrace base E g)) / (b₄ * H^9)) :=
  (equations 0).obstructions cubic_dim all_distinct b₄_ne H_ne no_residual

#print axioms cover_irred
#print axioms cubic_finite
#print axioms cubic_dim
#print axioms x₀_ne
#print axioms Z₀
#print axioms root₀
#print axioms root₁
#print axioms fixed₀
#print axioms swap
#print axioms distinct₁₂
#print axioms all_distinct
#print axioms Θ_half
#print axioms b₄_ne
#print axioms first_expanded
#print axioms plus_force
#print axioms minus_force
#print axioms equations
#print axioms obstructions

end DyadicNine.DoubleParameter
end
