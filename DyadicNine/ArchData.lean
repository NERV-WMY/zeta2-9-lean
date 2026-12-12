module

public import DyadicNine.Retention
public import DyadicNine.CircleCost
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.Ring

/-!
Analytic interface for the archimedean bound. The input of the leading
coefficient inequality is a continuous upper envelope on the twelve
polynomial blocks. All earlier coefficients in that same evaluation
are required to vanish. The four measures are laws of the j-coordinate.
-/

@[expose] public noncomputable section
namespace DyadicNine.Arch

open DoubleParameter Retention MeasureTheory Real Finset
open scoped Matrix
set_option maxHeartbeats 800000

abbrev Family := Fin 3 ⊕ Fin 9
abbrev Vec (d : ℕ) := Column d → ℂ

def power (d : ℕ) (u : Vec d) : Family → ℂ → ℂ
  | .inl a, z => ∑ k : Fin (d+12), u (.inl (a,k)) * z^k.val
  | .inr a, z => ∑ k : Fin d, u (.inr (a,k)) * z^k.val

def index : RowLabel → ℕ
  | .inl (_,k) => k
  | .inr (_,k) => k

def complexRow (d : ℕ) (x : ℚ) (r : RowLabel) : Vec d :=
  fun j => (RowLabel.eval d x r j : ℂ)

def coeff (d : ℕ) (x : ℚ) (b : Block) (k : ℕ) (u : Vec d) : ℂ :=
  complexRow d x (offset b k) ⬝ᵥ u

def energy (i j : Fin 4) : ℝ := max (CircleCost.t i) (CircleCost.t j) + CircleCost.C i j

def kernel (w : ℂ × ℂ) : ℝ := log ‖w.1 - w.2‖

structure Data (x : ℚ) where
  H : ℝ
  H_nonneg : 0 ≤ H
  μ : Fin 4 → Measure ℂ
  prob : ∀ i, IsProbabilityMeasure (μ i)
  diffuse : ∀ i, NullSingletonClass (μ i)
  support : ∀ i, ∀ᵐ z ∂μ i, ‖z‖ ≤ exp H
  integrable : ∀ i j, Integrable kernel ((μ i).prod (μ j))
  pair : ∀ i j, (∫ w, kernel w ∂(μ i).prod (μ j)) = energy i j
  leading : ∀ (d : ℕ) (b : Block) (k : ℕ) (u : Vec d) (i : Fin 4) (L : ℂ → ℝ),
    RowLabel.Valid d (offset b k) → (∀ m < k, coeff d x b m u = 0) → Continuous L →
    (∀ z : ℂ, ‖z‖ ≤ exp H → ∀ a, ‖power d u a z‖ ≤ exp (L z)) →
    ‖coeff d x b k u‖ ≤ exp (((start d : ℤ) + (k : ℝ)) * CircleCost.t i + H +
      ∫ z, L z ∂μ i)

variable {d : ℕ} {x : ℚ} {f : Column d → RowLabel}

theorem offset_index (r : RowLabel) : offset (block r) (index r) = r := by
  rcases r with ⟨_,_⟩ | ⟨_,_⟩ <;> rfl

theorem coeff_index (d : ℕ) (x : ℚ) (r : RowLabel) (u : Vec d) :
    coeff d x (block r) (index r) u = complexRow d x r ⬝ᵥ u := by
  rw [coeff, offset_index]

theorem preceding (hf : Certificate d x f) (i : Column d) (u : Vec d)
    (hu : ∀ j, position d j < position d i → complexRow d x (f j) ⬝ᵥ u = 0)
    (m : ℕ) (hm : m < index (f i)) :
    coeff d x (block (f i)) m u = 0 := by
  have he : RowLabel.eval d x (offset (block (f i)) m) ∈
      Submodule.span ℚ ((RowLabel.matrix d x f).row '' {j | position d j < position d i}) := by
    rcases hi : f i with ⟨b,k⟩ | ⟨n,k⟩
    · rw [hi] at hm
      exact hf.original i b hi hm
    rw [hi] at hm
    exact hf.log i n hi hm
  change (fun j => (RowLabel.eval d x (offset (block (f i)) m) j : ℂ)) ⬝ᵥ u = 0
  generalize RowLabel.eval d x (offset (block (f i)) m) = y at he ⊢
  induction he using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,hj,rfl⟩ := hy
    exact hu j hj
  | zero => simp
  | add y z _ _ hy hz =>
    have hh : (fun j => ((y+z) j : ℂ)) =
        (fun j => (y j : ℂ)) + (fun j => (z j : ℂ)) := by funext j; simp
    rw [hh, add_dotProduct, hy, hz, add_zero]
  | smul a y _ hy =>
    have hh : (fun j => ((a • y) j : ℂ)) =
        (a : ℂ) • (fun j => (y j : ℂ)) := by funext j; simp
    rw [hh, smul_dotProduct, hy, smul_zero]

#print axioms offset_index
#print axioms coeff_index
#print axioms preceding

end DyadicNine.Arch
end

