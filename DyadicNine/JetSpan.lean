module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
A triangular argument for formal logarithmic jets.
The derivation is abstract. The missing primitive will follow by taking
the coefficient at zero on the Laurent series field.
-/

@[expose] public noncomputable section
open Submodule Module

namespace DyadicNine.JetSpan

variable {L : Type*} [Field L] {n : ℕ}

def shift (x : Fin n → L) (i : Fin n) : L :=
  if h : 0 < i.val then x ⟨i.val - 1, by omega⟩ else 0

def step (θ : Derivation ℤ L L) (x : Fin n → L) (i : Fin n) : L :=
  θ (x i) + shift x i

variable (θ : Derivation ℤ L L)

theorem step_zero : step θ (0 : Fin n → L) = 0 := by
  ext i
  simp [step, shift]

theorem step_add (x y : Fin n → L) : step θ (x + y) = step θ x + step θ y := by
  ext i
  simp only [step, shift, Pi.add_apply, map_add]
  split <;> simp only [add_zero, add_add_add_comm]

theorem step_smul (c : L) (x : Fin n → L) :
    step θ (c • x) = c • step θ x + θ c • x := by
  ext i
  simp only [step, shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul, θ.leibniz, mul_add]
  split <;> simp only [mul_zero, add_zero,
    mul_comm (x i) (θ c), add_right_comm]

theorem stable_span {S : Set (Fin n → L)} (hs : ∀ x ∈ S, step θ x ∈ span L S)
    {x : Fin n → L} (hx : x ∈ span L S) : step θ x ∈ span L S := by
  induction hx using Submodule.span_induction with
  | mem x h => exact hs x h
  | zero => rw [step_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [step_add]; exact add_mem hx hy
  | smul c x hx ih =>
    rw [step_smul]
    exact add_mem (smul_mem _ _ ih) (smul_mem _ _ hx)

def Pivot (W : Submodule L (Fin n → L)) (k : ℕ) (hk : k < n) : Prop :=
  ∃ x ∈ W, (∀ i : Fin n, i.val < k → x i = 0) ∧ x ⟨k, hk⟩ = 1

variable {W : Submodule L (Fin n → L)} {k : ℕ}

theorem normalize (hk : k < n) {x : Fin n → L} (hx : x ∈ W)
    (hlo : ∀ i : Fin n, i.val < k → x i = 0) (hne : x ⟨k, hk⟩ ≠ 0) : Pivot W k hk := by
  refine ⟨(x ⟨k, hk⟩)⁻¹ • x, W.smul_mem _ hx, fun i hi => ?_, ?_⟩
  · rw [Pi.smul_apply, hlo i hi, smul_zero]
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hne]

theorem next_pivot (hn : ∀ t : L, θ t ≠ 1)
    (hs : ∀ x ∈ W, step θ x ∈ W) (hk : k + 1 < n)
    (hp : Pivot W k (by omega)) : Pivot W (k + 1) hk := by
  obtain ⟨x, hx, hlo, hlead⟩ := hp
  refine normalize hk (hs x hx) ?_ ?_
  · intro i hi
    have ht : shift x i = 0 := by
      unfold shift
      split
      · exact hlo _ (by dsimp; omega)
      · rfl
    rw [step, ht, add_zero]
    rcases (show i.val ≤ k by omega).eq_or_lt with h | h
    · rw [show i = ⟨k, by omega⟩ from Fin.ext h, hlead, θ.map_one_eq_zero]
    · rw [hlo i h, map_zero]
  · simp only [step, shift, dite_eq_left (Nat.succ_pos k), Nat.add_sub_cancel, hlead]
    intro h
    exact hn (-(x ⟨k+1, hk⟩)) (by rw [map_neg, neg_eq_iff_add_eq_zero.mpr h])

theorem top_of_pivots (hp : ∀ k (hk : k < n), Pivot W k hk) : W = ⊤ := by
  have approx (x : Fin n → L) (k : ℕ) (hk : k ≤ n) :
      ∃ y ∈ W, ∀ i : Fin n, i.val < k → y i = x i := by
    induction k with
    | zero => exact ⟨0, zero_mem _, fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      obtain ⟨y, hy, he⟩ := ih (by omega)
      have hk' : k < n := hk
      obtain ⟨z, hz, hlow, hlead⟩ := hp k hk'
      let j : Fin n := ⟨k, hk'⟩
      refine ⟨y + (x j - y j) • z, W.add_mem hy (W.smul_mem _ hz), fun i hi => ?_⟩
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases (show i.val ≤ k by omega).eq_or_lt with h | h
      · have h1 : z j = 1 := hlead
        rw [show i = j from Fin.ext h, h1, mul_one, add_sub_cancel]
      · rw [hlow i h, mul_zero, add_zero, he i h]
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨y, hy, he⟩ := approx x n le_rfl
  rwa [← show y = x from funext fun i => he i i.isLt]

theorem top_of_stable (hn : ∀ t : L, θ t ≠ 1)
    (hs : ∀ x ∈ W, step θ x ∈ W)
    (hn0 : 0 < n) {x : Fin n → L} (hx : x ∈ W) (h0 : x ⟨0, hn0⟩ ≠ 0) :
    W = ⊤ := by
  apply top_of_pivots
  intro k hk
  induction k with
  | zero => exact normalize hk hx (fun i hi => (Nat.not_lt_zero _ hi).elim) h0
  | succ k ih => exact next_pivot θ hn hs hk (ih (by omega))

theorem full_projection {K : Type*} [Field K] [Algebra K L]
    (hn : ∀ t : L, θ t ≠ 1) (hn0 : 0 < n)
    (Q : (Fin n → K) →ₗ[K] (Fin n → L)) (U : Submodule K (Fin n → K))
    (hs : ∀ x ∈ U, ∃ c : L, ∃ y ∈ U, step θ (Q x) = c • Q y)
    (h0 : ∃ x ∈ U, Q x ⟨0, hn0⟩ ≠ 0) : U = ⊤ := by
  let S := (U.map Q : Set (Fin n → L))
  have hs' : ∀ z ∈ S, step θ z ∈ span L S := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨c, y, hy, he⟩ := hs x hx
    rw [he]
    exact smul_mem _ _ (subset_span (show Q y ∈ S from ⟨y, hy, rfl⟩))
  obtain ⟨x, hx, hne⟩ := h0
  have htop := top_of_stable θ hn (fun _ h => stable_span θ hs' h) hn0
    (subset_span (show Q x ∈ S from ⟨x, hx, rfl⟩)) hne
  have hfg : (U.map Q).FG := Module.Finite.iff_fg.mp inferInstance
  have hle : finrank L (span L S) ≤ finrank K U :=
    ((U.map Q).finrank_span_le_finrank hfg).trans (finrank_map_le Q U)
  rw [htop, finrank_top, finrank_pi, Fintype.card_fin] at hle
  apply eq_top_of_finrank_eq (U.finrank_le.antisymm _)
  simpa only [finrank_pi, Fintype.card_fin] using hle

#print axioms step_zero
#print axioms step_add
#print axioms step_smul
#print axioms stable_span
#print axioms normalize
#print axioms next_pivot
#print axioms top_of_pivots
#print axioms top_of_stable
#print axioms full_projection

end DyadicNine.JetSpan
end
