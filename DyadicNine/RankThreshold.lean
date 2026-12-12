module

public import DyadicNine.WindowPropagation
public import DyadicNine.RowDet
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Lower bound on the transformed determinant from twelve initial
thresholds, then from the eleven prescribed window lengths.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

local notation "L" => LaurentSeries ℚ
attribute [local instance] LevelTwo.charL diffL diffK diffKL diffE diffKE
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

abbrev Idx := Fin 3 ⊕ Fin 9
def index : Idx ≃ Fin 12 := finSumFinEquiv
def observations (s : ℚ) : Idx → V →ₗ[base] L :=
  Sum.elim ![row₀ s, row₁ s, extra]
    (fun i => (LinearMap.proj i).comp logs)
def orbitRows (v : V) : Idx → V := fun i => nabla^[(index i).val] v
def test (s : ℚ) (v : V) := RowDet.applyRows (observations s) (orbitRows v)

theorem orbitIndependent (v : V) (hv : v.2 ≠ 0) :
    LinearIndependent base (orbitRows v) :=
  (independent v hv).comp index index.injective

def thresholds (p q w : ℤ) (b : Fin 9 → ℤ) : Idx → ℤ :=
  Sum.elim ![p,q,w] b

theorem thresholds_sum (p q w : ℤ) (b : Fin 9 → ℤ) :
    (∑ j, thresholds p q w b j) = p + q + w + ∑ i, b i := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_three]
  rfl

def offsets (i : Idx) : ℤ := -2 * (index i).val

theorem offsets_sum : (∑ i, offsets i) = -132 := by
  have h := Equiv.sum_comp index (fun i : Fin 12 => -2 * (i.val : ℤ))
  change (∑ i, offsets i) = _ at h
  rw [h]
  norm_num [Fin.sum_univ_succ]

theorem entry_threshold {s : ℚ} {v : V} {p q w : ℤ} {b : Fin 9 → ℤ}
    (h₀ : AtLeast p (row₀ s v)) (h₁ : AtLeast q (row₁ s v)) (hw : AtLeast w (extra v))
    (hl : ∀ i, AtLeast (b i) (logs v i)) (hb : Antitone b) (hle : w ≤ b 8)
    (i j : Idx) : AtLeast (offsets i + thresholds p q w b j) (test s v i j) := by
  rw [offsets, neg_mul, add_comm, ← sub_eq_add_neg]
  change AtLeast _ (observations s j (nabla^[(index i).val] v))
  rcases j with j | j
  · fin_cases j
    · exact row_bound (row₀ s) (row₀_step s) h₀ _
    · exact row_bound (row₁ s) (row₁_step s) h₁ _
    · exact extra_bound hb hl hw hle _
  · exact all_logs_bound hb hl _ j

theorem lower_threshold {s : ℚ} {v : V} {p q w : ℤ} {b : Fin 9 → ℤ}
    (h₀ : AtLeast p (row₀ s v)) (h₁ : AtLeast q (row₁ s v)) (hw : AtLeast w (extra v))
    (hl : ∀ i, AtLeast (b i) (logs v i)) (hb : Antitone b) (hle : w ≤ b 8) :
    AtLeast (-132 + (p + q + w + ∑ i, b i)) (test s v).det := by
  have h := AtLeast.det (test s v) offsets (thresholds p q w b)
    (entry_threshold h₀ h₁ hw hl hb hle)
  rwa [offsets_sum, thresholds_sum] at h

theorem lower_windows {s : ℚ} {v : V} {d l₀ l₁ : ℕ} {h : Fin 9 → ℕ}
    (h₀ : AtLeast (2*((l₀ : ℤ)-d-11)) (row₀ s v))
    (h₁ : AtLeast (2*((l₁ : ℤ)-d-11)-1) (row₁ s v))
    (hw : AtLeast (-2*(d : ℤ)-24) (extra v))
    (hl : ∀ i, AtLeast (2*((h i : ℤ)-d-11)) (logs v i)) (hb : Antitone h) :
    AtLeast (2*((l₀:ℤ)+l₁+∑ i, (h i : ℤ))-24*d-399) (test s v).det := by
  have hmono : Antitone (fun i => 2*((h i : ℤ)-d-11)) := by
    intro i j hij
    have := hb hij
    dsimp only
    omega
  have hle : -2*(d : ℤ)-24 ≤ 2*((h 8 : ℤ)-d-11) := by omega
  have hu := lower_threshold h₀ h₁ hw hl hmono hle
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hu
  convert hu using 1
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

#print axioms orbitIndependent
#print axioms thresholds_sum
#print axioms offsets_sum
#print axioms entry_threshold
#print axioms lower_threshold
#print axioms lower_windows

end DyadicNine.DoubleParameter
end
