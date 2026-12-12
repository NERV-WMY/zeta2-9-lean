module

public import DyadicNine.Pole
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Ring

/-!
A global degree bound for the rational image of a layer with lower jets zero.
The outer variable is the scaled logarithmic derivative, the inner variable is j.
-/

@[expose] public noncomputable section
open Polynomial Module

namespace DyadicNine.Pole

variable {K F : Type*} [Field K] [Field F] {g h : K[X]} {P : K[X][X]} {m D n : ℕ}

/-- Outer degree at most m and total degree strictly less than D. -/
def Bounded (P : K[X][X]) (m D : ℕ) : Prop :=
  P.natDegree ≤ m ∧ ∀ i, P.coeff i ≠ 0 → (P.coeff i).natDegree + i < D

/-- In degree bounds the single subtraction is truncated at zero. -/
def width (m D s n : ℕ) : ℕ := D + m * s - (n + 2 * n * s)

theorem Bounded.hasse_coeff (hP : Bounded P m D) (i n : ℕ)
    (hi : (hasseDeriv n P).coeff i ≠ 0) :
    ((hasseDeriv n P).coeff i).natDegree + i + n < D := by
  rw [hasseDeriv_coeff] at hi ⊢
  have hd := hP.2 (i + n) (right_ne_zero_of_mul hi)
  have hl := natDegree_mul_le (p := (((i + n).choose n : ℕ) : K[X])) (q := P.coeff (i + n))
  rw [natDegree_natCast, zero_add] at hl
  omega

theorem numerator_term_bound {a : K[X]} {i : ℕ}
    (hg : g.natDegree ≤ h.natDegree + 1) (hi : i ≤ m)
    (ha : a.natDegree + i + n < D) :
    a * g ^ i * h ^ (m - i) ∈ degreeLT K (D + m * h.natDegree - n) := by
  by_cases hz : a * g ^ i * h ^ (m - i) = 0
  · rw [hz]; exact Submodule.zero_mem _
  apply mem_degreeLT.mpr
  apply (natDegree_lt_iff_degree_lt hz).mp
  have hb := natDegree_mul_le (p := a * g ^ i) (q := h ^ (m - i))
  have hb' := natDegree_mul_le (p := a) (q := g ^ i)
  rw [natDegree_pow] at hb hb'
  have hmul := Nat.mul_le_mul_left i hg
  rw [Nat.mul_add, Nat.mul_one] at hmul
  have hs : (m - i) * h.natDegree + i * h.natDegree = m * h.natDegree := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hi]
  omega

theorem numerator_bound (hP : Bounded P m D) (hg : g.natDegree ≤ h.natDegree + 1)
    (n : ℕ) : numerator g h (hasseDeriv n P) m ∈ degreeLT K (D + m * h.natDegree - n) := by
  apply Submodule.sum_mem
  intro i hi
  have hd : (hasseDeriv n P).natDegree ≤ m :=
    (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans hP.1)
  exact numerator_term_bound hg ((le_natDegree_of_mem_supp i hi).trans hd)
    (hP.hasse_coeff i n (mem_support_iff.mp hi))

section Rational

variable [Algebra K[X] F] [IsFractionRing K[X] F]

/-- Exact polynomial representative, including cases where the degree forces zero. -/
theorem jet_degree (hc : IsCoprime g h) (hh : h ≠ 0) (hg : g.natDegree ≤ h.natDegree + 1)
    (hP : Bounded P m D) (hn : n ≤ m) (hz : ∀ i < n, jet F g h P i = 0) :
    ∃ b ∈ degreeLT K (width m D h.natDegree n),
      algebraMap K[X] F h ^ m * jet F g h P n =
      algebraMap K[X] F h ^ (2 * n) * algebraMap K[X] F b := by
  obtain ⟨b, hb⟩ := jet_cancellation F hh hP.1 hn (linear_pow_dvd_of_jets hc hh hz)
  refine ⟨b, ?_, hb⟩
  by_cases hb0 : b = 0
  · rw [hb0]; exact Submodule.zero_mem _
  have hd : (hasseDeriv n P).natDegree ≤ m :=
    (natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans hP.1)
  have he : numerator g h (hasseDeriv n P) m = h ^ (2 * n) * b := by
    apply IsFractionRing.injective K[X] F
    rw [map_numerator F g hh hd, map_mul, map_pow, ← hasseDeriv_map]
    exact hb
  have ht := numerator_bound hP hg n
  rw [he, mem_degreeLT, ← natDegree_lt_iff_degree_lt (mul_ne_zero (pow_ne_zero _ hh) hb0),
    natDegree_mul (pow_ne_zero _ hh) hb0, natDegree_pow] at ht
  rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt hb0, width]
  omega

variable [Algebra K F] [IsScalarTower K K[X] F]

/-- The image is contained in a fixed multiple of a finite polynomial space. -/
theorem layer_rank (hc : IsCoprime g h) (hh : h ≠ 0) (hg : g.natDegree ≤ h.natDegree + 1)
    (hn : n ≤ m) (a : F) (W : Submodule K F)
    (hW : ∀ y ∈ W, ∃ P : K[X][X], Bounded P m D ∧
      (∀ i < n, jet F g h P i = 0) ∧ y = a * jet F g h P n) :
    finrank K W ≤ width m D h.natDegree n := by
  let H := algebraMap K[X] F h
  let L := (LinearMap.mulLeft K (a * (H ^ m)⁻¹ * H ^ (2 * n))).comp
    (IsScalarTower.toAlgHom K K[X] F).toLinearMap
  let w := width m D h.natDegree n
  have hw : W ≤ (degreeLT K w).map L := by
    intro y hy
    obtain ⟨P, hP, hz, rfl⟩ := hW y hy
    obtain ⟨b, hb, he⟩ := jet_degree hc hh hg hP hn hz
    refine ⟨b, hb, ?_⟩
    change a * (H ^ m)⁻¹ * H ^ (2 * n) * algebraMap K[X] F b = a * jet F g h P n
    have hnz : H ^ m ≠ 0 := pow_ne_zero _ (map_den_ne F hh)
    rw [mul_assoc _ (H ^ (2 * n)), ← he, ← mul_assoc, mul_assoc a, inv_mul_cancel₀ hnz, mul_one]
  refine (Submodule.finrank_mono hw).trans ((Submodule.finrank_map_le L _).trans ?_)
  rw [(degreeLTEquiv K w).finrank_eq, finrank_pi, Fintype.card_fin]

end Rational

section Joint

variable [Algebra K F] {V : Type*} [AddCommGroup V] [Module K V]
  (f : ℕ → V →ₗ[K] F)

/-- The first j layers together. -/
def joint (j : ℕ) : V →ₗ[K] (Fin j → F) :=
  LinearMap.pi fun i => f i.val

theorem mem_ker_joint {v : V} :
    v ∈ LinearMap.ker (joint f n) ↔ ∀ i < n, f i v = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h i hi => congrFun h ⟨i, hi⟩, fun h => funext fun i => h i i.isLt⟩

theorem ker_joint_succ (n : ℕ) :
    LinearMap.ker (joint f (n + 1)) = LinearMap.ker (joint f n) ⊓ LinearMap.ker (f n) := by
  ext v
  rw [mem_ker_joint, Submodule.mem_inf, mem_ker_joint, LinearMap.mem_ker]
  refine ⟨fun h => ⟨fun i hi => h i (by omega), h n (by omega)⟩, ?_⟩
  rintro ⟨hv, hn⟩ i hi
  rcases (show i ≤ n by omega).eq_or_lt with h | h
  · rwa [h]
  · exact hv i h

variable [FiniteDimensional K V]

theorem joint_step (n : ℕ) :
    finrank K (LinearMap.range (joint f (n + 1))) =
      finrank K (LinearMap.range (joint f n)) +
      finrank K ((LinearMap.ker (joint f n)).map (f n)) := by
  have he := ((f n).domRestrict (LinearMap.ker (joint f n))).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict,
    ← Submodule.finrank_map_subtype_eq (LinearMap.ker (joint f n)),
    Submodule.map_comap_subtype, ← ker_joint_succ] at he
  have h₀ := (joint f n).finrank_range_add_finrank_ker
  have h₁ := (joint f (n + 1)).finrank_range_add_finrank_ker
  omega

theorem joint_rank_of_layers {j : ℕ} (w : ℕ → ℕ)
    (hw : ∀ i < j, finrank K ((LinearMap.ker (joint f i)).map (f i)) ≤ w i) :
    finrank K (LinearMap.range (joint f j)) ≤ ∑ i ∈ Finset.range j, w i := by
  induction j with
  | zero =>
    have he : LinearMap.ker (joint f 0) = ⊤ :=
      eq_top_iff.mpr fun v _ => (mem_ker_joint f).mpr fun _ h => (Nat.not_lt_zero _ h).elim
    have hd := (joint f 0).finrank_range_add_finrank_ker
    rw [he, finrank_top] at hd
    rw [Finset.range_zero, Finset.sum_empty]
    omega
  | succ j ih =>
    rw [joint_step, Finset.sum_range_succ]
    exact Nat.add_le_add (ih fun i hi => hw i (by omega)) (hw j (by omega))

end Joint

section Layers

variable [Algebra K F] [Algebra K[X] F] [IsFractionRing K[X] F] [IsScalarTower K K[X] F]
  {V : Type*} [AddCommGroup V] [Module K V] (f : ℕ → V →ₗ[K] F)

/-- The row polynomial may depend on the vector. Each scale must be fixed over the rows. -/
theorem kernel_rank (hc : IsCoprime g h) (hh : h ≠ 0) (hg : g.natDegree ≤ h.natDegree + 1)
    (hn : n ≤ m) (a : ℕ → F) (ha : ∀ i < n, a i ≠ 0)
    (hrow : ∀ v, ∃ P : K[X][X], Bounded P m D ∧ ∀ i ≤ n, f i v = a i * jet F g h P i) :
    finrank K ((LinearMap.ker (joint f n)).map (f n)) ≤ width m D h.natDegree n := by
  apply layer_rank hc hh hg hn (a n)
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨P, hP, he⟩ := hrow v
  refine ⟨P, hP, fun i hi => ?_, he _ le_rfl⟩
  have hz := (mem_ker_joint f).mp hv i hi
  rw [he i hi.le] at hz
  exact (mul_eq_zero.mp hz).resolve_left (ha i hi)

theorem joint_rank [FiniteDimensional K V] {j : ℕ}
    (hc : IsCoprime g h) (hh : h ≠ 0) (hg : g.natDegree ≤ h.natDegree + 1)
    (hj : j ≤ m + 1) (a : ℕ → F) (ha : ∀ i < j, a i ≠ 0)
    (hrow : ∀ v, ∃ P : K[X][X], Bounded P m D ∧ ∀ i < j, f i v = a i * jet F g h P i) :
    finrank K (LinearMap.range (joint f j)) ≤ ∑ n ∈ Finset.range j, width m D h.natDegree n := by
  apply joint_rank_of_layers
  intro n hn
  apply kernel_rank f hc hh hg (by omega) a (fun i hi => ha i (hi.trans hn))
  intro v
  obtain ⟨P, hP, he⟩ := hrow v
  exact ⟨P, hP, fun i hi => he i (hi.trans_lt hn)⟩

end Layers

theorem width_int (m D s n : ℕ) :
    (width m D s n : ℤ) = max ((D : ℤ) - n + (m - 2 * (n : ℤ)) * s) 0 := by
  have he : (D : ℤ) - n + (m - 2 * (n : ℤ)) * s =
      ((D + m * s : ℕ) : ℤ) - ((n + 2 * n * s : ℕ) : ℤ) := by
    push_cast
    ring
  rw [he, width]
  omega

theorem sum_width_eight (d p j : ℕ) :
    ((∑ n ∈ Finset.range j, width 8 (d + 8) (p / 12) n : ℕ) : ℤ) =
      ∑ n ∈ Finset.range j, max ((d : ℤ) + 8 - n + (8 - 2 * (n : ℤ)) * ((p / 12 : ℕ) : ℤ)) 0 := by
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [width_int]
  push_cast
  rfl

#print axioms Bounded.hasse_coeff
#print axioms numerator_term_bound
#print axioms numerator_bound
#print axioms jet_degree
#print axioms layer_rank
#print axioms mem_ker_joint
#print axioms ker_joint_succ
#print axioms joint_step
#print axioms joint_rank_of_layers
#print axioms kernel_rank
#print axioms joint_rank
#print axioms width_int
#print axioms sum_width_eight

end DyadicNine.Pole
end
