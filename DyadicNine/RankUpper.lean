module

public import DyadicNine.RankThreshold
public import DyadicNine.RawJetDet
public import DyadicNine.PolynomialOrders
public import DyadicNine.CubicLattice
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
Exact determinant change for the twelve evaluations. All orbit
coordinates are polynomial in the base coordinate.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

open LevelTwo LaurentSign JetConnection Polynomial Differential
local notation "L" => LaurentSeries ℚ
local notation "ξ" => AdjoinRoot.root (CubicCover.cover J)
attribute [local instance] LevelTwo.charL diffL diffK diffKL diffE diffKE
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 1250000
set_option maxRecDepth 4096

def mono (i : Fin 9) : degreeLT base 9 :=
  ⟨X^i.val, by
    rw [mem_degreeLT, degree_X_pow]
    exact WithBot.coe_lt_coe.mpr i.isLt⟩

def raw : Idx → V := Sum.elim (fun i => (ξ^i.val, 0)) (fun i => (0, mono i))

theorem raw_jet_sum (p : degreeLT base 9) :
    (∑ i : Fin 9, p.val.coeff i.val • raw (.inr i)) = ((0:E),p) := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact Finset.sum_eq_zero fun i _ => smul_zero (p.val.coeff i.val)
  · apply Subtype.ext
    rw [Prod.snd_sum, Submodule.coe_sum]
    change (∑ i : Fin 9, p.val.coeff i.val • (X^i.val : base[X])) = p.val
    simp only [smul_eq_C_mul, C_mul_X_pow_eq_monomial]
    exact (p.val.sum_fin (monomial ·) (by simp) (mem_degreeLT.mp p.property)).trans
      p.val.sum_monomial_eq

theorem raw_cubic_sum (p q r : base) :
    (∑ i : Fin 3, ![p,q,r] i • raw (.inl i)) =
      (algebraMap base E p + algebraMap base E q * ξ + algebraMap base E r * ξ^2, 0) := by
  rw [Fin.sum_univ_three]
  apply Prod.ext
  · change p • ((ξ:E)^0) + q • ((ξ:E)^1) + r • ((ξ:E)^2) = _
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, pow_zero, pow_one, mul_one]
  · change p • (0:degreeLT base 9) + q • (0:degreeLT base 9) + r • (0:degreeLT base 9) = 0
    rw [smul_zero, smul_zero, smul_zero, add_zero, add_zero]

theorem representation {v : V} (hv : integralVector v) :
    ∃ w : Idx → base, (∀ i, w i ∈ polyBase) ∧ v = ∑ i, w i • raw i := by
  obtain ⟨⟨p,q,r,hp,hq,hr,he⟩, ht⟩ := hv
  refine ⟨Sum.elim ![p,q,r] (fun i => v.2.val.coeff i.val), ?_, ?_⟩
  · rintro (i|i)
    · fin_cases i
      · exact hp
      · exact hq
      · exact hr
    · exact ht i
  · rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [raw_cubic_sum, raw_jet_sum, ← he]
    exact (show (v.1, (0:degreeLT base 9)) + ((0:E), v.2) = v by simp).symm

theorem obs_cubic (s : ℚ) (i j : Fin 3) :
    observations s (.inl j) (raw (.inl i)) =
      cubicBlock (dbl x) (dual x) (sign (dual x)) i j := by
  have h₂ : σ₂ ξ = sign (dual x) := by rw [← swap, root₁]
  fin_cases j
  · change row₀ s (ξ^i.val, 0) = (dbl x)^i.val
    rw [row₀, realization_apply]
    change σ₀ (ξ^i.val) + pairing _ _ _ _ _ _ (0:base[X]) = _
    rw [map_zero, add_zero, map_pow, root₀]
  · change row₁ s (ξ^i.val, 0) = (sign (dual x))^i.val - (dual x)^i.val
    rw [row₁, realization_apply]
    change σ₂ (ξ^i.val) - σ₁ (ξ^i.val) + pairing _ _ _ _ _ _ (0:base[X]) = _
    rw [map_zero, add_zero, map_pow, map_pow, h₂, root₁]
  · change σ₁ (ξ^i.val) = (dual x)^i.val
    rw [map_pow, root₁]

def offBlock (s : ℚ) : Matrix (Fin 9) (Fin 3) L :=
  Matrix.of fun i j => observations s (.inl j) (raw (.inr i))

theorem obs_blocks (s : ℚ) :
    RowDet.applyRows (observations s) raw =
      Matrix.fromBlocks (cubicBlock (dbl x) (dual x) (sign (dual x))) 0 (offBlock s) jetBlock := by
  apply Matrix.ext
  intro i j
  rcases i with i | i <;> rcases j with j | j
  · exact obs_cubic s i j
  · change jet (K := base) b₄ H z j.val 0 = 0
    exact map_zero _
  · rfl
  · rfl

set_option maxHeartbeats 160000 in
theorem obs_det_mul (A B : Matrix Idx Idx L) :
    (A * B).det = A.det * B.det := Matrix.det_mul A B

set_option maxHeartbeats 160000 in
theorem obs_map_det (f : base →+* L) (A : Matrix Idx Idx base) :
    (f.mapMatrix A).det = f A.det := (f.map_det A).symm

set_option maxHeartbeats 160000 in
theorem embed_det (A : Matrix Idx Idx base) :
    ((algebraMap base L).mapMatrix A).det = algebraMap base L A.det := by
  exact obs_map_det (algebraMap base L) A

set_option maxHeartbeats 400000 in
theorem obs_mul (f : Idx → V →ₗ[base] L) (b y : Idx → V) (A : Matrix Idx Idx base)
    (ha : ∀ i, y i = ∑ j, A i j • b j) :
    RowDet.applyRows f y = (algebraMap base L).mapMatrix A * RowDet.applyRows f b := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, RowDet.applyRows, Matrix.of_apply, ha, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, Algebra.smul_def]
  rfl

set_option maxHeartbeats 400000 in
theorem obs_det (f : Idx → V →ₗ[base] L) (b y : Idx → V) (A : Matrix Idx Idx base)
    (ha : ∀ i, y i = ∑ j, A i j • b j) :
    (RowDet.applyRows f y).det = algebraMap base L A.det * (RowDet.applyRows f b).det := by
  have he := congrArg Matrix.det (obs_mul f b y A ha)
  exact he.trans ((obs_det_mul _ _).trans
    (congrArg (fun t : L => t * (RowDet.applyRows f b).det) (embed_det A)))

set_option maxHeartbeats 240000 in
theorem upper_factor {v : V} (hv : v.2 ≠ 0) (hi : integralVector v) (s : ℚ) :
    ∃ t : base, t ∈ polyBase ∧ t ≠ 0 ∧
      (test s v).det = algebraMap base L t * (RowDet.applyRows (observations s) raw).det := by
  have ha : ∀ i, ∃ w : Idx → base, (∀ j, w j ∈ polyBase) ∧
      orbitRows v i = ∑ j, w j • raw j := by
    intro i
    exact representation (v := orbitRows v i) (hi.iterate (index i).val)
  choose w hm he using ha
  let A : Matrix Idx Idx base := Matrix.of w
  refine ⟨A.det, ?_, ?_, ?_⟩
  · exact RowDet.det_mem (K := base) (R := ℚ) polyBase A hm
  · exact RowDet.det_ne raw (orbitRows v) A (orbitIndependent v hv) he
  · unfold test
    exact obs_det (observations s) raw (orbitRows v) A he

theorem upper_scalar {t : base} (ht : t ∈ polyBase) (hn : t ≠ 0) :
    ∃ n : ℤ, n ≤ 0 ∧ ExactOrder n (algebraMap base L t) :=
  order_of_poly_mem (K := base) (J := J) (t := t) ord_J ht hn

theorem upper_test {v : V} (hv : v.2 ≠ 0) (hi : integralVector v) (s : ℚ) :
    ∃ n : ℤ, n ≤ -147 ∧ ExactOrder n (test s v).det := by
  obtain ⟨t, ht, hn, he⟩ := upper_factor hv hi s
  obtain ⟨m, hm, h⟩ := upper_scalar ht hn
  refine ⟨m + (-147), by omega, ?_⟩
  rw [he, obs_blocks]
  exact h.mul (block_order _)

theorem limit_windows {s : ℚ} {v : V} {d l₀ l₁ : ℕ} {h : Fin 9 → ℕ}
    (hi : integralVector v) (hv : v.2 ≠ 0)
    (h₀ : AtLeast (2*((l₀ : ℤ)-d-11)) (row₀ s v))
    (h₁ : AtLeast (2*((l₁ : ℤ)-d-11)-1) (row₁ s v))
    (hw : AtLeast (-2*(d : ℤ)-24) (extra v))
    (hl : ∀ i, AtLeast (2*((h i : ℤ)-d-11)) (logs v i)) (hb : Antitone h) :
    l₀ + l₁ + ∑ i, h i ≤ 12*d+126 := by
  obtain ⟨n, hn, hu⟩ := upper_test hv hi s
  have hlo := hu.upper (lower_windows h₀ h₁ hw hl hb)
  rw [← Nat.cast_sum] at hlo
  omega

#print axioms raw_jet_sum
#print axioms raw_cubic_sum
#print axioms representation
#print axioms obs_cubic
#print axioms obs_blocks
#print axioms obs_det_mul
#print axioms obs_map_det
#print axioms embed_det
#print axioms obs_mul
#print axioms obs_det
#print axioms upper_factor
#print axioms upper_scalar
#print axioms upper_test
#print axioms limit_windows

end DyadicNine.DoubleParameter
end
