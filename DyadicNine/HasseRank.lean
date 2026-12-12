module

public import DyadicNine.HasseDerivative
public import DyadicNine.PoleTranslate
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The shifted lift yields one center for all rational layers. A field of
fractions of ℚ[X] embeds by X ↦ j. The scaled Euler derivative preserves
its image and induces the required rational connection.
-/

@[expose] public noncomputable section
namespace DyadicNine.Hasse

open Ramanujan LaurentEuler Pole Polynomial Module
open scoped Differential
local notation "L" => LaurentSeries ℚ

def A : ℚ[X] := X + Riccati.barX
def C₀ : ℚ[X] := Riccati.potential * C (1 / 4)
def T : ℚ[X] := elliptic 1728

theorem degree_A : A.natDegree ≤ 1 := (Riccati.edge_X.add Riccati.edge_barX).deg
theorem degree_C₀ : C₀.natDegree ≤ 2 := (Riccati.edge_potential.scale (1 / 4)).deg

variable (F : Type*) [Field F] [Algebra ℚ[X] F] [IsFractionRing ℚ[X] F]

def embed : F →+* L :=
  IsFractionRing.lift (g := (aeval j : ℚ[X] →ₐ[ℚ] L).toRingHom)
    (transcendental_iff_injective.mp transcendental_j)

theorem embed_poly (b : ℚ[X]) : embed F (algebraMap ℚ[X] F b) = aeval j b :=
  IsFractionRing.lift_algebraMap
    (g := (aeval j : ℚ[X] →ₐ[ℚ] L).toRingHom)
    (transcendental_iff_injective.mp transcendental_j) b

theorem embed_T : embed F (algebraMap ℚ[X] F T) = j * (j - 1728) := by
  rw [embed_poly, T, elliptic, map_mul, map_sub, aeval_X, aeval_C, map_ofNat]

def deltaJ : Derivation ℚ L L := (aeval j T * M⁻¹) • theta

theorem deltaJ_poly (b : ℚ[X]) : deltaJ (aeval j b) = aeval j (T * b.derivative) := by
  change aeval j T * M⁻¹ * theta (aeval j b) = _
  rw [theta_aeval, mul_assoc, inv_mul_cancel_left₀ M_ne_zero, map_mul]

theorem deltaJ_stable (x : F) : ∃ y : F, embed F y = deltaJ (embed F x) := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective ℚ[X] x
  let φ := algebraMap ℚ[X] F
  refine ⟨(φ b)⁻¹ ^ 2 * (φ b * φ (T * a.derivative) - φ a * φ (T * b.derivative)), ?_⟩
  unfold φ
  simp only [map_mul, map_pow, map_inv₀, map_sub, map_div₀, embed_poly,
    Derivation.leibniz_div, smul_eq_mul, deltaJ_poly]

def fieldDelta : F →+ F where
  toFun x := (deltaJ_stable F x).choose
  map_zero' := by
    apply (embed F).injective
    rw [(deltaJ_stable F 0).choose_spec, map_zero, map_zero]
  map_add' x y := by
    apply (embed F).injective
    rw [(deltaJ_stable F (x+y)).choose_spec, map_add, map_add, map_add,
      (deltaJ_stable F x).choose_spec, (deltaJ_stable F y).choose_spec]

theorem embed_delta (x : F) :
    embed F (fieldDelta F x) = deltaJ (embed F x) := (deltaJ_stable F x).choose_spec

@[instance_reducible] def diff : Differential F :=
  ⟨Derivation.mk' (fieldDelta F).toIntLinearMap (by
    intro x y
    apply (embed F).injective
    change embed F (fieldDelta F (x*y)) = embed F (x * fieldDelta F y + y * fieldDelta F x)
    rw [embed_delta, map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add,
      map_mul, map_mul, embed_delta, embed_delta])⟩

attribute [local instance] diff

theorem compatible : Compatible T F := by
  intro b
  apply (embed F).injective
  change embed F (fieldDelta F (algebraMap ℚ[X] F b)) = _
  rw [embed_delta, embed_poly, deltaJ_poly, embed_poly]

def center (p : ℕ) (h : ℚ[X]) : F :=
  argument F (1728 : ℚ) (alpha p) (beta p) ((half p : ℚ)⁻¹ / 2) h

theorem embed_center (p : ℕ) (h : ℚ[X]) :
    embed F (center F p h) = j * (j - 1728) * approximation p h / 2 := by
  unfold center argument approximation logSlope
  dsimp only
  simp only [map_mul, map_neg, map_sub, map_div₀, embed_poly, elliptic, aeval_X, aeval_C,
    map_ofNat, map_inv₀, map_natCast]
  ring

theorem embed_translate {p : ℕ} (hp : 11 ≤ p) (h : ℚ[X]) :
    embed F (center F p h) + embed F (algebraMap ℚ[X] F T) * ((p : L) * (xi p h / 2)) =
      j * (j - 1728) * u / 2 := by
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  have hp0 : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [embed_center, embed_T, xi, ← mul_div_assoc, mul_div_cancel₀ _ hp0]
  ring

variable [Algebra ℚ F] [IsScalarTower ℚ ℚ[X] F]

def graded (p : ℕ) (h : ℚ[X]) (d n : ℕ) :
    (Fin 9 → degreeLT ℚ d) →ₗ[ℚ] F :=
  let φ := algebraMap ℚ[X] F
  layers ℚ d (φ A) (φ C₀) (φ T) (center F p h) n

variable [CharZero F] {p : ℕ}

theorem graded_translation (hp : 11 ≤ p) (h : ℚ[X]) {d n : ℕ}
    (v : Fin 9 → degreeLT ℚ d) (hn : n ≤ 8) :
    letI := (embed F).toAlgebra
    let φ := algebraMap ℚ[X] F
    (p : L) ^ n * JetConnection.jet (M ^ 4) (M⁻¹ * (j * (j - 1728))) (j * (j - 1728) * u / 2) n
        (columns ℚ d (φ A) (φ C₀) v) =
      ∑ i ∈ Finset.Icc n 8, (p : L) ^ i * (multiplier n i : L) * M ^ 4 * M⁻¹ ^ n *
        (xi p h / 2) ^ (i - n) * embed F (graded F p h d i v) := by
  let := (embed F).toAlgebra
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℚ L).injective
  let φ := algebraMap ℚ[X] F
  have ht := column_grades (φ A) (φ C₀) (φ T) (center F p h) (M ^ 4) M⁻¹ (p : L)
    (xi p h / 2) v hn
  dsimp only at ht
  have hz : algebraMap F L (center F p h) + algebraMap F L (φ T) * ((p : L) * (xi p h / 2)) =
      j * (j - 1728) * u / 2 := embed_translate F hp h
  have hT : algebraMap F L (φ T) = j * (j - 1728) := embed_T F
  rw [hz, hT] at ht
  exact ht

theorem ranked_lift [Fact p.Prime] (hp : 11 ≤ p) :
    ∃ B : ℚ[X], IsLift p B ∧ ∃ N : ℕ, let h := shift B p N
      Good T h ∧ h.natDegree = p / 12 ∧ h.leadingCoeff = (-1) ^ half p ∧
      (∀ n, h.coeff n ∈ integers p) ∧ approximation p h ∈ regular p ∧ xi p h ∈ regular p ∧
      ∀ d l : ℕ, l ≤ 9 →
        (finrank ℚ (LinearMap.range (joint (graded F p h d) l)) : ℤ) ≤
          ∑ n ∈ Finset.range l,
            max ((d : ℤ) + 8 - n + (8 - 2 * (n : ℤ)) * ((p / 12 : ℕ) : ℤ)) 0 := by
  obtain ⟨B, hb⟩ := exists_lift hp
  have ht : (half p : ℚ)⁻¹ / 2 ≠ 0 := div_ne_zero
    (inv_ne_zero (Nat.cast_ne_zero.mpr (by unfold half; omega))) (by norm_num)
  obtain ⟨N, hg, hd, hl, hr⟩ := shifted_columns_rank (F := F) (e := (1728 : ℚ))
    (alpha p) (beta p) (compatible F) degree_A degree_C₀ (by omega : 0 < p) ht hb.1 hb.2.1
  obtain ⟨ha, hx⟩ := shifted_regular hp hb hg.1 hd hl
  exact ⟨B, hb, N, hg, hd, hl.trans hb.2.2.1, shift_mem hb N, ha, hx, hr⟩

#print axioms degree_A
#print axioms degree_C₀
#print axioms embed_poly
#print axioms embed_T
#print axioms deltaJ_poly
#print axioms deltaJ_stable
#print axioms embed_delta
#print axioms compatible
#print axioms embed_center
#print axioms embed_translate
#print axioms graded_translation
#print axioms ranked_lift

end DyadicNine.Hasse
end

