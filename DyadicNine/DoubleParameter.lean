module

public import DyadicNine.LevelTwoSeries
public import DyadicNine.LaurentSign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Base field inside the Laurent series with square-root parameter.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

open LevelTwo LaurentSign Ramanujan IntermediateField
local notation "L" => LaurentSeries ℚ
def signRing : L →+* L := sign.toRingHom
def dblRing : L →+* L := dbl.toRingHom
attribute [local instance] LevelTwo.charL

def base : IntermediateField ℚ L := adjoin ℚ {dbl j}
def J : base := ⟨dbl j, subset_adjoin ℚ _ (Set.mem_singleton _)⟩
def T : base := J*(J-1728)
def H : L := algebraMap base L T / dbl M

theorem map_J : algebraMap base L J = dbl j := rfl

theorem map_T : algebraMap base L T = dbl j * (dbl j - 1728) := by
  rw [T, map_mul, map_sub, map_ofNat, map_J]

theorem sign_dbl (f : L) : sign (dbl f) = dbl f := sign_expand_two f

theorem sign_base (t : base) : sign (algebraMap base L t) = algebraMap base L t := by
  refine adjoin_induction ℚ (s := {dbl j}) (motive := fun y _ => sign y = y) ?_ ?_ ?_ ?_ ?_
    t.property
  · rintro _ (rfl : _ = dbl j)
    exact sign_dbl j
  · intro a
    exact signRing.map_rat_algebraMap a
  · intro a b _ _ ha hb
    rw [map_add, ha, hb]
  · intro a _ ha
    rw [map_inv₀, ha]
  · intro a b _ _ ha hb
    rw [map_mul, ha, hb]

def invol : L →ₐ[base] L where
  toRingHom := signRing
  commutes' := sign_base

theorem order_x : x.order = 1 := by
  have h := congrArg HahnSeries.order x_delta
  rw [HahnSeries.order_mul x_ne delta_ne_zero, dbl, order_expand_two, order_delta] at h
  omega

theorem sign_x : sign x ≠ x := sign_ne_of_odd_order (by rw [order_x]; exact odd_one)

theorem dual_ne : dual x ≠ 0 :=
  div_ne_zero one_ne_zero (mul_ne_zero (by norm_num) x_ne)

theorem sign_dual : sign (dual x) ≠ dual x := by
  unfold dual
  rw [map_div₀, map_one, map_mul, map_ofNat, one_div, one_div]
  intro he
  exact sign_x (mul_left_cancel₀ (by norm_num : (4096:L) ≠ 0) (inv_injective he))

theorem m_ne : dbl M ≠ 0 := (map_ne_zero_iff dbl dbl.injective).mpr M_ne_zero

theorem half_dbl (f : L) : half (dbl f) = dbl (LaurentEuler.theta f) := half_expand_two f

def θ : Derivation ℚ L L :=
  ModularRiccati.ratDerivation half.toLinearMap.toAddMonoidHom half.leibniz

def D : Derivation ℚ L L := (dbl M)⁻¹ • θ

theorem θ_half (f : L) : θ f = half f := rfl

theorem θ_m : θ (dbl j) = dbl M := half_dbl j

theorem D_coord : D (dbl j) = 1 := by
  change (dbl M)⁻¹ * θ (dbl j) = 1
  rw [θ_m, inv_mul_cancel₀ m_ne]

theorem trans : Transcendental ℚ (dbl j) := Riccati.coord_transcendental D_coord

theorem T_ne : algebraMap base L T ≠ 0 := by
  rw [map_T]
  exact Riccati.pole_ne_zero D_coord

theorem H_ne : H ≠ 0 := div_ne_zero T_ne m_ne

theorem sign_residual : sign LevelTwo.residual = LevelTwo.residual := by
  rw [LevelTwo.residual, map_div₀, map_neg, map_mul, map_mul, map_ofNat, map_ofNat, sign_dbl, sign_dbl]

theorem no_residual : ∀ f : L, half f ≠ LevelTwo.residual :=
  half_ne_of_coeff_zero_ne (by rw [residual_coeff]; norm_num)

theorem half_shift (c : ℚ) : half^[9] (shift c) =
    LevelTwo.residual - 2 * ((dbl M)^5 * force (dual x)) := by
  rw [iterate_half, show (2:L)^9 = 512 by norm_num, second]

#print axioms map_J
#print axioms map_T
#print axioms sign_dbl
#print axioms sign_base
#print axioms order_x
#print axioms sign_x
#print axioms dual_ne
#print axioms sign_dual
#print axioms m_ne
#print axioms half_dbl
#print axioms θ_half
#print axioms θ_m
#print axioms D_coord
#print axioms trans
#print axioms T_ne
#print axioms H_ne
#print axioms sign_residual
#print axioms no_residual
#print axioms half_shift

end DyadicNine.DoubleParameter
end
