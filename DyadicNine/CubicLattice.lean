module

public import DyadicNine.ConcreteCyclicity
public import DyadicNine.JetOrbit
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
The lattice with polynomial coordinates in the power basis of the
cubic and the monomial basis of the jets is stable under the connection.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

open LevelTwo Polynomial Differential JetConnection
local notation "L" => LaurentSeries ℚ
local notation "ξ" => AdjoinRoot.root (CubicCover.cover J)
local notation "ι" => algebraMap base E
attribute [local instance] LevelTwo.charL diffL diffK diffKL diffE diffKE
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

abbrev polyBase : Subalgebra ℚ base := (aeval J : ℚ[X] →ₐ[ℚ] base).range

theorem J_mem_polyBase : J ∈ polyBase := ⟨X, aeval_X J⟩

theorem inv_nat_mem_polyBase (n : ℕ) : (n : base)⁻¹ ∈ polyBase := by
  refine ⟨C (n : ℚ)⁻¹, ?_⟩
  change aeval J (C (n : ℚ)⁻¹) = (n : base)⁻¹
  rw [aeval_C, map_inv₀, map_natCast]

theorem delta_aeval (p : ℚ[X]) : (aeval J p)′ = T * aeval J (derivative p) := by
  have h (P : ℚ[X]) : algebraMap base L (aeval J P) = aeval (dbl Ramanujan.j) P :=
    (aeval_algHom_apply base.val J P).symm
  apply (algebraMap base L).injective
  rw [← deriv_algebraMap, scaled_D, map_mul, h, h, D.comp_aeval_eq, D_coord,
    smul_eq_mul, mul_one]

theorem delta_mem_polyBase {t : base} (ht : t ∈ polyBase) : t′ ∈ polyBase := by
  obtain ⟨p, rfl⟩ := ht
  change (aeval J p)′ ∈ polyBase
  rw [delta_aeval]
  exact mul_mem (mul_mem J_mem_polyBase (sub_mem J_mem_polyBase (ofNat_mem _ 1728)))
    ⟨derivative p, rfl⟩

theorem a_mem_polyBase : a ∈ polyBase :=
  sub_mem (mul_mem (ofNat_mem _ 2) J_mem_polyBase) (ofNat_mem _ 1728)

theorem c_mem_polyBase : c ∈ polyBase := by
  rw [c, div_eq_mul_inv]
  exact mul_mem ⟨Riccati.potential, rfl⟩ (inv_nat_mem_polyBase 4)

section Coordinate
variable {F : Type*} [Field F] {x y : F}

theorem cover_factor (hz : (1 + 256*x)^3 = y*x) :
    (512*x-1)^2 * (1+64*x) = (y-1728)*x := by
  linear_combination hz

theorem cover_units (hx : x ≠ 0) (hy : y*(y-1728) ≠ 0) (hz : (1+256*x)^3 = y*x) :
    1+256*x ≠ 0 ∧ 512*x-1 ≠ 0 ∧ 1+64*x ≠ 0 := by
  have ha : (1+256*x)^3 ≠ 0 := hz.symm ▸ mul_ne_zero (left_ne_zero_of_mul hy) hx
  have hb : (512*x-1)^2 * (1+64*x) ≠ 0 := by
    rw [cover_factor hz]
    exact mul_ne_zero (right_ne_zero_of_mul hy) hx
  exact ⟨fun h => ha (by rw [h, zero_pow (by decide)]),
    fun h => hb (by rw [h, zero_pow (by decide), zero_mul]), right_ne_zero_of_mul hb⟩

theorem cover_delta [Differential F] (hx : x ≠ 0) (hy : y*(y-1728) ≠ 0)
    (hz : (1+256*x)^3 = y*x) (dy : y′ = y*(y-1728)) :
    x′ = (1+256*x)*(512*x-1)*(1+64*x) := by
  obtain ⟨ha,hb,_⟩ := cover_units hx hy hz
  have hd := congrArg (deriv : Derivation ℤ F F) hz
  rw [Derivation.leibniz_pow, map_add, Derivation.map_one_eq_zero,
    Derivation.leibniz, show (256 : F)′ = 0 from deriv.map_natCast 256,
    Derivation.leibniz, dy] at hd
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.reduceSub, Nat.cast_ofNat] at hd
  apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 ha) hb)
  calc
    _ = y*(y-1728)*x^2 := by linear_combination x * hd - x′ * hz
    _ = (y*x)*((y-1728)*x) := by ring
    _ = _ := by rw [← hz, ← cover_factor hz]; ring

theorem force_monomial (x A B C U : F) (hx : x ≠ 0) (ha : A ≠ 0)
    (hb : B ≠ 0) (hc : C ≠ 0) :
    (A^3/x * (B^2*C/x))^9 * (x*U/C^2 / (B*A^2/x)^5) =
      (x⁻¹)^12 * U * A^17 * C^7 * B^13 := by
  field_simp

theorem cover_force (hx : x ≠ 0) (hy : y*(y-1728) ≠ 0) (hz : (1+256*x)^3 = y*x) :
    (y*(y-1728))^9 * force x =
      (x⁻¹)^12 * (1+496*x) * (1+256*x)^17 * (1+64*x)^7 * (512*x-1)^13 := by
  obtain ⟨ha,hb,hc⟩ := cover_units hx hy hz
  have he := force_monomial x _ _ _ (1+496*x) hx ha hb hc
  rw [(div_eq_iff hx).mpr hz, (div_eq_iff hx).mpr (cover_factor hz)] at he
  exact he

end Coordinate

theorem lattice_root_ne : ξ ≠ 0 := by
  intro h
  apply x₀_ne
  rw [← root₀, h, map_zero]

theorem lattice_cover : (1+256*ξ)^3 = ι J * ξ := by
  apply σ₀.injective
  change σ₀ ((1+256*ξ)^3) = σ₀ (ι J * ξ)
  rw [map_pow, map_add, map_one, map_mul, map_ofNat, map_mul, σ₀.commutes, root₀]
  exact (div_eq_iff x₀_ne).mp Z₀

theorem lattice_T_ne : ι J * (ι J-1728) ≠ 0 := by
  have ht : T ≠ 0 := fun h => T_ne (by rw [h, map_zero])
  have he := (map_ne_zero_iff ι (algebraMap base E).injective).mpr ht
  rwa [T, map_mul, map_sub, map_ofNat] at he

theorem delta_root : ξ′ = (1+256*ξ)*(512*ξ-1)*(1+64*ξ) := by
  apply cover_delta lattice_root_ne lattice_T_ne lattice_cover
  rw [deriv_algebraMap, delta_J, T, map_mul, map_sub, map_ofNat]

theorem factorial_mul_g : (Nat.factorial 8 : E)*g =
    (ξ⁻¹)^12 * (1+496*ξ) * (1+256*ξ)^17 * (1+64*ξ)^7 * (512*ξ-1)^13 := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap base E).injective
  have hn : (Nat.factorial 8 : E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [g, CubicCover.forcing, mul_div_cancel₀ _ hn, T, map_mul, map_sub, map_ofNat]
  exact cover_force lattice_root_ne lattice_T_ne lattice_cover

/-- Power-basis coordinates of the cubic component over the polynomial ring. -/
abbrev integralCubic (e : E) : Prop :=
  ∃ p q r : base, p ∈ polyBase ∧ q ∈ polyBase ∧ r ∈ polyBase ∧
    e = ι p + ι q * ξ + ι r * ξ^2

def integralVector (v : V) : Prop :=
  integralCubic v.1 ∧ ∀ i : ℕ, v.2.val.coeff i ∈ polyBase

namespace integralCubic

variable {e f : E}

theorem of_base {t : base} (ht : t ∈ polyBase) : integralCubic (ι t) :=
  ⟨t, 0, 0, ht, zero_mem _, zero_mem _, by simp⟩

theorem zero : integralCubic 0 := by
  simpa only [map_zero] using of_base (zero_mem polyBase)

theorem one : integralCubic 1 := by
  simpa only [map_one] using of_base (one_mem polyBase)

theorem root : integralCubic ξ :=
  ⟨0, 1, 0, zero_mem _, one_mem _, zero_mem _, by simp⟩

theorem root_sq : integralCubic (ξ^2) :=
  ⟨0, 0, 1, zero_mem _, zero_mem _, one_mem _, by simp⟩

theorem root_cube : integralCubic (ξ^3) := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap base E).injective
  have hi : (16777216 : base)⁻¹ ∈ polyBase := inv_nat_mem_polyBase 16777216
  refine ⟨-(16777216 : base)⁻¹, (J-768)*16777216⁻¹, -(196608*16777216⁻¹),
    neg_mem hi, mul_mem (sub_mem J_mem_polyBase (ofNat_mem _ 768)) hi,
    neg_mem (mul_mem (ofNat_mem _ 196608) hi), ?_⟩
  simp only [map_neg, map_mul, map_sub, map_inv₀, map_ofNat]
  linear_combination lattice_cover / 16777216

theorem root_inv : integralCubic (ξ⁻¹) := by
  refine ⟨J-768, -196608, -16777216, sub_mem J_mem_polyBase (ofNat_mem _ 768),
    neg_mem (ofNat_mem _ 196608), neg_mem (ofNat_mem _ 16777216), ?_⟩
  simp only [map_neg, map_sub, map_ofNat]
  apply mul_left_cancel₀ lattice_root_ne
  rw [mul_inv_cancel₀ lattice_root_ne]
  linear_combination lattice_cover

theorem add (he : integralCubic e) (hf : integralCubic f) : integralCubic (e+f) := by
  obtain ⟨p, q, r, hp, hq, hr, rfl⟩ := he
  obtain ⟨u, v, w, hu, hv, hw, rfl⟩ := hf
  refine ⟨p+u, q+v, r+w, add_mem hp hu, add_mem hq hv, add_mem hr hw, ?_⟩
  simp only [map_add]
  ring

theorem scale (he : integralCubic e) {t : base} (ht : t ∈ polyBase) :
    integralCubic (ι t * e) := by
  obtain ⟨p, q, r, hp, hq, hr, rfl⟩ := he
  refine ⟨t*p, t*q, t*r, mul_mem ht hp, mul_mem ht hq, mul_mem ht hr, ?_⟩
  simp only [map_mul]
  ring

theorem mul_root (he : integralCubic e) : integralCubic (e*ξ) := by
  obtain ⟨p, q, r, hp, hq, hr, rfl⟩ := he
  rw [show (ι p + ι q * ξ + ι r * ξ^2) * ξ =
    ι p * ξ + ι q * ξ^2 + ι r * ξ^3 by ring]
  exact ((root.scale hp).add (root_sq.scale hq)).add (root_cube.scale hr)

theorem mul (he : integralCubic e) (hf : integralCubic f) : integralCubic (e*f) := by
  obtain ⟨p, q, r, hp, hq, hr, rfl⟩ := hf
  rw [show e * (ι p + ι q * ξ + ι r * ξ^2) =
    ι p * e + ι q * (e * ξ) + ι r * (e * ξ * ξ) by ring]
  exact ((he.scale hp).add (he.mul_root.scale hq)).add (he.mul_root.mul_root.scale hr)

theorem pow (he : integralCubic e) (n : ℕ) : integralCubic (e^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul he

theorem linear (n : ℕ) : integralCubic (1+(n:E)*ξ) := by
  refine ⟨1, n, 0, one_mem _, natCast_mem _ n, zero_mem _, ?_⟩
  rw [map_one, map_natCast, map_zero, zero_mul, add_zero]

theorem shifted : integralCubic (512*ξ-1) := by
  refine ⟨-1, 512, 0, neg_mem (one_mem _), ofNat_mem _ 512, zero_mem _, ?_⟩
  rw [map_neg, map_one, map_ofNat, map_zero]
  ring

theorem delta_root_mem : integralCubic ξ′ := by
  rw [delta_root]
  exact ((linear 256).mul shifted).mul (linear 64)

theorem forcing_mem : integralCubic g := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap base E).injective
  have hn : (Nat.factorial 8 : E) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h : integralCubic ((Nat.factorial 8 : E)*g) := by
    rw [factorial_mul_g]
    exact ((((root_inv.pow 12).mul (linear 496)).mul ((linear 256).pow 17)).mul
      ((linear 64).pow 7)).mul (shifted.pow 13)
  have hh := h.scale (inv_nat_mem_polyBase (Nat.factorial 8))
  rwa [map_inv₀, map_natCast, inv_mul_cancel_left₀ hn] at hh

theorem delta (he : integralCubic e) : integralCubic e′ := by
  obtain ⟨p, q, r, hp, hq, hr, rfl⟩ := he
  rw [sq, map_add, map_add]
  have mult {u v : E} (hu : integralCubic u) (hu' : integralCubic u′)
      (hv : integralCubic v) (hv' : integralCubic v′) : integralCubic ((u*v)′) := by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact (hu.mul hv').add (hv.mul hu')
  have coeff {t : base} (ht : t ∈ polyBase) : integralCubic ((ι t)′) := by
    rw [deriv_algebraMap]
    exact of_base (delta_mem_polyBase ht)
  exact ((coeff hp).add (mult (of_base hq) (coeff hq) root delta_root_mem)).add
    (mult (of_base hr) (coeff hr) (root.mul root) (mult root delta_root_mem root delta_root_mem))

end integralCubic

theorem coeff_act_mem_polyBase {p : base[X]} (hp : ∀ i, p.coeff i ∈ polyBase) (i : ℕ) :
    (act a c p).coeff i ∈ polyBase := by
  rw [show act a c p = mapCoeffs p + C c * derivative p +
      C a * (X * derivative p) + X * (C 8 * p - X * derivative p) by unfold act; ring]
  rw [coeff_add, coeff_add, coeff_add, coeff_mapCoeffs, coeff_C_mul,
    coeff_derivative, coeff_C_mul, Darboux.coeff_euler]
  refine add_mem (add_mem (add_mem (delta_mem_polyBase (hp i))
    (mul_mem c_mem_polyBase (mul_mem (hp _) (add_mem (natCast_mem _ i) (one_mem _)))))
    (mul_mem a_mem_polyBase (mul_mem (natCast_mem _ i) (hp i)))) ?_
  cases i with
  | zero => rw [coeff_X_mul_zero]; exact zero_mem _
  | succ n =>
    rw [coeff_X_mul, coeff_sub, coeff_C_mul, Darboux.coeff_euler]
    exact sub_mem (mul_mem (ofNat_mem _ 8) (hp n)) (mul_mem (natCast_mem _ n) (hp n))

namespace integralVector

variable {v w : V}

theorem zero : integralVector 0 := by
  refine ⟨integralCubic.zero, fun i => ?_⟩
  change (0 : base[X]).coeff i ∈ polyBase
  simp

theorem add (hv : integralVector v) (hw : integralVector w) : integralVector (v+w) := by
  refine ⟨hv.1.add hw.1, fun i => ?_⟩
  change (v.2.val + w.2.val).coeff i ∈ polyBase
  rw [coeff_add]
  exact add_mem (hv.2 i) (hw.2 i)

theorem sum {I : Type*} {s : Finset I} {f : I → V} (hf : ∀ i ∈ s, integralVector (f i)) :
    integralVector (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

theorem smul (hv : integralVector v) {t : base} (ht : t ∈ polyBase) :
    integralVector (t • v) := by
  constructor
  · change integralCubic (t • v.1)
    rw [Algebra.smul_def]
    exact hv.1.scale ht
  · intro i
    change (t • v.2.val).coeff i ∈ polyBase
    rw [smul_eq_C_mul, coeff_C_mul]
    exact mul_mem ht (hv.2 i)

theorem root_pow (n : ℕ) : integralVector (ξ^n, 0) := by
  refine ⟨integralCubic.root.pow n, fun i => ?_⟩
  change (0 : base[X]).coeff i ∈ polyBase
  simp

theorem seed : integralVector (JetConnection.seed base E) := by
  refine ⟨integralCubic.zero, fun i => ?_⟩
  change (1 : base[X]).coeff i ∈ polyBase
  cases i with
  | zero => simp
  | succ n =>
    rw [coeff_eq_zero_of_natDegree_lt (by rw [natDegree_one]; exact Nat.succ_pos n)]
    exact zero_mem _

theorem nabla (hv : integralVector v) : integralVector (DoubleParameter.nabla v) := by
  constructor
  · change integralCubic (v.1′ + topCoeff base v.2 • g)
    rw [topCoeff_apply, Algebra.smul_def]
    exact hv.1.delta.add (integralCubic.forcing_mem.scale (hv.2 8))
  · exact coeff_act_mem_polyBase hv.2

theorem iterate (hv : integralVector v) (n : ℕ) :
    integralVector (DoubleParameter.nabla^[n] v) := by
  induction n with
  | zero => exact hv
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.nabla

end integralVector

#print axioms J_mem_polyBase
#print axioms inv_nat_mem_polyBase
#print axioms delta_aeval
#print axioms delta_mem_polyBase
#print axioms a_mem_polyBase
#print axioms c_mem_polyBase
#print axioms cover_factor
#print axioms cover_units
#print axioms cover_delta
#print axioms force_monomial
#print axioms cover_force
#print axioms lattice_root_ne
#print axioms lattice_cover
#print axioms lattice_T_ne
#print axioms delta_root
#print axioms factorial_mul_g
#print axioms integralCubic.of_base
#print axioms integralCubic.zero
#print axioms integralCubic.one
#print axioms integralCubic.root
#print axioms integralCubic.root_sq
#print axioms integralCubic.root_cube
#print axioms integralCubic.root_inv
#print axioms integralCubic.add
#print axioms integralCubic.scale
#print axioms integralCubic.mul_root
#print axioms integralCubic.mul
#print axioms integralCubic.pow
#print axioms integralCubic.linear
#print axioms integralCubic.shifted
#print axioms integralCubic.delta_root_mem
#print axioms integralCubic.forcing_mem
#print axioms integralCubic.delta
#print axioms coeff_act_mem_polyBase
#print axioms integralVector.zero
#print axioms integralVector.add
#print axioms integralVector.sum
#print axioms integralVector.smul
#print axioms integralVector.root_pow
#print axioms integralVector.seed
#print axioms integralVector.nabla
#print axioms integralVector.iterate

end DyadicNine.DoubleParameter
end
