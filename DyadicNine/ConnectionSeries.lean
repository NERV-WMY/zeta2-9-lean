module

public import DyadicNine.DoubleParameter
public import DyadicNine.RiccatiScale
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Differential structure on the base and the Laurent field.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

open LevelTwo LaurentSign Ramanujan Polynomial Differential
local notation "L" => LaurentSeries ℚ
attribute [local instance] LevelTwo.charL

def u₂ : L := D (dbl M) / dbl M
def z : L := algebraMap base L T * u₂ / 2
def a : base := 2*J-1728
def c : base := aeval J Riccati.potential / 4

theorem θ_P₂ : θ (dbl P) = ((dbl P)^2 - dbl Q)/12 := by
  rw [θ_half, half_dbl, theta_P, map_div₀, map_sub, map_pow, map_ofNat]

theorem θ_Q₂ : θ (dbl Q) = (dbl P*dbl Q - dbl R)/3 := by
  rw [θ_half, half_dbl, theta_Q, map_div₀, map_sub, map_mul, map_ofNat]

theorem θ_R₂ : θ (dbl R) = (dbl P*dbl R - (dbl Q)^2)/2 := by
  rw [θ_half, half_dbl, theta_R, map_div₀, map_sub, map_mul, map_pow, map_ofNat]

theorem θ_Δ₂ : θ (dbl Δ) = dbl P*dbl Δ := by
  rw [θ_half, half_dbl, theta_delta, map_mul]

theorem riccati₂ :
    (2*D u₂ + u₂^2)*(algebraMap base L T)^2 = aeval (dbl j) Riccati.potential := by
  have h := ModularRiccati.riccati (θ := θ) (P := dbl P) (Q := dbl Q)
    (R := dbl R) (Δ := dbl Δ) θ_P₂ θ_Q₂ θ_R₂ θ_Δ₂ concrete.disc₂
    concrete.q₂0 concrete.r₂0 concrete.d₂0
  dsimp only at h
  have hj : (dbl Q)^3 / dbl Δ = dbl j := by rw [j, map_div₀, map_pow]
  rw [hj, θ_m] at h
  rw [map_T]
  exact h

theorem trans_u₂ : Transcendental base u₂ := by
  have hr := riccati₂
  rw [map_T] at hr
  apply Riccati.transcendental_log_derivative D_coord m_ne rfl hr
  rintro ⟨f, hf⟩
  change dbl M * ((dbl M)⁻¹ * half f) = 1 at hf
  rw [mul_inv_cancel_left₀ m_ne] at hf
  exact half_ne_one f hf

theorem trans_z : Transcendental base z := RiccatiScale.trans T_ne trans_u₂

theorem dT : D (algebraMap base L T) = 2*dbl j - 1728 := by
  rw [map_T, RiccatiScale.dT D_coord]

theorem map_a : algebraMap base L a = 2*dbl j - 1728 := by
  rw [a, map_sub, map_mul, map_ofNat, map_ofNat, map_J]

theorem map_c : algebraMap base L c = aeval (dbl j) Riccati.potential / 4 :=
  RiccatiScale.potential J

@[instance_reducible] def diffL : Differential L :=
  LaurentEuler.scaledDifferential H⁻¹ half.toLinearMap.toAddMonoidHom half.leibniz

attribute [local instance] diffL

theorem scaled (f : L) : f′ = H * half f := by
  change (H⁻¹)⁻¹ * half f = _
  rw [inv_inv]

theorem scaled_D (f : L) : f′ = algebraMap base L T * D f := by
  rw [scaled, H, div_eq_mul_inv, mul_assoc]
  rfl

theorem stable (t : base) : (algebraMap base L t)′ ∈ base := by
  rw [scaled_D]
  exact mul_mem T.property (Riccati.deriv_mem D_coord t.property)

def deltaBase : base →+ base where
  toFun t := ⟨_, stable t⟩
  map_zero' := by
    apply Subtype.ext
    change (algebraMap base L 0)′ = 0
    rw [map_zero, map_zero]
  map_add' r s := by
    apply Subtype.ext
    change (algebraMap base L (r+s))′ = (algebraMap base L r)′ + (algebraMap base L s)′
    rw [map_add, map_add]

@[instance_reducible] def diffK : Differential base := ⟨Derivation.mk' deltaBase.toIntLinearMap (by
  intro r s
  apply Subtype.ext
  change (algebraMap base L (r*s))′ =
    algebraMap base L r * (algebraMap base L s)′ + algebraMap base L s * (algebraMap base L r)′
  rw [map_mul, scaled, scaled, scaled, half.leibniz, smul_eq_mul, smul_eq_mul]
  ring)⟩

attribute [local instance] diffK

theorem diffKL : DifferentialAlgebra base L := ⟨fun _ => rfl⟩

attribute [local instance] diffKL

theorem delta_J : J′ = T := by
  apply (algebraMap base L).injective
  rw [← deriv_algebraMap, scaled_D, map_J, D_coord, mul_one]

theorem dz : z′ = algebraMap base L c + algebraMap base L a * z - z^2 := by
  rw [scaled_D, map_c, map_a]
  exact RiccatiScale.dz dT riccati₂

theorem db : ((dbl M)^4)′ = 8*z*(dbl M)^4 := by
  rw [scaled_D]
  exact RiccatiScale.db (D := D) _ m_ne

theorem dh : H′ = (algebraMap base L a - 2*z) * H := by
  rw [scaled_D, map_a]
  exact RiccatiScale.dh dT m_ne

theorem kernel (f : L) (hf : f′ = 0) : sign f = f := by
  rw [scaled] at hf
  exact sign_of_mul_half_eq_zero H_ne hf

#print axioms θ_P₂
#print axioms θ_Q₂
#print axioms θ_R₂
#print axioms θ_Δ₂
#print axioms riccati₂
#print axioms trans_u₂
#print axioms trans_z
#print axioms dT
#print axioms map_a
#print axioms map_c
#print axioms scaled
#print axioms scaled_D
#print axioms stable
#print axioms diffKL
#print axioms delta_J
#print axioms dz
#print axioms db
#print axioms dh
#print axioms kernel

end DyadicNine.DoubleParameter
end
