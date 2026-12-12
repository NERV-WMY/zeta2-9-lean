module

public import DyadicNine.ModularRiccati
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Change from d/dj to j(j-1728)d/dj in the polynomial connection.
-/

@[expose] public noncomputable section
namespace DyadicNine.RiccatiScale

open Polynomial
variable {K L : Type*} [Field K] [Field L] [CharZero L]
  {D : Derivation ℚ L L} {j T M u : L}

theorem trans [Algebra K L] {t : K} (ht : algebraMap K L t ≠ 0) (hu : Transcendental K u) :
    Transcendental K (algebraMap K L t * u / 2) := by
  intro h
  apply hu
  have hi : IsIntegral K (algebraMap K L (2/t) * (algebraMap K L t * u / 2)) :=
    isIntegral_algebraMap.mul h.isIntegral
  rw [map_div₀, map_ofNat, show (2 / algebraMap K L t) * (algebraMap K L t * u / 2) = u by
    field_simp] at hi
  exact hi.isAlgebraic

theorem dT (hd : D j = 1) : D (j*(j-1728)) = 2*j-1728 := by
  rw [D.leibniz, map_sub, hd, show D 1728 = 0 from D.map_natCast 1728, smul_eq_mul,
    smul_eq_mul]
  ring

theorem dz (hd : D T = 2*j-1728)
    (hr : (2*D u + u^2)*T^2 = aeval j Riccati.potential) :
    T * D (T*u/2) = aeval j Riccati.potential / 4 + (2*j-1728)*(T*u/2) - (T*u/2)^2 := by
  rw [D.leibniz_div_const _ _ (show D 2 = 0 from D.map_natCast 2), D.leibniz,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, hd]
  linear_combination hr/4

theorem db (T : L) (hm : M ≠ 0) :
    T * D (M^4) = 8 * (T * (D M/M)/2) * M^4 := by
  rw [D.leibniz_pow, smul_eq_mul, nsmul_eq_mul]
  norm_num
  field_simp
  ring

theorem dh (hd : D T = 2*j-1728) (hm : M ≠ 0) :
    T * D (T/M) = (2*j-1728 - 2*(T * (D M/M)/2)) * (T/M) := by
  rw [D.leibniz_div, hd, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  field_simp

theorem potential [CharZero K] [Algebra K L] (J : K) :
    algebraMap K L (aeval J Riccati.potential / 4) =
      aeval (algebraMap K L J) Riccati.potential / 4 := by
  rw [ModularRiccati.potential_eval, ModularRiccati.potential_eval]
  simp only [map_div₀, map_add, map_sub, map_pow, map_mul, map_neg, map_ofNat]

#print axioms trans
#print axioms dT
#print axioms dz
#print axioms db
#print axioms dh
#print axioms potential

end DyadicNine.RiccatiScale
end
