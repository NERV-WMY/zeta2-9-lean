module

public import DyadicNine.TraceRoots
public import DyadicNine.TraceExpansion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
Coefficient precision after multiplying by one of the two scale factors.
The factor (1+64x)² has order zero on the single Fourier sheet.
-/

@[expose] public noncomputable section
namespace DyadicNine.DoubleParameter

open LevelTwo Ramanujan LaurentSign NewtonTrace Polynomial TraceExpansion
local notation "L" => LaurentSeries ℚ
set_option synthInstance.maxHeartbeats 175000
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

def frame (z : L) : L := (dbl j * (dbl j - 1728))^2 * (1+z)^2

theorem unit_plus {z : L} (hz : AtLeast 1 z) : ExactOrder 0 ((1+z)^2) := by
  have h : ExactOrder 0 (1:L) := exactOrder_iff.mpr ⟨one_ne_zero, HahnSeries.order_one⟩
  rw [← sub_neg_eq_add]
  exact (h.sub hz.neg (by decide)).pow 2

theorem ord_frame {z : L} (hz : AtLeast 1 z) : ExactOrder (-8) (frame z) := by
  have h := ord_T
  rw [map_T] at h
  exact (h.pow 2).mul (unit_plus hz)

theorem ord_frame₁ : ExactOrder (-8) (frame inv₁) := by
  apply ord_frame
  rw [inv₁_val]
  exact ((exactOrder_nat (n := 16) (by decide)).mul ord_x).lower

theorem ord_frame₀ : ExactOrder (-8) (frame scaledX) := by
  apply ord_frame
  exact ((exactOrder_nat (n := 256) (by decide)).mul ord_x₀).lower.mono (by decide)

theorem ord_denom : ExactOrder 0 ((1+64*x)^2) :=
  unit_plus ((exactOrder_nat (n := 64) (by decide)).mul ord_x).lower

theorem frame₀ : frame scaledX * (dbl B)^4 = b₄ * (1+64*dbl x)^2 := by
  have hh := congrArg dbl (first_scale x_ne)
  simp only [map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, Z_x] at hh
  unfold frame scaledX b₄
  rw [hh, ← DZ_x, map_mul, mul_pow]
  ring

theorem frame₁ : frame inv₁ * B^4 = b₄ * (1+64*x)^2 := plus_scale

theorem scaled_error {a b m r f g : L} {n : ℤ}
    (ha : ExactOrder (-8) a) (hr : ExactOrder 0 r)
    (he : a * b = m * r) (hf : AtLeast n (b*f-r*g)) :
    AtLeast (n-8) (m*f-a*g) := by
  have h := ha.lower.mul hf
  rw [mul_sub, ← mul_assoc, he, show m*r*f-a*(r*g) = r*(m*f-a*g) by ring] at h
  exact (h.remove_left hr).mono (by omega)

variable {c' : ℚ} {b : ℕ → ℚ}

theorem single_approx (h : Expansion c' b) (N : ℕ) :
    AtLeast ((N:ℤ)-7) (b₄ * shift c' - frame inv₁ * aeval x (cut b N)) :=
  (scaled_error (n := (N:ℤ)+1) ord_frame₁ ord_denom frame₁ (h N)).mono (by omega)

theorem double_approx (h : Expansion c' b) (N : ℕ) :
    AtLeast (2*(N:ℤ)-6)
      (b₄ * dbl (shift c') - frame scaledX * aeval (dbl x) (cut b N)) := by
  have hh := (h N).doubled
  have he := ord_denom.doubled
  rw [map_pow, map_add, map_one, map_mul, map_ofNat] at he
  rw [map_sub, map_mul, map_pow, map_mul, map_pow, map_add, map_one, map_mul,
    map_ofNat, ← aeval_algHom_apply] at hh
  exact (scaled_error (n := 2*((N:ℤ)+1)) ord_frame₀ he frame₀ hh).mono (by omega)

#print axioms unit_plus
#print axioms ord_frame
#print axioms ord_frame₁
#print axioms ord_frame₀
#print axioms ord_denom
#print axioms frame₀
#print axioms frame₁
#print axioms scaled_error
#print axioms single_approx
#print axioms double_approx

end DyadicNine.DoubleParameter
end
