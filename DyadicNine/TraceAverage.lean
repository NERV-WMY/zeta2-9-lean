module

public import DyadicNine.DoubleParameter
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring

/-!
The Lambert coefficients at n and 2n agree. Sign averaging in the
square-root parameter recovers the doubled Fourier series.
-/

@[expose] public noncomputable section
namespace DyadicNine

open LevelTwo LaurentSign LaurentEuler Lambert

theorem Lambert.coeff_g_double (n : ℕ) : g.coeff (2*n) = g.coeff n := by
  have he : (2*n).divisors.filter Odd = n.divisors.filter Odd := by
    ext m
    rw [Finset.mem_filter, Finset.mem_filter, Nat.mem_divisors, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd,hn⟩,ho⟩
      exact ⟨⟨ho.coprime_two_right.dvd_of_dvd_mul_left hd, by omega⟩, ho⟩
    · rintro ⟨⟨hd,hn⟩,ho⟩
      exact ⟨⟨dvd_mul_of_dvd_right hd _, by omega⟩, ho⟩
  rw [coeff_g, coeff_g, ← Finset.sum_filter, ← Finset.sum_filter, he]

theorem Lambert.coeff_G_double (n : ℤ) : G.coeff (2*n) = G.coeff n := by
  rw [G]
  by_cases hn : n < 0
  · rw [PowerSeries.coeff_coe, PowerSeries.coeff_coe, ite_eq_left hn, ite_eq_left (by omega)]
  lift n to ℕ using by omega
  rw [show (2:ℤ)*n = ↑(2*n : ℕ) by simp, LaurentSeries.coeff_coe_powerSeries,
    LaurentSeries.coeff_coe_powerSeries, coeff_g_double]

theorem Lambert.avg_G : G + sign G = 2 * dbl G := by
  ext n
  rw [HahnSeries.coeff_add, coeff_sign, two_mul, HahnSeries.coeff_add, dbl]
  rcases Int.even_or_odd n with he|ho
  · rw [he.neg_one_zpow, one_mul]
    obtain ⟨m, hm⟩ := even_iff_two_dvd.mp he
    rw [hm, coeff_expand, coeff_G_double]
  · rw [ho.neg_one_zpow, neg_one_mul, add_neg_cancel, coeff_expand_of_not_dvd,
      add_zero]
    rintro ⟨k,hk⟩
    obtain ⟨m,hm⟩ := ho
    omega

theorem LevelTwo.avg_shift (c : ℚ) : shift c + sign (shift c) = 2 * dbl (shift c) := by
  rw [shift, map_add, map_add, AlgHom.commutes, AlgHom.commutes, mul_add, ← Lambert.avg_G]
  ring

#print axioms Lambert.coeff_g_double
#print axioms Lambert.coeff_G_double
#print axioms Lambert.avg_G
#print axioms LevelTwo.avg_shift

end DyadicNine
end
