module

public import DyadicNine.BinaryTrace
public import DyadicNine.JetTail
public import DyadicNine.OddDet
public import DyadicNine.Branch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
A threshold form of the two-adic valuation, for rational inputs.
Zeros are accepted at every threshold. The two-root trace polynomials
supply the support and the gain needed by the tail induction.
-/

@[expose] public noncomputable section
namespace DyadicNine.TraceTail

open BinaryTrace
abbrev V2 := OddDet.AtLeast 2

def valuation (x : ℚ) : Option ℤ := if x = 0 then none else some (padicValRat 2 x)

def Fades (b : ℕ → ℚ) : Prop :=
  ∀ t : ℤ, ∃ N : ℕ, ∀ k, N ≤ k → V2 t (b k)

def mass (b : ℕ → ℚ) (j : ℕ) := b j / 16^j

def link (b : ℕ → ℚ) (n j : ℕ) : ℚ :=
  mass b j * ((Q j).coeff n : ℚ) * 256^n / 2

def Equation (b : ℕ → ℚ) : Prop :=
  ∀ n, b n = ∑ j ∈ Finset.range (2*n+1), link b n j

theorem valuation_iff (x : ℚ) (t : ℤ) : JetTail.AtLeast (valuation x) t ↔ V2 t x := by
  constructor
  · intro h hx
    exact h _ (ite_eq_right hx)
  · intro h w hw
    by_cases hx : x = 0
    · rw [valuation, ite_eq_left hx] at hw
      contradiction
    rw [valuation, ite_eq_right hx] at hw
    exact (Option.some.inj hw) ▸ h hx

theorem fades_iff (b : ℕ → ℚ) :
    Fades b ↔ JetTail.TendsToZero (fun k => valuation (b k)) := by
  unfold Fades JetTail.TendsToZero
  simp only [valuation_iff]

theorem v16 : padicValRat 2 16 = 4 := by
  rw [show (16:ℚ) = ((2:ℕ):ℚ)^4 by norm_num, padicValRat.pow, padicValRat.self (by decide)]
  norm_num

theorem v256 : padicValRat 2 256 = 8 := by
  rw [show (256:ℚ) = ((2:ℕ):ℚ)^8 by norm_num, padicValRat.pow, padicValRat.self (by decide)]
  norm_num

theorem vtwo : padicValRat 2 2 = 1 := by
  simpa using padicValRat.self (show 1 < 2 by decide)

variable {b : ℕ → ℚ} {n j : ℕ}

theorem mass_order (hj : b j ≠ 0) :
    padicValRat 2 (mass b j) = padicValRat 2 (b j) - 4*j := by
  rw [mass, padicValRat.div hj (pow_ne_zero _ (by norm_num)), padicValRat.pow, v16, mul_comm]

theorem link_end (b : ℕ → ℚ) (n : ℕ) : link b n (2*n) = b (2*n) := by
  rw [link, mass, diagonal, pow_mul, show (16:ℚ)^2 = 256 by norm_num]
  norm_num
  field_simp

theorem link_valuation (h : link b n j ≠ 0) :
    n ≤ 2*j+2 ∧ b j ≠ 0 ∧
      padicValRat 2 (b j) + JetTail.gain n j ≤ padicValRat 2 (link b n j) := by
  have hj : b j ≠ 0 := by
    intro hz
    exact h (by simp [link, mass, hz])
  have hq : (Q j).coeff n ≠ 0 := by
    intro hz
    exact h (by simp [link, hz])
  refine ⟨(support j n hq).2, hj, ?_⟩
  by_cases he : j = 2*n
  · subst j
    rw [link_end, JetTail.gain, ite_eq_left rfl, add_zero]
  have hm : mass b j ≠ 0 := div_ne_zero hj (pow_ne_zero _ (by norm_num))
  have hc : ((Q j).coeff n : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  have hp : (256:ℚ)^n ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [link, padicValRat.div (mul_ne_zero (mul_ne_zero hm hc) hp) (by norm_num),
    padicValRat.mul (mul_ne_zero hm hc) hp, padicValRat.mul hm hc, mass_order hj,
    padicValRat.pow, v256, vtwo, padicValRat.of_int, JetTail.gain, ite_eq_right he]
  omega

theorem recurrence (hb : Equation b) :
    JetTail.Recurrence (fun j => valuation (b j)) := by
  intro n t h
  apply (valuation_iff _ _).mpr
  rw [hb n]
  apply OddDet.AtLeast.sum Nat.prime_two
  intro j hj hn
  obtain ⟨hs, hj', hgain⟩ := link_valuation hn
  exact (h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) hs _
    (show valuation (b j) = some _ from ite_eq_right hj')).trans hgain

theorem initial (hb : (b 0 : ℚ_[2]) = zetaTwoNine / 2) : V2 (-5) (b 0) := by
  intro _
  rw [← Padic.valuation_ratCast, hb, valuation_zetaTwoNine_div_two]

theorem coeff_bound (hf : Fades b) (he : Equation b) (h₀ : V2 (-5) (b 0)) (j : ℕ) :
    V2 (12*(j:ℤ)+4-JetTail.loss j) (b j) := by
  have h := JetTail.dyadic_bound ((fades_iff b).mp hf) (recurrence he)
    ((valuation_iff _ _).mpr h₀) j
  apply (valuation_iff _ _).mp
  convert h using 1
  ring

theorem mass_bound (hf : Fades b) (he : Equation b) (h₀ : V2 (-5) (b 0)) (j : ℕ) :
    V2 (8*(j:ℤ)+4-JetTail.loss j) (mass b j) := by
  intro hn
  have hj : b j ≠ 0 := fun hz => hn (by simp [mass, hz])
  rw [mass_order hj]
  have h := coeff_bound hf he h₀ j hj
  omega

#print axioms valuation_iff
#print axioms fades_iff
#print axioms v16
#print axioms v256
#print axioms vtwo
#print axioms mass_order
#print axioms link_end
#print axioms link_valuation
#print axioms recurrence
#print axioms initial
#print axioms coeff_bound
#print axioms mass_bound

end DyadicNine.TraceTail
end
