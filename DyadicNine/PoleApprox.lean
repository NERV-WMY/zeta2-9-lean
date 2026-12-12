module

public import DyadicNine.PoleRank
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The shift by p times a natural number may be chosen over any field of
characteristic zero. Its logarithmic derivative gives a coprime fraction.
-/

@[expose] public noncomputable section
open Polynomial

namespace DyadicNine.Pole

variable {K : Type*} [Field K] {B T h E : K[X]} {p c : K}

/-- Perturbing the polynomial by p times an integer. -/
def shift (B : K[X]) (p : K) (N : ℕ) : K[X] := B + C (p * N)

/-- The denominator has simple roots away from all roots of T. -/
def Good (T h : K[X]) : Prop := h ≠ 0 ∧ IsCoprime (T * h.derivative) h

/-- A shift avoiding the finitely many zero values on the roots of R. -/
theorem avoid [CharZero K] (B : K[X]) {R : K[X]} (hR : R ≠ 0) (hp : p ≠ 0) :
    ∃ N : ℕ, IsCoprime R (shift B p N) := by
  let L := AlgebraicClosure K
  let f : ℕ → L := fun N => algebraMap K L (p * N)
  have hf : Function.Injective f := by
    intro m n he
    exact Nat.cast_injective (R := K) (mul_left_cancel₀ hp ((algebraMap K L).injective he))
  have hfin := (R.rootSet_finite L).image (fun x : L => -aeval x B)
  obtain ⟨_, ⟨N, rfl⟩, hN⟩ := (Set.infinite_range_of_injective hf).exists_notMem_finite hfin
  refine ⟨N, (isCoprime_iff_aeval_ne_zero_of_isAlgClosed K L _ _).mpr ?_⟩
  intro x
  by_cases hx : aeval x R = 0
  · right
    intro hz
    rw [shift, map_add, aeval_C] at hz
    exact hN ⟨x, (mem_rootSet_of_ne hR).mpr hx, (eq_neg_of_add_eq_zero_right hz).symm⟩
  · exact Or.inl hx

/-- Preserve degree and leading coefficient. A nonzero scalar B needs no shift. -/
theorem good_shift [CharZero K] (hB : B ≠ 0) (hT : T ≠ 0) (hp : p ≠ 0) :
    ∃ N : ℕ, Good T (shift B p N) ∧ (shift B p N).natDegree = B.natDegree ∧
      (shift B p N).leadingCoeff = B.leadingCoeff := by
  by_cases hb : B.natDegree = 0
  · have hu : IsUnit B := isUnit_iff_degree_eq_zero.mpr (by
      rw [degree_eq_natDegree hB, hb, Nat.cast_zero])
    have hc : IsCoprime (T * B.derivative) B :=
      (isCoprime_zero_left.mpr hu).of_isCoprime_of_dvd_left (dvd_zero _)
    refine ⟨0, ?_⟩
    simpa [shift] using (show Good T B from ⟨hB, hc⟩)
  have hd : B.derivative ≠ 0 := derivative_eq_zero.not.mpr hb
  obtain ⟨N, hN⟩ := avoid B (mul_ne_zero hT hd) hp
  have hdeg : (shift B p N).natDegree = B.natDegree := natDegree_add_C
  have hne : shift B p N ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hdeg
    exact hb hdeg.symm
  have hl : (C (p * N)).degree < B.degree := degree_lt_degree (by rw [natDegree_C]; omega)
  refine ⟨N, ⟨hne, ?_⟩, hdeg, leadingCoeff_add_of_degree_lt' hl⟩
  simpa only [shift, derivative_add, derivative_C, add_zero] using hN

/-- For T=j(j-e), E=α(j-e)+βj and c=1/(2m), this is the numerator of T rₚ/2. -/
def logNum (T E h : K[X]) (c : K) : K[X] :=
  C c * (E * h - T * h.derivative)

theorem logNum_coprime (hh : Good T h) (hc : c ≠ 0) (E : K[X]) :
    IsCoprime (logNum T E h c) h := by
  rw [logNum, isCoprime_mul_unit_left_left ((isUnit_iff_ne_zero.mpr hc).map C),
    IsCoprime.mul_sub_right_left_iff]
  exact hh.2

theorem logNum_degree (hT : T.natDegree ≤ 2) (hE : E.natDegree ≤ 1) (h : K[X]) (c : K) :
    (logNum T E h c).natDegree ≤ h.natDegree + 1 := by
  have hd : (T * h.derivative).natDegree ≤ h.natDegree + 1 := by
    by_cases hz : h.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hz]
      simp
    have hm := natDegree_mul_le_of_le hT (natDegree_derivative_le h)
    omega
  have hb := natDegree_mul_le_of_le hE (le_refl h.natDegree)
  exact (natDegree_C_mul_le _ _).trans
    ((natDegree_sub_le _ _).trans (max_le (by omega) hd))

def elliptic (e : K) : K[X] := X * (X - C e)
def linearPart (e α β : K) : K[X] := C α * (X - C e) + C β * X

theorem elliptic_ne (e : K) : elliptic e ≠ 0 :=
  mul_ne_zero X_ne_zero (monic_X_sub_C e).ne_zero

theorem elliptic_degree (e : K) : (elliptic e).natDegree ≤ 2 := by
  rw [elliptic, natDegree_mul X_ne_zero (monic_X_sub_C e).ne_zero, natDegree_sub_C, natDegree_X]

theorem linearPart_degree (e α β : K) : (linearPart e α β).natDegree ≤ 1 := by
  apply (natDegree_add_le _ _).trans
  exact max_le ((natDegree_C_mul_le _ _).trans (by rw [natDegree_sub_C, natDegree_X]))
    ((natDegree_C_mul_le _ _).trans natDegree_X.le)

variable (F : Type*) [Field F] [Algebra K[X] F] [IsFractionRing K[X] F]

/-- Equality with the expanded logarithmic derivative at the rational point. -/
theorem logNum_value (hh : h ≠ 0) (e α β c : K) :
    let φ := algebraMap K[X] F
    φ (logNum (elliptic e) (linearPart e α β) h c) / φ h =
      φ (elliptic e) * (-φ (C c) *
        (φ h.derivative / φ h - φ (C α) / φ X - φ (C β) / φ (X - C e))) := by
  dsimp only
  have hx := map_den_ne F (X_ne_zero (R := K))
  have he := map_den_ne F (monic_X_sub_C e).ne_zero
  have hb := map_den_ne F hh
  rw [logNum, linearPart, elliptic, map_mul, map_sub, map_mul, map_mul, map_add,
    map_mul, map_mul, map_mul]
  field_simp
  ring

#print axioms avoid
#print axioms good_shift
#print axioms logNum_coprime
#print axioms logNum_degree
#print axioms elliptic_ne
#print axioms elliptic_degree
#print axioms linearPart_degree
#print axioms logNum_value

end DyadicNine.Pole
end
