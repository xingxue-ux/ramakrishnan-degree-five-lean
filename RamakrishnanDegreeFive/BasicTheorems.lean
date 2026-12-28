import RamakrishnanDegreeFive.Core

/-!
# Basic unconditional theorems on the trilogarithm tensor

This file proves general identities for `T = T_3` on rational arguments.
-/

open RamakrishnanDegreeFive
open scoped BigOperators

namespace RamakrishnanDegreeFive

lemma vp_one_sub_inv (p : Nat.Primes) {q : ℚ} (h0 : q ≠ 0) (h1 : q ≠ 1) :
    vp p (1 - q⁻¹) = vp p (1 - q) - vp p q := by
  have hneg : (1 - q⁻¹ : ℚ) = (-(1 - q)) * q⁻¹ := by
    field_simp
    ring
  rw [hneg, vp_mul p (by simp [sub_eq_zero, h1]) (inv_ne_zero h0), vp_neg, vp_inv]
  ring

/-- Antisymmetry type identity used in the inversion formula. -/
lemma commCoeff_inv (p r : Nat.Primes) {q : ℚ} (h0 : q ≠ 0) (h1 : q ≠ 1) :
    commCoeff p r q⁻¹ = -commCoeff p r q := by
  unfold commCoeff
  simp only [vp_one_sub_inv p h0 h1, vp_one_sub_inv r h0 h1, vp_inv]
  ring

/-- Inversion symmetry of the trilogarithm tensor: `T_3(1/q) = T_3(q)`. -/
theorem T_inv {q : ℚ} (h0 : q ≠ 0) (h1 : q ≠ 1) : T q⁻¹ = T q := by
  classical
  ext x
  obtain ⟨p, r, k⟩ := x
  simp only [T_apply]
  rw [commCoeff_inv p r h0 h1, vp_inv]
  push_cast
  ring

end RamakrishnanDegreeFive
