import RamakrishnanDegreeFive.Classes

/-!
# Signed odd-prime families: linear independence of trilogarithm tensors

This file proves unconditionally that for any finite set of odd primes and any
choice of signs `ε_p ∈ {±1}`, the trilogarithm tensors `T_3(ε_p p)` are
linearly independent over `ℚ`.  Via the (conditional) tensor-rank theorem this
gives the paper's signed-prime algebraic-independence statement.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false

open RamakrishnanDegreeFive
open scoped BigOperators

namespace RamakrishnanDegreeFive

lemma vp_nat (p : Nat.Primes) (n : ℕ) : vp p (n : ℚ) = (padicValNat p.val n : ℤ) := by
  simp [vp, padicValRat.of_nat]

lemma odd_prime_sub_one_dvd (p : Nat.Primes) (hp : p ≠ p2) : 2 ∣ p.val - 1 := by
  have h2 : p.val ≠ 2 := fun h => hp (Subtype.ext h)
  obtain ⟨k, hk⟩ := p.property.odd_of_ne_two h2
  exact ⟨k, by omega⟩

lemma odd_prime_add_one_dvd (p : Nat.Primes) (hp : p ≠ p2) : 2 ∣ p.val + 1 := by
  have h2 : p.val ≠ 2 := fun h => hp (Subtype.ext h)
  obtain ⟨k, hk⟩ := p.property.odd_of_ne_two h2
  exact ⟨k + 1, by omega⟩

lemma vp_sub_one_ne_zero (p : Nat.Primes) (hp : p ≠ p2) :
    vp p2 ((p.val - 1 : ℕ) : ℚ) ≠ 0 := by
  rw [vp_nat]
  haveI : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  have hpos : 1 ≤ padicValNat 2 (p.val - 1) :=
    one_le_padicValNat_of_dvd (p := 2) (Nat.sub_ne_zero_of_lt p.property.one_lt)
      (odd_prime_sub_one_dvd p hp)
  have hne : padicValNat 2 (p.val - 1) ≠ 0 := by omega
  exact_mod_cast hne

lemma vp_add_one_ne_zero (p : Nat.Primes) (hp : p ≠ p2) :
    vp p2 ((p.val + 1 : ℕ) : ℚ) ≠ 0 := by
  rw [vp_nat]
  haveI : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
  have hpos : 1 ≤ padicValNat 2 (p.val + 1) :=
    one_le_padicValNat_of_dvd (p := 2) (Nat.succ_ne_zero p.val)
      (odd_prime_add_one_dvd p hp)
  have hne : padicValNat 2 (p.val + 1) ≠ 0 := by omega
  exact_mod_cast hne

/-- The test coordinate `(p, 2, p)` detects the `p`-th signed prime tensor. -/
lemma T_signed_prime_coord_self (p : Nat.Primes) (hp : p ≠ p2) {ε : ℚ}
    (hε : ε = 1 ∨ ε = -1) :
    T (ε * (p.val : ℚ)) (p, p2, p) ≠ 0 := by
  have hval : vp p (ε * (p.val : ℚ)) = 1 := by
    rcases hε with rfl | rfl
    · simp [vp_prime]
    · simp [vp_neg, vp_prime]
  have hp2q : vp p2 (ε * (p.val : ℚ)) = 0 := by
    rcases hε with rfl | rfl
    · have hne : p2 ≠ p := fun h => hp h.symm
      simp [vp_prime, hne]
    · have hne : p2 ≠ p := fun h => hp h.symm
      simp [vp_neg, vp_prime, hne]
  have hcomp : vp p2 (1 - ε * (p.val : ℚ)) ≠ 0 := by
    rcases hε with rfl | rfl
    · have he : (1 - (1 * (p.val : ℚ)) : ℚ) = -(((p.val - 1 : ℕ) : ℚ)) := by
        rw [one_mul, Nat.cast_sub p.property.one_lt.le, Nat.cast_one]
        ring
      rw [he, vp_neg]
      exact vp_sub_one_ne_zero p hp
    · have he : (1 - (-1 * (p.val : ℚ)) : ℚ) = (((p.val + 1 : ℕ) : ℚ)) := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [he]
      exact vp_add_one_ne_zero p hp
  have hcc : commCoeff p p2 (ε * (p.val : ℚ)) ≠ 0 := by
    unfold commCoeff
    rw [hval, hp2q]
    simpa using hcomp
  rw [T_apply]
  exact mul_ne_zero (by exact_mod_cast hcc) (by rw [hval]; norm_num)

/-- For a different odd prime, the test coordinate `(p, 2, p)` is zero. -/
lemma T_signed_prime_coord_other (p r : Nat.Primes) (hp : p ≠ p2) (hpr : p ≠ r)
    {δ : ℚ} (hδ : δ = 1 ∨ δ = -1) :
    T (δ * (r.val : ℚ)) (p, p2, p) = 0 := by
  have hzero : vp p (δ * (r.val : ℚ)) = 0 := by
    rcases hδ with rfl | rfl
    · have hne : p ≠ r := hpr
      have hpr' : p.val ≠ r.val := fun h => hpr (Subtype.ext h)
      simp [vp_prime, hpr]
    · have hpr' : p.val ≠ r.val := fun h => hpr (Subtype.ext h)
      simp [vp_neg, vp_prime, hpr]
  simp [T_apply, hzero]


/-- **Signed odd-prime family.** For any finite set `S` of odd primes and any
choice of signs `ε_p ∈ {±1}`, the trilogarithm tensors `T(ε_p p)` are linearly
independent over `ℚ`. -/
theorem signed_odd_primes_linearIndependent (S : Finset Nat.Primes) (hS : ∀ p ∈ S, p ≠ p2)
    (ε : Nat.Primes → ℚ) (hε : ∀ p, ε p = 1 ∨ ε p = -1) :
    LinearIndependent ℚ (fun p : {p : Nat.Primes // p ∈ S} =>
      T (ε p.val * (p.val.val : ℚ))) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg p0 hp0
  let coord : Nat.Primes × Nat.Primes × Nat.Primes := (p0.val, p2, p0.val)
  have heval := congrArg (fun x : (Nat.Primes × Nat.Primes × Nat.Primes) →₀ ℚ => x coord) hg
  have hsum : ∑ i ∈ s, g i * T (ε i.val * (i.val.val : ℚ)) coord = 0 := by
    simpa [Finset.sum_apply, Finsupp.smul_apply, coord] using heval
  rw [Finset.sum_eq_single p0] at hsum
  · have hself := T_signed_prime_coord_self p0.val (hS p0.val p0.property) (hε p0.val)
    change g p0 * T (ε p0.val * (p0.val.val : ℚ)) coord = 0 at hsum
    exact (mul_eq_zero.mp hsum).resolve_right hself
  · intro i _hi hne
    have hne_val : p0.val ≠ i.val := fun h => hne (Subtype.ext h.symm)
    have hother := T_signed_prime_coord_other p0.val i.val (hS p0.val p0.property) hne_val (hε i.val)
    change g i * T (ε i.val * (i.val.val : ℚ)) coord = 0
    rw [show coord = (p0.val, p2, p0.val) from rfl, hother, mul_zero]
  · intro hmem
    exact absurd hp0 hmem

end RamakrishnanDegreeFive
