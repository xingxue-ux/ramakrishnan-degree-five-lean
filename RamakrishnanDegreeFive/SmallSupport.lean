import RamakrishnanDegreeFive.Core
import RamakrishnanDegreeFive.BasicTheorems

open RamakrishnanDegreeFive
open scoped BigOperators

namespace RamakrishnanDegreeFive

def p2 : Nat.Primes := ⟨2, by norm_num⟩
def p3 : Nat.Primes := ⟨3, by norm_num⟩

lemma eq_p2_of_dvd_two_pow (p : Nat.Primes) (n : ℕ) (h : p.val ∣ 2 ^ n) : p = p2 := by
  have h2 : p.val ∣ 2 := p.property.dvd_of_dvd_pow h
  have heq : p.val = 2 := (Nat.prime_dvd_prime_iff_eq p.property (by norm_num : Nat.Prime 2)).mp h2
  exact Subtype.ext heq

lemma eq_p3_of_dvd_three_pow (p : Nat.Primes) (n : ℕ) (h : p.val ∣ 3 ^ n) : p = p3 := by
  have h3 : p.val ∣ 3 := p.property.dvd_of_dvd_pow h
  have heq : p.val = 3 := (Nat.prime_dvd_prime_iff_eq p.property (by norm_num : Nat.Prime 3)).mp h3
  exact Subtype.ext heq

lemma vp_eq_zero_of_repr {q : ℚ} {p : Nat.Primes} {a b : ℕ}
    (hnum : q.num.natAbs = 2 ^ a * 3 ^ b) (hden : q.den = 2 ^ c * 3 ^ d)
    (hp2 : p ≠ p2) (hp3 : p ≠ p3) : vp p q = 0 := by
  rw [vp_eq_factorization, hnum, hden]
  have hnd : ¬ p.val ∣ 2 ^ a * 3 ^ b := by
    intro hd
    rcases p.property.dvd_mul.mp hd with h2 | h3
    · exact hp2 (eq_p2_of_dvd_two_pow p a h2)
    · exact hp3 (eq_p3_of_dvd_three_pow p b h3)
  have hnd' : ¬ p.val ∣ 2 ^ c * 3 ^ d := by
    intro hd
    rcases p.property.dvd_mul.mp hd with h2 | h3
    · exact hp2 (eq_p2_of_dvd_two_pow p c h2)
    · exact hp3 (eq_p3_of_dvd_three_pow p d h3)
  have h1 : (2 ^ a * 3 ^ b).factorization p.val = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hnd
  have h2 : (2 ^ c * 3 ^ d).factorization p.val = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hnd'
  rw [h1, h2]
  simp

/-- `q` and `1 - q` have only the primes 2 and 3 in numerator and denominator. -/
def Small (q : ℚ) : Prop :=
  ∀ p : Nat.Primes, p ≠ p2 → p ≠ p3 → vp p q = 0 ∧ vp p (1 - q) = 0

lemma small_of_repr {q : ℚ} {a b c d a' b' c' d' : ℕ}
    (hnum : q.num.natAbs = 2 ^ a * 3 ^ b) (hden : q.den = 2 ^ c * 3 ^ d)
    (hnum1 : (1 - q).num.natAbs = 2 ^ a' * 3 ^ b') (hden1 : (1 - q).den = 2 ^ c' * 3 ^ d') :
    Small q := by
  intro p hp2 hp3
  exact ⟨vp_eq_zero_of_repr hnum hden hp2 hp3, vp_eq_zero_of_repr hnum1 hden1 hp2 hp3⟩

example : Small (1/3 : ℚ) := by
  apply small_of_repr (a := 0) (b := 0) (c := 0) (d := 1) (a' := 1) (b' := 0) (c' := 0) (d' := 1)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

example : Small (1/9 : ℚ) := by
  apply small_of_repr (a := 0) (b := 0) (c := 0) (d := 2) (a' := 3) (b' := 0) (c' := 0) (d' := 2)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

end RamakrishnanDegreeFive
