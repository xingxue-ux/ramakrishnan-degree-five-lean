import RamakrishnanDegreeFive.SmallSupport

open RamakrishnanDegreeFive
open scoped BigOperators

namespace RamakrishnanDegreeFive

lemma factorization_two_mul_three (a b : ℕ) (p : Nat.Primes) :
    (2 ^ a * 3 ^ b : ℕ).factorization p.val =
      (if p.val = 2 then a else 0) + (if p.val = 3 then b else 0) := by
  rw [Nat.factorization_mul (by positivity) (by positivity)]
  rw [Nat.Prime.factorization_pow (by norm_num : Nat.Prime 2),
      Nat.Prime.factorization_pow (by norm_num : Nat.Prime 3)]
  simp [Finsupp.single_apply, eq_comm]

lemma vp_p2_of_repr {q : ℚ} {a b c d : ℕ}
    (hnum : q.num.natAbs = 2 ^ a * 3 ^ b) (hden : q.den = 2 ^ c * 3 ^ d) :
    vp p2 q = (a : ℤ) - (c : ℤ) := by
  rw [vp_eq_factorization, hnum, hden]
  have h1 : (2 ^ a * 3 ^ b : ℕ).factorization p2.val = a := by
    rw [factorization_two_mul_three]
    norm_num [p2]
  have h2 : (2 ^ c * 3 ^ d : ℕ).factorization p2.val = c := by
    rw [factorization_two_mul_three]
    norm_num [p2]
  rw [h1, h2]

lemma vp_p3_of_repr {q : ℚ} {a b c d : ℕ}
    (hnum : q.num.natAbs = 2 ^ a * 3 ^ b) (hden : q.den = 2 ^ c * 3 ^ d) :
    vp p3 q = (b : ℤ) - (d : ℤ) := by
  rw [vp_eq_factorization, hnum, hden]
  have h1 : (2 ^ a * 3 ^ b : ℕ).factorization p3.val = b := by
    rw [factorization_two_mul_three]
    norm_num [p3]
  have h2 : (2 ^ c * 3 ^ d : ℕ).factorization p3.val = d := by
    rw [factorization_two_mul_three]
    norm_num [p3]
  rw [h1, h2]
end RamakrishnanDegreeFive
