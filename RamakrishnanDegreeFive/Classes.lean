import RamakrishnanDegreeFive.GeneratedEval

/-!
# Exceptional rank-one classes for the trilogarithm tensor

Concrete proportionality identities for the two six-element classes
`C_3 = {1/3,-1/3,1/9,3,-3,9}` and `C_2 = {4,1/4,-2,-1/2,-8,-1/8}`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open RamakrishnanDegreeFive
open scoped BigOperators

namespace RamakrishnanDegreeFive

lemma commCoeff_eq_zero_of_vp_left {q : ℚ} {p r : Nat.Primes}
    (h1 : vp p q = 0) (h2 : vp p (1 - q) = 0) : commCoeff p r q = 0 := by
  simp [commCoeff, h1, h2]

lemma commCoeff_eq_zero_of_vp_right {q : ℚ} {p r : Nat.Primes}
    (h1 : vp r q = 0) (h2 : vp r (1 - q) = 0) : commCoeff p r q = 0 := by
  simp [commCoeff, h1, h2]

/-- If two rational arguments have only the primes 2 and 3 in the numerators and
denominators of `q` and `1 - q`, then equality of the trilogarithm tensors can be
checked at the eight coordinates with primes in `{2, 3}`. -/
lemma T_eq_of_small {a b c : ℚ} (ha : Small a) (hb : Small b)
    (h : ∀ p ∈ ({p2, p3} : Finset Nat.Primes), ∀ r ∈ ({p2, p3} : Finset Nat.Primes),
      ∀ k ∈ ({p2, p3} : Finset Nat.Primes), T a (p, r, k) = c * T b (p, r, k)) :
    T a = c • T b := by
  classical
  ext x
  obtain ⟨p, r, k⟩ := x
  by_cases hp : p ∈ ({p2, p3} : Finset Nat.Primes)
  · by_cases hr : r ∈ ({p2, p3} : Finset Nat.Primes)
    · by_cases hk : k ∈ ({p2, p3} : Finset Nat.Primes)
      · simpa using h p hp r hr k hk
      · have hk' : k ≠ p2 ∧ k ≠ p3 := by
          simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hk
        have hka := (ha k hk'.1 hk'.2).1
        have hkb := (hb k hk'.1 hk'.2).1
        simp [Finsupp.smul_apply, hka, hkb]
    · have hr' : r ≠ p2 ∧ r ≠ p3 := by
        simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hr
      have hra := ha r hr'.1 hr'.2
      have hrb := hb r hr'.1 hr'.2
      simp [Finsupp.smul_apply, commCoeff, hra.1, hra.2, hrb.1, hrb.2]
  · have hp' : p ≠ p2 ∧ p ≠ p3 := by
      simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hp
    have hpa := ha p hp'.1 hp'.2
    have hpb := hb p hp'.1 hp'.2
    simp [Finsupp.smul_apply, commCoeff, hpa.1, hpa.2, hpb.1, hpb.2]

lemma T_class_0 : T (-1 / 3 : ℚ) = (2 : ℚ) • T (1 / 3 : ℚ) := by
  have ha : Small (-1 / 3 : ℚ) := small_q2
  have hb : Small (1 / 3 : ℚ) := small_q0
  apply T_eq_of_small ha hb
  intro p hp r hr k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hr hk
  rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp only [T_apply, commCoeff]
  all_goals norm_num
  all_goals simp [vp2_q0, vp2_q1, vp2_q2, vp2_q3, vp2_q4, vp2_q5, vp2_q6, vp2_q7, vp2_q8, vp2_q9, vp2_q10, vp2_q11, vp2_q12, vp2_q13, vp2_q14, vp2_q15, vp2_q16, vp2_q17, vp2_q18, vp2_q19, vp3_q0, vp3_q1, vp3_q2, vp3_q3, vp3_q4, vp3_q5, vp3_q6, vp3_q7, vp3_q8, vp3_q9, vp3_q10, vp3_q11, vp3_q12, vp3_q13, vp3_q14, vp3_q15, vp3_q16, vp3_q17, vp3_q18, vp3_q19]
  all_goals norm_num

lemma T_class_1 : T (1 / 9 : ℚ) = (12 : ℚ) • T (1 / 3 : ℚ) := by
  have ha : Small (1 / 9 : ℚ) := small_q4
  have hb : Small (1 / 3 : ℚ) := small_q0
  apply T_eq_of_small ha hb
  intro p hp r hr k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hr hk
  rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp only [T_apply, commCoeff]
  all_goals norm_num
  all_goals simp [vp2_q0, vp2_q1, vp2_q2, vp2_q3, vp2_q4, vp2_q5, vp2_q6, vp2_q7, vp2_q8, vp2_q9, vp2_q10, vp2_q11, vp2_q12, vp2_q13, vp2_q14, vp2_q15, vp2_q16, vp2_q17, vp2_q18, vp2_q19, vp3_q0, vp3_q1, vp3_q2, vp3_q3, vp3_q4, vp3_q5, vp3_q6, vp3_q7, vp3_q8, vp3_q9, vp3_q10, vp3_q11, vp3_q12, vp3_q13, vp3_q14, vp3_q15, vp3_q16, vp3_q17, vp3_q18, vp3_q19]
  all_goals norm_num

lemma T_class_2 : T (3 : ℚ) = (1 : ℚ) • T (1 / 3 : ℚ) := by
  have ha : Small (3 : ℚ) := small_q6
  have hb : Small (1 / 3 : ℚ) := small_q0
  apply T_eq_of_small ha hb
  intro p hp r hr k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hr hk
  rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp only [T_apply, commCoeff]
  all_goals norm_num
  all_goals simp [vp2_q0, vp2_q1, vp2_q2, vp2_q3, vp2_q4, vp2_q5, vp2_q6, vp2_q7, vp2_q8, vp2_q9, vp2_q10, vp2_q11, vp2_q12, vp2_q13, vp2_q14, vp2_q15, vp2_q16, vp2_q17, vp2_q18, vp2_q19, vp3_q0, vp3_q1, vp3_q2, vp3_q3, vp3_q4, vp3_q5, vp3_q6, vp3_q7, vp3_q8, vp3_q9, vp3_q10, vp3_q11, vp3_q12, vp3_q13, vp3_q14, vp3_q15, vp3_q16, vp3_q17, vp3_q18, vp3_q19]
  all_goals norm_num

lemma T_class_3 : T (9 : ℚ) = (12 : ℚ) • T (1 / 3 : ℚ) := by
  have ha : Small (9 : ℚ) := small_q10
  have hb : Small (1 / 3 : ℚ) := small_q0
  apply T_eq_of_small ha hb
  intro p hp r hr k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hr hk
  rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp only [T_apply, commCoeff]
  all_goals norm_num
  all_goals simp [vp2_q0, vp2_q1, vp2_q2, vp2_q3, vp2_q4, vp2_q5, vp2_q6, vp2_q7, vp2_q8, vp2_q9, vp2_q10, vp2_q11, vp2_q12, vp2_q13, vp2_q14, vp2_q15, vp2_q16, vp2_q17, vp2_q18, vp2_q19, vp3_q0, vp3_q1, vp3_q2, vp3_q3, vp3_q4, vp3_q5, vp3_q6, vp3_q7, vp3_q8, vp3_q9, vp3_q10, vp3_q11, vp3_q12, vp3_q13, vp3_q14, vp3_q15, vp3_q16, vp3_q17, vp3_q18, vp3_q19]
  all_goals norm_num

lemma T_class_4 : T (-3 : ℚ) = (2 : ℚ) • T (1 / 3 : ℚ) := by
  have ha : Small (-3 : ℚ) := small_q8
  have hb : Small (1 / 3 : ℚ) := small_q0
  apply T_eq_of_small ha hb
  intro p hp r hr k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hr hk
  rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp only [T_apply, commCoeff]
  all_goals norm_num
  all_goals simp [vp2_q0, vp2_q1, vp2_q2, vp2_q3, vp2_q4, vp2_q5, vp2_q6, vp2_q7, vp2_q8, vp2_q9, vp2_q10, vp2_q11, vp2_q12, vp2_q13, vp2_q14, vp2_q15, vp2_q16, vp2_q17, vp2_q18, vp2_q19, vp3_q0, vp3_q1, vp3_q2, vp3_q3, vp3_q4, vp3_q5, vp3_q6, vp3_q7, vp3_q8, vp3_q9, vp3_q10, vp3_q11, vp3_q12, vp3_q13, vp3_q14, vp3_q15, vp3_q16, vp3_q17, vp3_q18, vp3_q19]
  all_goals norm_num

lemma T_class_5 : T (1 / 4 : ℚ) = (1 : ℚ) • T (4 : ℚ) := by
  have ha : Small (1 / 4 : ℚ) := small_q12
  have hb : Small (4 : ℚ) := small_q9
  apply T_eq_of_small ha hb
  intro p hp r hr k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hr hk
  rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp only [T_apply, commCoeff]
  all_goals norm_num
  all_goals simp [vp2_q0, vp2_q1, vp2_q2, vp2_q3, vp2_q4, vp2_q5, vp2_q6, vp2_q7, vp2_q8, vp2_q9, vp2_q10, vp2_q11, vp2_q12, vp2_q13, vp2_q14, vp2_q15, vp2_q16, vp2_q17, vp2_q18, vp2_q19, vp3_q0, vp3_q1, vp3_q2, vp3_q3, vp3_q4, vp3_q5, vp3_q6, vp3_q7, vp3_q8, vp3_q9, vp3_q10, vp3_q11, vp3_q12, vp3_q13, vp3_q14, vp3_q15, vp3_q16, vp3_q17, vp3_q18, vp3_q19]
  all_goals norm_num

lemma T_class_6 : T (-2 : ℚ) = (1 / 4 : ℚ) • T (4 : ℚ) := by
  have ha : Small (-2 : ℚ) := small_q7
  have hb : Small (4 : ℚ) := small_q9
  apply T_eq_of_small ha hb
  intro p hp r hr k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hr hk
  rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp only [T_apply, commCoeff]
  all_goals norm_num
  all_goals simp [vp2_q0, vp2_q1, vp2_q2, vp2_q3, vp2_q4, vp2_q5, vp2_q6, vp2_q7, vp2_q8, vp2_q9, vp2_q10, vp2_q11, vp2_q12, vp2_q13, vp2_q14, vp2_q15, vp2_q16, vp2_q17, vp2_q18, vp2_q19, vp3_q0, vp3_q1, vp3_q2, vp3_q3, vp3_q4, vp3_q5, vp3_q6, vp3_q7, vp3_q8, vp3_q9, vp3_q10, vp3_q11, vp3_q12, vp3_q13, vp3_q14, vp3_q15, vp3_q16, vp3_q17, vp3_q18, vp3_q19]
  all_goals norm_num

lemma T_class_7 : T (-1 / 2 : ℚ) = (1 / 4 : ℚ) • T (4 : ℚ) := by
  have ha : Small (-1 / 2 : ℚ) := small_q14
  have hb : Small (4 : ℚ) := small_q9
  apply T_eq_of_small ha hb
  intro p hp r hr k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hr hk
  rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp only [T_apply, commCoeff]
  all_goals norm_num
  all_goals simp [vp2_q0, vp2_q1, vp2_q2, vp2_q3, vp2_q4, vp2_q5, vp2_q6, vp2_q7, vp2_q8, vp2_q9, vp2_q10, vp2_q11, vp2_q12, vp2_q13, vp2_q14, vp2_q15, vp2_q16, vp2_q17, vp2_q18, vp2_q19, vp3_q0, vp3_q1, vp3_q2, vp3_q3, vp3_q4, vp3_q5, vp3_q6, vp3_q7, vp3_q8, vp3_q9, vp3_q10, vp3_q11, vp3_q12, vp3_q13, vp3_q14, vp3_q15, vp3_q16, vp3_q17, vp3_q18, vp3_q19]
  all_goals norm_num

lemma T_class_8 : T (-8 : ℚ) = (9 / 2 : ℚ) • T (4 : ℚ) := by
  have ha : Small (-8 : ℚ) := small_q11
  have hb : Small (4 : ℚ) := small_q9
  apply T_eq_of_small ha hb
  intro p hp r hr k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hr hk
  rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp only [T_apply, commCoeff]
  all_goals norm_num
  all_goals simp [vp2_q0, vp2_q1, vp2_q2, vp2_q3, vp2_q4, vp2_q5, vp2_q6, vp2_q7, vp2_q8, vp2_q9, vp2_q10, vp2_q11, vp2_q12, vp2_q13, vp2_q14, vp2_q15, vp2_q16, vp2_q17, vp2_q18, vp2_q19, vp3_q0, vp3_q1, vp3_q2, vp3_q3, vp3_q4, vp3_q5, vp3_q6, vp3_q7, vp3_q8, vp3_q9, vp3_q10, vp3_q11, vp3_q12, vp3_q13, vp3_q14, vp3_q15, vp3_q16, vp3_q17, vp3_q18, vp3_q19]
  all_goals norm_num

lemma T_class_9 : T (-1 / 8 : ℚ) = (9 / 2 : ℚ) • T (4 : ℚ) := by
  have ha : Small (-1 / 8 : ℚ) := small_q16
  have hb : Small (4 : ℚ) := small_q9
  apply T_eq_of_small ha hb
  intro p hp r hr k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hr hk
  rcases hp with rfl | rfl <;> rcases hr with rfl | rfl <;> rcases hk with rfl | rfl <;>
    simp only [T_apply, commCoeff]
  all_goals norm_num
  all_goals simp [vp2_q0, vp2_q1, vp2_q2, vp2_q3, vp2_q4, vp2_q5, vp2_q6, vp2_q7, vp2_q8, vp2_q9, vp2_q10, vp2_q11, vp2_q12, vp2_q13, vp2_q14, vp2_q15, vp2_q16, vp2_q17, vp2_q18, vp2_q19, vp3_q0, vp3_q1, vp3_q2, vp3_q3, vp3_q4, vp3_q5, vp3_q6, vp3_q7, vp3_q8, vp3_q9, vp3_q10, vp3_q11, vp3_q12, vp3_q13, vp3_q14, vp3_q15, vp3_q16, vp3_q17, vp3_q18, vp3_q19]
  all_goals norm_num

lemma T_three_eq : T (3 : ℚ) = T (1/3 : ℚ) := by simpa using T_class_2
lemma T_one_quarter_eq : T (1/4 : ℚ) = T (4 : ℚ) := by simpa using T_class_5

/-- The two exceptional six-element classes are rank-one families for `T_3`. -/
theorem class_C3_rank_one :
    T (1/3 : ℚ) = T (1/3 : ℚ) ∧ T (-1/3 : ℚ) = (2 : ℚ) • T (1/3 : ℚ) ∧
    T (1/9 : ℚ) = (12 : ℚ) • T (1/3 : ℚ) ∧ T (3 : ℚ) = T (1/3 : ℚ) ∧
    T (9 : ℚ) = (12 : ℚ) • T (1/3 : ℚ) ∧ T (-3 : ℚ) = (2 : ℚ) • T (1/3 : ℚ) := by
  exact ⟨rfl, T_class_0, T_class_1, T_three_eq, T_class_3, T_class_4⟩

theorem class_C2_rank_one :
    T (4 : ℚ) = T (4 : ℚ) ∧ T (1/4 : ℚ) = T (4 : ℚ) ∧
    T (-2 : ℚ) = (1/4 : ℚ) • T (4 : ℚ) ∧ T (-1/2 : ℚ) = (1/4 : ℚ) • T (4 : ℚ) ∧
    T (-8 : ℚ) = (9/2 : ℚ) • T (4 : ℚ) ∧ T (-1/8 : ℚ) = (9/2 : ℚ) • T (4 : ℚ) := by
  exact ⟨rfl, T_one_quarter_eq, T_class_6, T_class_7, T_class_8, T_class_9⟩

end RamakrishnanDegreeFive
