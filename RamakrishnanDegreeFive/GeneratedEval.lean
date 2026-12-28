import RamakrishnanDegreeFive.VpEval

open RamakrishnanDegreeFive
open scoped BigOperators

namespace RamakrishnanDegreeFive

-- q_0 = 1/3
lemma small_q0 : Small (1 / 3 : ℚ) := by
  apply small_of_repr (a := 0) (b := 0) (c := 0) (d := 1) (a' := 1) (b' := 0) (c' := 0) (d' := 1)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

lemma vp2_q0 : vp p2 (1 / 3 : ℚ) = (0 : ℤ) - (0 : ℤ) := by
  rw [vp_p2_of_repr (a := 0) (b := 0) (c := 0) (d := 1)]
  · norm_num
  · norm_num
  · norm_num

lemma vp3_q0 : vp p3 (1 / 3 : ℚ) = (0 : ℤ) - (1 : ℤ) := by
  rw [vp_p3_of_repr (a := 0) (b := 0) (c := 0) (d := 1)]
  · norm_num
  · norm_num
  · norm_num

-- q_1 = 2/3
lemma small_q1 : Small (2 / 3 : ℚ) := by
  apply small_of_repr (a := 1) (b := 0) (c := 0) (d := 1) (a' := 0) (b' := 0) (c' := 0) (d' := 1)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

lemma vp2_q1 : vp p2 (2 / 3 : ℚ) = (1 : ℤ) - (0 : ℤ) := by
  rw [vp_p2_of_repr (a := 1) (b := 0) (c := 0) (d := 1)]
  · norm_num
  · norm_num
  · norm_num

lemma vp3_q1 : vp p3 (2 / 3 : ℚ) = (0 : ℤ) - (1 : ℤ) := by
  rw [vp_p3_of_repr (a := 1) (b := 0) (c := 0) (d := 1)]
  · norm_num
  · norm_num
  · norm_num

-- q_2 = -1/3
lemma small_q2 : Small (-1 / 3 : ℚ) := by
  apply small_of_repr (a := 0) (b := 0) (c := 0) (d := 1) (a' := 2) (b' := 0) (c' := 0) (d' := 1)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

lemma vp2_q2 : vp p2 (-1 / 3 : ℚ) = (0 : ℤ) - (0 : ℤ) := by
  rw [vp_p2_of_repr (a := 0) (b := 0) (c := 0) (d := 1)]
  · norm_num
  · norm_num
  · norm_num

lemma vp3_q2 : vp p3 (-1 / 3 : ℚ) = (0 : ℤ) - (1 : ℤ) := by
  rw [vp_p3_of_repr (a := 0) (b := 0) (c := 0) (d := 1)]
  · norm_num
  · norm_num
  · norm_num

-- q_3 = 4/3
lemma small_q3 : Small (4 / 3 : ℚ) := by
  apply small_of_repr (a := 2) (b := 0) (c := 0) (d := 1) (a' := 0) (b' := 0) (c' := 0) (d' := 1)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

lemma vp2_q3 : vp p2 (4 / 3 : ℚ) = (2 : ℤ) - (0 : ℤ) := by
  rw [vp_p2_of_repr (a := 2) (b := 0) (c := 0) (d := 1)]
  · norm_num
  · norm_num
  · norm_num

lemma vp3_q3 : vp p3 (4 / 3 : ℚ) = (0 : ℤ) - (1 : ℤ) := by
  rw [vp_p3_of_repr (a := 2) (b := 0) (c := 0) (d := 1)]
  · norm_num
  · norm_num
  · norm_num

-- q_4 = 1/9
lemma small_q4 : Small (1 / 9 : ℚ) := by
  apply small_of_repr (a := 0) (b := 0) (c := 0) (d := 2) (a' := 3) (b' := 0) (c' := 0) (d' := 2)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

lemma vp2_q4 : vp p2 (1 / 9 : ℚ) = (0 : ℤ) - (0 : ℤ) := by
  rw [vp_p2_of_repr (a := 0) (b := 0) (c := 0) (d := 2)]
  · norm_num
  · norm_num
  · norm_num

lemma vp3_q4 : vp p3 (1 / 9 : ℚ) = (0 : ℤ) - (2 : ℤ) := by
  rw [vp_p3_of_repr (a := 0) (b := 0) (c := 0) (d := 2)]
  · norm_num
  · norm_num
  · norm_num

-- q_5 = 8/9
lemma small_q5 : Small (8 / 9 : ℚ) := by
  apply small_of_repr (a := 3) (b := 0) (c := 0) (d := 2) (a' := 0) (b' := 0) (c' := 0) (d' := 2)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

lemma vp2_q5 : vp p2 (8 / 9 : ℚ) = (3 : ℤ) - (0 : ℤ) := by
  rw [vp_p2_of_repr (a := 3) (b := 0) (c := 0) (d := 2)]
  · norm_num
  · norm_num
  · norm_num

lemma vp3_q5 : vp p3 (8 / 9 : ℚ) = (0 : ℤ) - (2 : ℤ) := by
  rw [vp_p3_of_repr (a := 3) (b := 0) (c := 0) (d := 2)]
  · norm_num
  · norm_num
  · norm_num

-- q_6 = 3
lemma small_q6 : Small (3 : ℚ) := by
  apply small_of_repr (a := 0) (b := 1) (c := 0) (d := 0) (a' := 1) (b' := 0) (c' := 0) (d' := 0)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

lemma vp2_q6 : vp p2 (3 : ℚ) = (0 : ℤ) - (0 : ℤ) := by
  rw [vp_p2_of_repr (a := 0) (b := 1) (c := 0) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

lemma vp3_q6 : vp p3 (3 : ℚ) = (1 : ℤ) - (0 : ℤ) := by
  rw [vp_p3_of_repr (a := 0) (b := 1) (c := 0) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

-- q_7 = -2
lemma small_q7 : Small (-2 : ℚ) := by
  apply small_of_repr (a := 1) (b := 0) (c := 0) (d := 0) (a' := 0) (b' := 1) (c' := 0) (d' := 0)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

lemma vp2_q7 : vp p2 (-2 : ℚ) = (1 : ℤ) - (0 : ℤ) := by
  rw [vp_p2_of_repr (a := 1) (b := 0) (c := 0) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

lemma vp3_q7 : vp p3 (-2 : ℚ) = (0 : ℤ) - (0 : ℤ) := by
  rw [vp_p3_of_repr (a := 1) (b := 0) (c := 0) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

-- q_8 = -3
lemma small_q8 : Small (-3 : ℚ) := by
  apply small_of_repr (a := 0) (b := 1) (c := 0) (d := 0) (a' := 2) (b' := 0) (c' := 0) (d' := 0)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

lemma vp2_q8 : vp p2 (-3 : ℚ) = (0 : ℤ) - (0 : ℤ) := by
  rw [vp_p2_of_repr (a := 0) (b := 1) (c := 0) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

lemma vp3_q8 : vp p3 (-3 : ℚ) = (1 : ℤ) - (0 : ℤ) := by
  rw [vp_p3_of_repr (a := 0) (b := 1) (c := 0) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

-- q_9 = 4
lemma small_q9 : Small (4 : ℚ) := by
  apply small_of_repr (a := 2) (b := 0) (c := 0) (d := 0) (a' := 0) (b' := 1) (c' := 0) (d' := 0)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

lemma vp2_q9 : vp p2 (4 : ℚ) = (2 : ℤ) - (0 : ℤ) := by
  rw [vp_p2_of_repr (a := 2) (b := 0) (c := 0) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

lemma vp3_q9 : vp p3 (4 : ℚ) = (0 : ℤ) - (0 : ℤ) := by
  rw [vp_p3_of_repr (a := 2) (b := 0) (c := 0) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

-- q_10 = 9
lemma small_q10 : Small (9 : ℚ) := by
  apply small_of_repr (a := 0) (b := 2) (c := 0) (d := 0) (a' := 3) (b' := 0) (c' := 0) (d' := 0)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

lemma vp2_q10 : vp p2 (9 : ℚ) = (0 : ℤ) - (0 : ℤ) := by
  rw [vp_p2_of_repr (a := 0) (b := 2) (c := 0) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

lemma vp3_q10 : vp p3 (9 : ℚ) = (2 : ℤ) - (0 : ℤ) := by
  rw [vp_p3_of_repr (a := 0) (b := 2) (c := 0) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

-- q_11 = -8
lemma small_q11 : Small (-8 : ℚ) := by
  apply small_of_repr (a := 3) (b := 0) (c := 0) (d := 0) (a' := 0) (b' := 2) (c' := 0) (d' := 0)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

lemma vp2_q11 : vp p2 (-8 : ℚ) = (3 : ℤ) - (0 : ℤ) := by
  rw [vp_p2_of_repr (a := 3) (b := 0) (c := 0) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

lemma vp3_q11 : vp p3 (-8 : ℚ) = (0 : ℤ) - (0 : ℤ) := by
  rw [vp_p3_of_repr (a := 3) (b := 0) (c := 0) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

-- q_12 = 1/4
lemma small_q12 : Small (1 / 4 : ℚ) := by
  apply small_of_repr (a := 0) (b := 0) (c := 2) (d := 0) (a' := 0) (b' := 1) (c' := 2) (d' := 0)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

lemma vp2_q12 : vp p2 (1 / 4 : ℚ) = (0 : ℤ) - (2 : ℤ) := by
  rw [vp_p2_of_repr (a := 0) (b := 0) (c := 2) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

lemma vp3_q12 : vp p3 (1 / 4 : ℚ) = (0 : ℤ) - (0 : ℤ) := by
  rw [vp_p3_of_repr (a := 0) (b := 0) (c := 2) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

-- q_13 = 3/4
lemma small_q13 : Small (3 / 4 : ℚ) := by
  apply small_of_repr (a := 0) (b := 1) (c := 2) (d := 0) (a' := 0) (b' := 0) (c' := 2) (d' := 0)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

lemma vp2_q13 : vp p2 (3 / 4 : ℚ) = (0 : ℤ) - (2 : ℤ) := by
  rw [vp_p2_of_repr (a := 0) (b := 1) (c := 2) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

lemma vp3_q13 : vp p3 (3 / 4 : ℚ) = (1 : ℤ) - (0 : ℤ) := by
  rw [vp_p3_of_repr (a := 0) (b := 1) (c := 2) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

-- q_14 = -1/2
lemma small_q14 : Small (-1 / 2 : ℚ) := by
  apply small_of_repr (a := 0) (b := 0) (c := 1) (d := 0) (a' := 0) (b' := 1) (c' := 1) (d' := 0)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

lemma vp2_q14 : vp p2 (-1 / 2 : ℚ) = (0 : ℤ) - (1 : ℤ) := by
  rw [vp_p2_of_repr (a := 0) (b := 0) (c := 1) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

lemma vp3_q14 : vp p3 (-1 / 2 : ℚ) = (0 : ℤ) - (0 : ℤ) := by
  rw [vp_p3_of_repr (a := 0) (b := 0) (c := 1) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

-- q_15 = 3/2
lemma small_q15 : Small (3 / 2 : ℚ) := by
  apply small_of_repr (a := 0) (b := 1) (c := 1) (d := 0) (a' := 0) (b' := 0) (c' := 1) (d' := 0)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

lemma vp2_q15 : vp p2 (3 / 2 : ℚ) = (0 : ℤ) - (1 : ℤ) := by
  rw [vp_p2_of_repr (a := 0) (b := 1) (c := 1) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

lemma vp3_q15 : vp p3 (3 / 2 : ℚ) = (1 : ℤ) - (0 : ℤ) := by
  rw [vp_p3_of_repr (a := 0) (b := 1) (c := 1) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

-- q_16 = -1/8
lemma small_q16 : Small (-1 / 8 : ℚ) := by
  apply small_of_repr (a := 0) (b := 0) (c := 3) (d := 0) (a' := 0) (b' := 2) (c' := 3) (d' := 0)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

lemma vp2_q16 : vp p2 (-1 / 8 : ℚ) = (0 : ℤ) - (3 : ℤ) := by
  rw [vp_p2_of_repr (a := 0) (b := 0) (c := 3) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

lemma vp3_q16 : vp p3 (-1 / 8 : ℚ) = (0 : ℤ) - (0 : ℤ) := by
  rw [vp_p3_of_repr (a := 0) (b := 0) (c := 3) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

-- q_17 = 9/8
lemma small_q17 : Small (9 / 8 : ℚ) := by
  apply small_of_repr (a := 0) (b := 2) (c := 3) (d := 0) (a' := 0) (b' := 0) (c' := 3) (d' := 0)
  · norm_num
  · norm_num
  · norm_num
  · norm_num

lemma vp2_q17 : vp p2 (9 / 8 : ℚ) = (0 : ℤ) - (3 : ℤ) := by
  rw [vp_p2_of_repr (a := 0) (b := 2) (c := 3) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

lemma vp3_q17 : vp p3 (9 / 8 : ℚ) = (2 : ℤ) - (0 : ℤ) := by
  rw [vp_p3_of_repr (a := 0) (b := 2) (c := 3) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

lemma vp2_q18 : vp p2 (2 : ℚ) = (1 : ℤ) - (0 : ℤ) := by
  rw [vp_p2_of_repr (a := 1) (b := 0) (c := 0) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

lemma vp3_q18 : vp p3 (2 : ℚ) = (0 : ℤ) - (0 : ℤ) := by
  rw [vp_p3_of_repr (a := 1) (b := 0) (c := 0) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

lemma vp2_q19 : vp p2 (8 : ℚ) = (3 : ℤ) - (0 : ℤ) := by
  rw [vp_p2_of_repr (a := 3) (b := 0) (c := 0) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

lemma vp3_q19 : vp p3 (8 : ℚ) = (0 : ℤ) - (0 : ℤ) := by
  rw [vp_p3_of_repr (a := 3) (b := 0) (c := 0) (d := 0)]
  · norm_num
  · norm_num
  · norm_num

end RamakrishnanDegreeFive
