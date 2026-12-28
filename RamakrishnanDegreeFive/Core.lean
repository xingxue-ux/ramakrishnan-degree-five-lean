import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Tactic

/-!
# Trilogarithm tensors at rational arguments: definitions

Computable, finitely-supported models of the classes `[q]` in
`Q^x ⊗_Z Q`, `s_q = [q] ∧ [1 - q]`, and `T_3(q) = s_q ⊗ [q]`.
All statements in this file are unconditional.
-/

open scoped BigOperators

namespace RamakrishnanDegreeFive

local instance primeFact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Signed `p`-adic valuation of a rational number, `vp p 0 = 0`. -/
def vp (p : Nat.Primes) (q : ℚ) : ℤ := padicValRat p.val q

@[simp] theorem vp_zero (p : Nat.Primes) : vp p 0 = 0 := by simp [vp]

@[simp] theorem vp_one (p : Nat.Primes) : vp p 1 = 0 := by simp [vp]

theorem vp_mul (p : Nat.Primes) {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) :
    vp p (x * y) = vp p x + vp p y :=
  padicValRat.mul hx hy

@[simp] theorem vp_inv (p : Nat.Primes) (x : ℚ) : vp p x⁻¹ = -vp p x :=
  padicValRat.inv x

@[simp] theorem vp_neg (p : Nat.Primes) (x : ℚ) : vp p (-x) = vp p x :=
  padicValRat.neg x

@[simp] theorem vp_prime (p s : Nat.Primes) :
    vp p (s.val : ℚ) = if p = s then 1 else 0 := by
  unfold vp
  split
  · subst s
    exact padicValRat.self p.property.one_lt
  · rename_i h
    rw [padicValRat.of_nat, padicValNat_primes (mt Subtype.ext h), Int.ofNat_zero]

/-- Prime support of a natural number. -/
def factorSupport (n : ℕ) : Finset Nat.Primes := n.primeFactors.subtype Nat.Prime

@[simp] theorem mem_factorSupport {p : Nat.Primes} {n : ℕ} :
    p ∈ factorSupport n ↔ p.val ∈ n.primeFactors := Finset.mem_subtype

/-- Primes occurring in either `q` or `1 - q`. -/
def primeSupport (q : ℚ) : Finset Nat.Primes :=
  factorSupport q.num.natAbs ∪ factorSupport q.den ∪
    factorSupport (1 - q).num.natAbs ∪ factorSupport (1 - q).den

lemma mem_primeSupport_of_num {q : ℚ} {p : Nat.Primes} (h : p ∈ factorSupport q.num.natAbs) :
    p ∈ primeSupport q :=
  Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
    (Finset.mem_union.mpr (Or.inl h)))))

lemma mem_primeSupport_of_den {q : ℚ} {p : Nat.Primes} (h : p ∈ factorSupport q.den) :
    p ∈ primeSupport q :=
  Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
    (Finset.mem_union.mpr (Or.inr h)))))

lemma mem_primeSupport_of_num_one_sub {q : ℚ} {p : Nat.Primes}
    (h : p ∈ factorSupport (1 - q).num.natAbs) : p ∈ primeSupport q :=
  Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr h)))

lemma mem_primeSupport_of_den_one_sub {q : ℚ} {p : Nat.Primes}
    (h : p ∈ factorSupport (1 - q).den) : p ∈ primeSupport q :=
  Finset.mem_union.mpr (Or.inr h)

theorem vp_eq_factorization (p : Nat.Primes) (q : ℚ) :
    vp p q = (q.num.natAbs.factorization p.val : ℤ) - q.den.factorization p.val := by
  rw [Nat.factorization_def _ p.property, Nat.factorization_def _ p.property]
  rfl

theorem vp_eq_zero_of_notMem_factor {q : ℚ} {p : Nat.Primes}
    (h : p ∉ factorSupport q.num.natAbs ∪ factorSupport q.den) : vp p q = 0 := by
  simp only [Finset.mem_union, mem_factorSupport, ← Nat.support_factorization,
    Finsupp.mem_support_iff, not_or, not_ne_iff] at h
  rw [vp_eq_factorization, h.1, h.2, sub_self]

theorem vp_eq_zero_of_notMem {q : ℚ} {p : Nat.Primes} (h : p ∉ primeSupport q) : vp p q = 0 := by
  apply vp_eq_zero_of_notMem_factor
  intro hm
  rcases Finset.mem_union.mp hm with hA | hB
  · exact h (mem_primeSupport_of_num hA)
  · exact h (mem_primeSupport_of_den hB)

theorem vp_eq_zero_of_notMem_one_sub {q : ℚ} {p : Nat.Primes} (h : p ∉ primeSupport q) :
    vp p (1 - q) = 0 := by
  apply vp_eq_zero_of_notMem_factor
  intro hm
  rcases Finset.mem_union.mp hm with hC | hD
  · exact h (mem_primeSupport_of_num_one_sub hC)
  · exact h (mem_primeSupport_of_den_one_sub hD)

/-- `commCoeff r p q = v_r(q) v_p(1-q) - v_p(q) v_r(1-q)`. -/
def commCoeff (r p : Nat.Primes) (q : ℚ) : ℤ :=
  vp r q * vp p (1 - q) - vp p q * vp r (1 - q)

lemma commCoeff_eq_zero_of_notMem_left {q : ℚ} {p r : Nat.Primes}
    (hp : p ∉ primeSupport q) : commCoeff p r q = 0 := by
  have hq : vp p q = 0 := vp_eq_zero_of_notMem hp
  have hq1 : vp p (1 - q) = 0 := vp_eq_zero_of_notMem_one_sub hp
  simp [commCoeff, hq, hq1]

lemma commCoeff_eq_zero_of_notMem_right {q : ℚ} {p r : Nat.Primes}
    (hr : r ∉ primeSupport q) : commCoeff p r q = 0 := by
  have hq : vp r q = 0 := vp_eq_zero_of_notMem hr
  have hq1 : vp r (1 - q) = 0 := vp_eq_zero_of_notMem_one_sub hr
  simp [commCoeff, hq, hq1]

/-- The symbol vector `s_q = [q] ∧ [1 - q]`, as a finitely supported function of prime pairs. -/
noncomputable def liSymbol (q : ℚ) : (Nat.Primes × Nat.Primes) →₀ ℚ :=
  Finsupp.onFinset ((primeSupport q) ×ˢ (primeSupport q))
    (fun pr => (commCoeff pr.1 pr.2 q : ℚ)) (by
      rintro ⟨p, r⟩ h
      rw [Finset.mem_product]
      by_cases hp : p ∈ primeSupport q
      · by_cases hr : r ∈ primeSupport q
        · exact ⟨hp, hr⟩
        · exfalso
          apply h
          have := commCoeff_eq_zero_of_notMem_right (q := q) (p := p) hr
          simp [this]
      · exfalso
        apply h
        have := commCoeff_eq_zero_of_notMem_left (q := q) (r := r) hp
        simp [this])

@[simp] theorem liSymbol_apply (q : ℚ) (p r : Nat.Primes) :
    liSymbol q (p, r) = (commCoeff p r q : ℚ) := by
  simp [liSymbol]

/-- The trilogarithm tensor `T_3(q) = s_q ⊗ [q]`, as a finitely supported function of
prime triples `(p, r, k)`. -/
noncomputable def T (q : ℚ) : (Nat.Primes × Nat.Primes × Nat.Primes) →₀ ℚ :=
  Finsupp.onFinset ((primeSupport q) ×ˢ ((primeSupport q) ×ˢ (primeSupport q)))
    (fun t => (commCoeff t.1 t.2.1 q : ℚ) * (vp t.2.2 q : ℚ)) (by
      rintro ⟨p, r, k⟩ h
      simp only [Finset.mem_product]
      by_cases hp : p ∈ primeSupport q
      · by_cases hr : r ∈ primeSupport q
        · by_cases hk : k ∈ primeSupport q
          · exact ⟨hp, hr, hk⟩
          · exfalso
            apply h
            have hq : vp k q = 0 := vp_eq_zero_of_notMem hk
            simp [hq]
        · exfalso
          apply h
          have := commCoeff_eq_zero_of_notMem_right (q := q) (p := p) hr
          simp [this]
      · exfalso
        apply h
        have := commCoeff_eq_zero_of_notMem_left (q := q) (r := r) hp
        simp [this])

@[simp] theorem T_apply (q : ℚ) (p r k : Nat.Primes) :
    T q (p, r, k) = (commCoeff p r q : ℚ) * (vp k q : ℚ) := by
  simp [T]

end RamakrishnanDegreeFive
