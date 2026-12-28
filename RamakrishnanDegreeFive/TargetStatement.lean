import RamakrishnanDegreeFive.SignedPrimes
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.FieldTheory.FinTrdeg

/-!
# A conditional interface for the trilogarithm tensor-rank law

The preprint `abderr03/polylogarithms-at-algebraic-points` proves, under its
arithmetic hypotheses (O) and (R), that for rational arguments the transcendence
degree over `B_2` of the values `Li_3(q_i)` equals the rational rank of the
tensors `T_3(q_i)`.  We do NOT prove (O)/(R) here.  Instead the rank law is
isolated as the proposition `TrilogRankLaw B Ω z` below; everything derived
from it is conditional on this interface.
-/

open RamakrishnanDegreeFive
open scoped BigOperators

namespace RamakrishnanDegreeFive

/-- `TrilogRankLaw B Ω z` is the conditional (O),(R) tensor-rank statement for
trilogarithms: for every finite family of rational arguments `q i`, the values
`z (q i)` are algebraically independent over `B` if and only if the tensors
`T_3 (q i)` are linearly independent over `ℚ`.

Here `B` is the coefficient field (the paper's `B_2` inside `ℂ`) and `z` is the
map `q ↦ Li_3(q)` taking values in a `B`-algebra `Ω` (for the paper, `Ω = ℂ`).
The statement is an interface/hypothesis, not a theorem proved in this
repository. -/
def TrilogRankLaw (B Ω : Type*) [Field B] [Field Ω] [Algebra B Ω] (z : ℚ → Ω) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (q : ι → ℚ),
    LinearIndependent ℚ (fun i => T (q i)) ↔ AlgebraicIndependent B (fun i => z (q i))

/-- Conditional corollary: under the rank law, the signed odd-prime family has
algebraically independent trilogarithm values over the coefficient field. -/
theorem signed_odd_primes_algebraicIndependent_of_rankLaw
    {B Ω : Type*} [Field B] [Field Ω] [Algebra B Ω] {z : ℚ → Ω}
    (h : TrilogRankLaw B Ω z)
    (S : Finset Nat.Primes) (hS : ∀ p ∈ S, p ≠ p2)
    (ε : Nat.Primes → ℚ) (hε : ∀ p, ε p = 1 ∨ ε p = -1) :
    AlgebraicIndependent B (fun p : {p : Nat.Primes // p ∈ S} =>
      z (ε p.val * (p.val.val : ℚ))) := by
  classical
  exact (h {p : Nat.Primes // p ∈ S} (fun p => ε p.val * (p.val.val : ℚ))).mp
    (signed_odd_primes_linearIndependent S hS ε hε)

/-- Conditional corollary: under the rank law, proportional nonzero tensors give
algebraically dependent trilogarithm values. -/
theorem algebraicDependent_of_proportional_rankLaw
    {B Ω : Type*} [Field B] [Field Ω] [Algebra B Ω] {z : ℚ → Ω}
    (h : TrilogRankLaw B Ω z) {q q' : ℚ} (c : ℚ)
    (hprop : T q' = c • T q) :
    ¬ AlgebraicIndependent B (fun i : Fin 2 => z (if i = 0 then q else q')) := by
  classical
  intro hli
  have hlin : LinearIndependent ℚ (fun i : Fin 2 => T (if i = 0 then q else q')) :=
    (h (Fin 2) (fun i : Fin 2 => if i = 0 then q else q')).mpr hli
  let g : Fin 2 → ℚ := fun i => if i = 0 then c else -1
  have hsum : ∑ i : Fin 2, g i • T ((fun i : Fin 2 => if i = 0 then q else q') i) = 0 := by
    simp only [Fin.sum_univ_two]
    simp [g, hprop]
  have h1 := (linearIndependent_iff'.1 hlin) Finset.univ g (by simpa using hsum) 1 (by simp)
  simp [g] at h1

end RamakrishnanDegreeFive
