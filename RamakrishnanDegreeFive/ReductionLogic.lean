import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Abstract reduction logic for the degree-five Ramakrishnan proof

These two unconditional linear-algebra lemmas isolate the logical core of the
paper proof:

* `linearMap_injective_of_transcendental`: a linear map to a field that sends
  every nonzero vector to an element transcendental over the base field is
  injective (this is how Goel's period-independence corollary yields injectivity
  of the period map).
* `injective_of_submodule_cover`: if a linear map is injective on a family of
  submodules covering the source, it is injective on the source (this is how
  the number-field injectivity descends to an algebraic extension, the images
  of the number-field K-groups forming a directed covering union).

They formalize the *logic of the reduction*, not Goel's motivic theorem.
-/

open scoped BigOperators

namespace RamakrishnanDegreeFive

/-- If a linear map to a field sends every nonzero vector to a transcendental
element, then it is injective. -/
theorem linearMap_injective_of_transcendental
    {K V C : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Field C] [Algebra K C] (f : V →ₗ[K] C)
    (h : ∀ x : V, x ≠ 0 → Transcendental K (f x)) :
    Function.Injective f := by
  intro x y hxy
  by_contra hne
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hne
  have ht := h (x - y) hsub
  have h0 : f (x - y) = 0 := by rw [map_sub, hxy, sub_self]
  rw [h0] at ht
  exact ht isAlgebraic_zero

/-- If a linear map is injective on each member of a covering family of
submodules, then it is injective on the whole module. -/
theorem injective_of_submodule_cover
    {R ι V T : Type*} [Field R] [AddCommGroup V] [Module R V]
    [AddCommGroup T] [Module R T]
    (f : V →ₗ[R] T) (U : ι → Submodule R V)
    (hcover : ∀ x : V, ∃ i, x ∈ U i)
    (hU : ∀ i, Function.Injective (f.comp (U i).subtype)) :
    Function.Injective f := by
  intro x y hxy
  obtain ⟨i, hi⟩ := hcover (x - y)
  have hzero : x - y = 0 := by
    have hcomp : (f.comp (U i).subtype) (⟨x - y, hi⟩ : U i) = 0 := by
      simp only [LinearMap.comp_apply, Submodule.subtype_apply]
      rw [map_sub, hxy, sub_self]
    have hsub : ((⟨x - y, hi⟩ : U i)) = 0 := by
      apply hU i
      simpa using hcomp
    exact congrArg Subtype.val hsub
  exact sub_eq_zero.mp hzero

end RamakrishnanDegreeFive
