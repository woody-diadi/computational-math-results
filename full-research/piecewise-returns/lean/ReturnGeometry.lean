import ComplexPlane
import Mathlib.Tactic.Ring

/-! Public theorem matching the short paper, on the actual complex affine
plane. Algebraic closed subsets are common zeros of sets of bivariate
polynomials; no extra topology is imposed on the set of complex points. -/
noncomputable section
open Polynomial
namespace PiecewiseReturns.Geometry

def commonZeros {K : Type*} [CommRing K] (E : Set (BPoly K)) : Set (K × K) :=
  {q | ∀ p∈E, value p q = 0}

theorem marked_hyperplane_eq : {q : ℂ × ℂ | q.1=0} = commonZeros {X} := by
  ext q
  simp [commonZeros,value]

theorem inverse_hyperplane_eq :
    {q : ℂ × ℂ | q.1=q.2-1} =
      commonZeros {(X : BPoly ℂ)-C ((X : Polynomial ℂ)-1)} := by
  ext q
  simp [commonZeros,value,sub_eq_zero]

/-- The two affine polynomials on the exceptional branch extend to an affine
automorphism of the *whole* ambient plane, not just an injection on the line.
The other branch is the unconditional elementary shear. -/
theorem ambient_branches {K : Type*} [CommRing K] :
    Function.Bijective (fun p : K × K => (-p.1-p.2,1-p.2)) ∧
    Function.Bijective (@shearP K _) := by
  constructor
  · apply Function.bijective_iff_has_inverse.mpr
    refine ⟨fun p => (-p.1+p.2-1,1-p.2),?_,?_⟩ <;>
      rintro ⟨x,y⟩ <;> apply Prod.ext <;> dsimp <;> ring
  · apply Function.bijective_iff_has_inverse.mpr
    refine ⟨unShearP,?_,?_⟩ <;> rintro ⟨x,y⟩ <;>
      apply Prod.ext <;> dsimp [shearP,unShearP] <;> ring

/-- Every affine algebraic subset containing this orbit is the entire plane. -/
theorem closed_containing_orbit (E : Set (BPoly ℂ))
    (h : ∀ n, iter ((0,0):ℂ × ℂ) n ∈ commonZeros E) : commonZeros E = Set.univ := by
  apply Set.eq_univ_of_forall
  intro q p hp
  have ez : p=0 := vanished_polynomial p (fun n => h n p hp)
  simp [ez,value]

/-- Main result of the short paper, with its actual complex orbit, actual
affine-plane closed sets, actual line polynomials and actual generic point
over the rational function field. Exact formulas and the algebraic defining
equations of the two-piece decompositions are in affine_pieces,
marked_hyperplane_eq and inverse_hyperplane_eq. -/
theorem square_return_counterexample :
    Function.Bijective (@F ℂ _) ∧
    (∀ n, (iter ((0,0):ℂ × ℂ) n).1=0 ↔ ∃ m : ℕ, n=m*m) ∧
    ¬finiteAP (fun n => (iter ((0,0):ℂ × ℂ) n).1=0) ∧
    (∀ E : Set (BPoly ℂ), (∀ n, iter ((0,0):ℂ × ℂ) n ∈ commonZeros E) →
      commonZeros E=Set.univ) ∧
    (∀ p : Polynomial ℂ, (∀ n, (iter ((0,0):ℂ × ℂ) n).1=0 →
      p.eval (iter ((0,0):ℂ × ℂ) n).2=0) → p=0) ∧
    (∀ n : ℕ, (iter ((0,algebraMap (Polynomial ℂ) (RatFunc ℂ) X):RatFunc ℂ × RatFunc ℂ)
      (n+1)).1≠0) :=
  ⟨F_bijective,exact_complex_returns,not_finite_progressions,closed_containing_orbit,
    fun p hp => marked_line_dense p hp,generic_nonreturn⟩

end PiecewiseReturns.Geometry
