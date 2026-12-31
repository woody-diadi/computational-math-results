import Horizontal
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.RatFunc.Basic

/-! Complex geometry of the square-return example; no assumption of density
or nonreturn. A bivariate polynomial is written as a polynomial in x over
K[y]. Zariski density in affine space is expressed by a zero vanishing ideal.
The generic point of the marked line is evaluated over the actual rational
function field K(t). -/

noncomputable section
open Polynomial
open scoped Polynomial

namespace PiecewiseReturns.Geometry

def reflP {R : Type*} [CommRing R] (p : R × R) : R × R := by
  classical exact if p.1 = 0 then (0, -p.2) else p

def shearP {R : Type*} [CommRing R] (p : R × R) : R × R := (p.1+p.2,p.2+1)
def unShearP {R : Type*} [CommRing R] (p : R × R) : R × R := (p.1-(p.2-1),p.2-1)

def F {R : Type*} [CommRing R] (p : R × R) : R × R := shearP (reflP p)
def backP {R : Type*} [CommRing R] (p : R × R) : R × R := reflP (unShearP p)

theorem reflP_involutive {R : Type*} [CommRing R] (p : R × R) :
    reflP (reflP p)=p := by
  rcases p with ⟨x,y⟩
  by_cases h : x=0
  · subst x; simp [reflP]
  · simp [reflP,h]

theorem F_bijective {R : Type*} [CommRing R] :
    Function.Bijective (@F R _) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨backP,?_,?_⟩
  · intro p
    simpa [backP,F,unShearP,shearP] using reflP_involutive p
  · intro p
    simp [F,backP,reflP_involutive,shearP,unShearP]

theorem affine_pieces {R : Type*} [CommRing R] (x y : R) :
    (x=0 → F (x,y)=(-y,1-y)) ∧
    (x≠0 → F (x,y)=(x+y,y+1)) ∧
    (x=y-1 → backP (x,y)=(0,1-y)) ∧
    (x≠y-1 → backP (x,y)=(x-(y-1),y-1)) := by
  constructor
  · rintro rfl; simp [F,shearP,reflP,sub_eq_add_neg,add_comm]
  constructor
  · intro h; simp [F,shearP,reflP,h]
  constructor
  · rintro rfl; simp [backP,reflP,unShearP,sub_eq_add_neg,add_comm]
  · intro h; simp [backP,reflP,unShearP,sub_ne_zero.mpr h]

def iter {R : Type*} [CommRing R] (p : R × R) : ℕ → R × R
  | 0 => p
  | n+1 => F (iter p n)

def project {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (p : R × R) :
    S × S := (f p.1,f p.2)

theorem project_F {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (p : R × R) :
    project f (F p)=F (project f p) := by
  rcases p with ⟨x,y⟩
  by_cases hx : x=0
  · subst x; simp [F,project,shearP,reflP]
  · have hy : f x ≠ 0 := fun h => hx (hf (h.trans f.map_zero.symm))
    simp [F,project,shearP,reflP,hx,hy]

theorem project_iter {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Injective f) (p : R × R) (n : ℕ) :
    project f (iter p n) = iter (project f p) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter,project_F f hf,ih,iter]

theorem integer_iter (n : ℕ) : iter ((0,0):ℤ×ℤ) n = orbit n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iter,ih,orbit]
    rcases orbit n with ⟨x,y⟩
    by_cases h : x=0 <;> simp [step,F,shear,shearP,reflect,reflP,h]

theorem iter_from_lattice {K : Type*} [CommRing K] [CharZero K] (n : ℕ) :
    iter ((0,0):K×K) n=(((orbit n).1:K),((orbit n).2:K)) := by
  have e := project_iter (Int.castRingHom K) (Int.cast_injective (α:=K)) ((0,0):ℤ×ℤ) n
  rw [integer_iter] at e
  simpa [project] using e.symm

theorem exact_complex_returns (n : ℕ) :
    (iter ((0,0):ℂ × ℂ) n).1=0 ↔ ∃ m : ℕ, n=m*m := by
  rw [iter_from_lattice]
  simpa [hit] using hit_iff_square n

theorem not_finite_progressions :
    ¬ finiteAP (fun n => (iter ((0,0):ℂ × ℂ) n).1=0) := by
  have e : (fun n => (iter ((0,0):ℂ × ℂ) n).1=0) = hit := by
    funext n; apply propext
    exact (exact_complex_returns n).trans (hit_iff_square n).symm
  rw [e]
  exact squares_not_finiteAP

abbrev BPoly (K : Type*) [CommRing K] := Polynomial (Polynomial K)
def value {K : Type*} [CommRing K] (p : BPoly K) (a : K×K) : K :=
  (p.map (evalRingHom a.2)).eval a.1

private theorem vanishes_injection {K : Type*} [CommRing K] [IsDomain K] (p : Polynomial K)
    (f : ℕ → K) (hf : Function.Injective f) (hz : ∀ n, p.eval (f n) = 0) : p = 0 := by
  apply p.eq_zero_of_infinite_isRoot
  apply (Set.infinite_range_of_injective hf).mono
  rintro _ ⟨n,rfl⟩
  exact hz n

/-- Density in affine two-space, for any characteristic-zero domain; in
particular, for the complex numbers. The inputs are the actual iterates and
the usual bivariate polynomial ring, with no density premise. -/
theorem vanished_polynomial {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (p : BPoly K) (hp : ∀ n, value p (iter ((0,0):K×K) n)=0) : p=0 := by
  have horizontal (h : ℕ) : p.map (evalRingHom (h : K))=0 := by
    let f : ℕ → K := fun i => ((orbit (sliceTime h i)).1:K)
    apply vanishes_injection _ f
    · intro i j e
      exact slice_injective h i j ((Int.cast_injective (α:=K)) e)
    · intro i
      have e := hp (sliceTime h i)
      rw [iter_from_lattice] at e
      simpa [value, f, (slice_coords h i).2] using e
  ext k
  have coeffzero : p.coeff k=0 := by
    apply vanishes_injection _ (fun h : ℕ => (h : K)) (Nat.cast_injective (R:=K))
    intro h
    have e := congrArg (fun q : Polynomial K => q.coeff k) (horizontal h)
    simpa using e
  simp [coeffzero]

/-- A polynomial on the marked line vanishing on its orbit intersections is
zero as a polynomial on the line. -/
theorem marked_line_dense {K : Type*} [CommRing K] [IsDomain K] [CharZero K]
    (p : Polynomial K)
    (hp : ∀ n, (iter ((0,0):K×K) n).1=0 → p.eval (iter ((0,0):K×K) n).2=0) : p=0 := by
  apply vanishes_injection _ (fun h : ℕ => (h : K)) (Nat.cast_injective (R:=K))
  intro h
  have e := hp (h*h)
  rw [iter_from_lattice,orbit_square] at e
  simpa using e

private theorem generic_coeff {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    ((iter ((0,X):(Polynomial K)×(Polynomial K)) (n+1)).1).coeff 1=-(n+1:K) ∧
    ((iter ((0,X):(Polynomial K)×(Polynomial K)) (n+1)).2).coeff 1=(-1:K) := by
  induction n with
  | zero => simp [iter,F,shearP,reflP,Polynomial.coeff_one]
  | succ n ih =>
    obtain ⟨hx,hy⟩ := ih
    have nz : (iter ((0,X):(Polynomial K)×(Polynomial K)) (n+1)).1≠0 := by
      intro h
      rw [h,Polynomial.coeff_zero] at hx
      have nn : (n+1:K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      exact (neg_ne_zero.mpr nn) hx.symm
    rw [iter]
    simp [F,shearP,reflP,nz,hx,hy,sub_eq_add_neg,add_assoc,add_comm,Polynomial.coeff_one]

/-- No positive iterate takes the generic point of the complex line back to
the line. Coordinates are in the function field, not in a truncated ring. -/
theorem generic_nonreturn (n : ℕ) :
    (iter ((0,algebraMap (Polynomial ℂ) (RatFunc ℂ) X) : RatFunc ℂ × RatFunc ℂ)
      (n+1)).1 ≠ 0 := by
  let f := algebraMap (Polynomial ℂ) (RatFunc ℂ)
  have hf := RatFunc.algebraMap_injective ℂ
  have e := project_iter f hf ((0,X):(Polynomial ℂ)×(Polynomial ℂ)) (n+1)
  have ne : (iter ((0,X):(Polynomial ℂ)×(Polynomial ℂ)) (n+1)).1≠0 := by
    intro h
    have he := (generic_coeff (K:=ℂ) n).1
    rw [h,Polynomial.coeff_zero] at he
    have nn : (n+1:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    exact (neg_ne_zero.mpr nn) he.symm
  have hn : (project f (iter ((0,X):(Polynomial ℂ)×(Polynomial ℂ)) (n+1))).1 ≠ 0 :=
    fun h => ne (hf (h.trans f.map_zero.symm))
  rw [e] at hn
  simpa [project,f] using hn

end PiecewiseReturns.Geometry
