import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic

noncomputable section
namespace Klamkin
open MvPolynomial
abbrev Ternary (K : Type*) [CommSemiring K] := MvPolynomial (Fin 3) K

def symForm {A : Type*} [CommRing A] (s p q : A) : A :=
  2*s^6-14*s^4*p+7*s^3*q+28*s^2*p^2-14*s*p*q-14*p^3-14*q^2

def sextic {A : Type*} [CommRing A] (x y z : A) := symForm (x+y+z) (x*y+y*z+z*x) (x*y*z)
def form (K : Type*) [Field K] : Ternary K := sextic (X 0) (X 1) (X 2)
theorem original_identity {A : Type*} [CommRing A] (x y z : A) :
    (x+y+z)*sextic x y z = 2*(x^7+y^7+z^7)-7*x*y*z*(x^4+y^4+z^4) := by
  unfold sextic symForm
  ring
variable {K : Type*} [Field K]
def line : Ternary K →ₐ[K] Polynomial K :=
  aeval ![Polynomial.X,0,1]

theorem xysum (s : Fin 3 →₀ ℕ) : (s.sum fun _ e => e) = s 0+s 1+s 2 := by
  rw [s.sum_fintype _ (fun _ => rfl), Fin.sum_univ_three]
theorem line_mono (s : Fin 3 →₀ ℕ) (a : K) :
    line (monomial s a) = if s 1 = 0 then Polynomial.C a*Polynomial.X^(s 0) else 0 := by
  rw [line, aeval_monomial, s.prod_fintype _ (fun _ => pow_zero _), Fin.prod_univ_three]
  by_cases h : s 1 = 0 <;> simp [h, zero_pow]

theorem line_bound (P : Ternary K) : (line P).natDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  rw [line_mono]
  split
  · have h := le_totalDegree hs
    rw [xysum] at h
    exact (Polynomial.natDegree_C_mul_X_pow_le ..).trans (by omega)
  · simp

theorem deriv_bound (k : Fin 3) (P : Ternary K) :
    (pderiv k P).totalDegree ≤ P.totalDegree-1 := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  have h := le_totalDegree hs
  rw [xysum] at h
  rw [pderiv_monomial]
  by_cases h0 : s k = 0
  · simp [h0]
  · apply (totalDegree_monomial_le ..).trans
    change (s - Finsupp.single k 1).sum (fun _ e => e) ≤ _
    rw [xysum]
    fin_cases k <;> simp_all [Finsupp.single_apply] <;> omega

theorem line_dx (A : Ternary K) :
    line (pderiv 0 A) = (line A).derivative := by
  classical
  induction A using MvPolynomial.induction_on with
  | C a => simp [pderiv_C, line]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    dsimp only [line] at hp
    fin_cases i <;> simp [pderiv_mul, hp, line, Polynomial.derivative_mul, Pi.single_apply] ; ring

theorem deriv_xy (A : Ternary K) :
    pderiv 1 (pderiv 0 A) = pderiv 0 (pderiv 1 A) := by
  classical
  induction A using MvPolynomial.induction_on with
  | C a => simp [pderiv_C]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp =>
    fin_cases i <;> simp [pderiv_mul, hp, Pi.single_apply] <;> ring

def Lp (P : Ternary K) : Ternary K := form K*pderiv 1 P - pderiv 1 (form K)*P
def Lq (Q : Ternary K) : Ternary K := pderiv 0 (form K)*Q - form K*pderiv 0 Q

theorem closed_form {A B : Ternary K} (h : form K = A*B) :
    Lp (B*pderiv 0 A) + Lq (B*pderiv 1 A) = 0 := by
  simp only [Lp,Lq,h,pderiv_mul,deriv_xy]
  ring

theorem Lp_sum {ι} {t : Finset ι} {p : ι → Ternary K} : Lp (t.sum p) = ∑ s ∈ t, Lp (p s) := by
  simp [Lp,map_sum,Finset.mul_sum,Finset.sum_sub_distrib]
theorem Lq_sum {ι} {t : Finset ι} {p : ι → Ternary K} : Lq (t.sum p) = ∑ s ∈ t, Lq (p s) := by
  simp [Lq,map_sum,Finset.mul_sum,Finset.sum_sub_distrib]
end Klamkin
