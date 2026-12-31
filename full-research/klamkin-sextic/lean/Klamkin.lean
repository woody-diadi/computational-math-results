import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Klamkin.Moments
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Degree.Units

/-! Answer to M. S. Klamkin's Crux Mathematicorum problem 2014(b).
The theorem is uniform in the coefficient field of characteristic zero. -/

noncomputable section
namespace Klamkin
open MvPolynomial
variable {K : Type*} [Field K]

theorem total_mul {A B : Ternary K} (hA : A ≠ 0) (hB : B ≠ 0) :
    (A*B).totalDegree = A.totalDegree + B.totalDegree := by
  rw [← degree_degLexDegree, MonomialOrder.degree_mul (m := MonomialOrder.degLex) hA hB, Finsupp.degree_add,
    degree_degLexDegree, degree_degLexDegree]

def H (K : Type*) [Field K] : Polynomial K :=
  let X := Polynomial.X (R := K)
  Polynomial.C 2*(X^6-X^5+X^4-X^3+X^2-X+1)

def DH (K : Type*) [Field K] : Polynomial K :=
  let X := Polynomial.X (R := K)
  Polynomial.C 12*X^5 - Polynomial.C 10*X^4 + Polynomial.C 8*X^3 -
    Polynomial.C 6*X^2 + Polynomial.C 4*X - Polynomial.C 2

theorem line_form : line (form K) = H K := by
  simp [line, form, H, sextic, symForm, map_ofNat]
  ring

theorem Hd : (H K).derivative = DH K := by
  simp [H, DH, Polynomial.derivative_mul, Polynomial.derivative_pow, map_ofNat]
  ring

theorem homogeneous_form : (form K).IsHomogeneous 6 := by
  let x : Ternary K := X 0
  let y : Ternary K := X 1
  let z : Ternary K := X 2
  have hx := isHomogeneous_X K (0 : Fin 3)
  have hy := isHomogeneous_X K (1 : Fin 3)
  have hz := isHomogeneous_X K (2 : Fin 3)
  have hs : (x+y+z).IsHomogeneous 1 := (hx.add hy).add hz
  have hp : (x*y+y*z+z*x).IsHomogeneous 2 := ((hx.mul hy).add (hy.mul hz)).add (hz.mul hx)
  have hq : (x*y*z).IsHomogeneous 3 := (hx.mul hy).mul hz
  unfold form sextic symForm
  simpa only [map_ofNat, mul_assoc] using
    (((((((hs.pow 6).C_mul (2:K)).sub (((hs.pow 4).mul hp).C_mul 14)).add
      (((hs.pow 3).mul hq).C_mul 7)).add (((hs.pow 2).mul (hp.pow 2)).C_mul 28)).sub
      (((hs.mul hp).mul hq).C_mul 14)).sub ((hp.pow 3).C_mul 14)).sub ((hq.pow 2).C_mul 14)

theorem Hdegree [CharZero K] : (H K).natDegree = 6 := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · rw [← line_form]
    exact (line_bound _).trans homogeneous_form.totalDegree_le
  · norm_num [H, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X,
      Polynomial.coeff_one]

theorem Hne [CharZero K] : H K ≠ 0 := by
  intro h
  have q := Hdegree (K := K)
  simp [h] at q

theorem DHcoeff (k : Fin 5) : (DH K).coeff (index k) = -2 * (multiplier k : K) := by
  fin_cases k <;> norm_num [index, multiplier, Certificate.mult, DH, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]

theorem proportional [CharZero K] (P Q : Ternary K) (hP : P.totalDegree ≤ 5) (hQ : Q.totalDegree ≤ 5)
    (hPQ : Lp P + Lq Q = 0) :
    Polynomial.C (2:K)*line P = Polynomial.C (-(line P).coeff 0)*DH K := by
  ext n
  simp only [Polynomial.coeff_C_mul]
  rcases n with _ | n
  · norm_num [DH, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X]
    ring
  · by_cases h : n < 5
    · let k : Fin 5 := ⟨n,h⟩
      change 2*(line P).coeff (index k) = _*(DH K).coeff (index k)
      rw [relation P Q hP hQ hPQ k, DHcoeff]
      ring
    · have h1 := (line_bound P).trans hP
      have h2 : (DH K).natDegree ≤ 5 := by
        simpa only [Hd, Hdegree] using (Polynomial.natDegree_derivative_le (H K))
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (line P).natDegree < n+1),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (DH K).natDegree < n+1)]
      simp

theorem bezout :
    (6*Polynomial.X + 7)*H K - (Polynomial.X^2+Polynomial.X)*DH K = Polynomial.C (14:K) := by
  simp [H,DH,map_ofNat]
  ring

theorem unit_of_degree_zero {A : Ternary K} (hA : A ≠ 0) (h : A.totalDegree = 0) : IsUnit A := by
  have ha := totalDegree_eq_zero_iff_eq_C.mp h
  have hc : coeff 0 A ≠ 0 := fun hc => hA (by simpa [hc] using ha)
  rw [ha]
  exact (isUnit_iff_ne_zero.mpr hc).map (C : K →+* Ternary K)

/-- The remaining sextic is irreducible over every field of characteristic zero. -/
theorem irreducible_sextic (K : Type*) [Field K] [CharZero K] : Irreducible (form K) := by
  have hH := Hne (K := K)
  have hg : form K ≠ 0 := fun h => hH (by rw [← line_form, h, map_zero])
  have dg := (homogeneous_form (K := K)).totalDegree hg
  constructor
  · intro h
    have hu := Polynomial.natDegree_eq_zero_of_isUnit (h.map line.toRingHom)
    change (line (form K)).natDegree = 0 at hu
    rw [line_form, Hdegree] at hu
    contradiction
  intro A B hf
  have hA : A ≠ 0 := fun h => hg (by simp [hf,h])
  have hB : B ≠ 0 := fun h => hg (by simp [hf,h])
  have hab : H K = line A * line B := by rw [← line_form, hf, map_mul]
  have ha : line A ≠ 0 := fun h => hH (by simp [hab,h])
  have hb : line B ≠ 0 := fun h => hH (by simp [hab,h])
  have ds := total_mul hA hB
  rw [← hf, dg] at ds
  have dl := Polynomial.natDegree_mul ha hb
  rw [← hab, Hdegree] at dl
  have la := line_bound A
  have lb := line_bound B
  have da : A.totalDegree = (line A).natDegree := by omega
  have db : B.totalDegree = (line B).natDegree := by omega
  by_cases hz : A.totalDegree = 0
  · exact Or.inl (unit_of_degree_zero hA hz)
  have bound (i : Fin 3) : (B*pderiv i A).totalDegree ≤ 5 := by
    have hd := deriv_bound i A
    have hp := totalDegree_mul B (pderiv i A)
    omega
  let c := (line (B*pderiv 0 A)).coeff 0
  have hu := proportional _ _ (bound 0) (bound 1) (closed_form hf)
  change Polynomial.C (2:K) * line (B*pderiv 0 A) = Polynomial.C (-c)*DH K at hu
  rw [map_mul, line_dx] at hu
  by_cases hc : c = 0
  · left
    have hn : Polynomial.C (2:K) ≠ 0 := Polynomial.C_ne_zero.mpr (by norm_num)
    simp [hc, hn, hb] at hu
    exact unit_of_degree_zero hA (by rw [da, Polynomial.eq_C_of_derivative_eq_zero hu,
      Polynomial.natDegree_C])
  · right
    have hdiv : line B ∣ DH K := by
      use Polynomial.C (-(c⁻¹))*Polynomial.C 2*(line A).derivative
      calc
        DH K = (Polynomial.C (-(c⁻¹))*Polynomial.C (-c))*DH K := by
          rw [← map_mul]; simp [hc]
        _ = line B * (Polynomial.C (-(c⁻¹))*Polynomial.C 2*(line A).derivative) := by
          rw [mul_assoc, ← hu]
          ring
    have hd14 : line B ∣ Polynomial.C (14:K) := by
      rw [← bezout]
      have hbH : line B ∣ H K := hab ▸ dvd_mul_left _ _
      exact dvd_sub (dvd_mul_of_dvd_right hbH _) (dvd_mul_of_dvd_right hdiv _)
    have hbunit := isUnit_of_dvd_unit hd14
      ((isUnit_iff_ne_zero.mpr (by norm_num : (14:K) ≠ 0)).map Polynomial.C)
    exact unit_of_degree_zero hB (db.trans (Polynomial.natDegree_eq_zero_of_isUnit hbunit))

/-- The original seventh-degree expression and its irreducible quotient in one statement. -/
theorem problem2014b (K : Type*) [Field K] [CharZero K] :
    let x : Ternary K := X 0
    let y : Ternary K := X 1
    let z : Ternary K := X 2
    ∃ G : Ternary K,
      2 * (x^7 + y^7 + z^7) - 7*x*y*z*(x^4 + y^4 + z^4) = (x+y+z)*G ∧ Irreducible G :=
  ⟨form K, (original_identity (X 0) (X 1) (X 2)).symm, irreducible_sextic K⟩

#print axioms problem2014b
end Klamkin
