import Revival.Descent

noncomputable section
open Finset Complex Polynomial
open scoped ComplexConjugate
namespace Revival

lemma conjugate_coefficients {a b z : ℂ} {m : ℕ} (h : Samples m a b z) (hm : 2≤m) :
    b=conj a := by
  have hz := tors_ne_zero (tors_phase h.primitive (by omega))
  obtain ⟨T,hT,he⟩ := tors_phase h.primitive (by omega)
  have hnorm := Complex.norm_eq_one_of_pow_eq_one he hT.ne'
  have hzc : conj z=z⁻¹ := by rw [Complex.inv_def,Complex.normSq_eq_norm_sq,hnorm]; simp
  have hreal j (hj : j<m) : conj (wave a b z j)=wave a b z j := by
    rw [← (real_trace (h.traces j hj)).1]; simp
  have h₀ := hreal 0 (by omega)
  have h₁ := hreal 1 (by omega)
  simp [wave] at h₀
  simp [wave,hzc] at h₁
  field_simp [hz] at h₁
  have hn : 1-z^2≠0 := sub_ne_zero.mpr (Ne.symm (h.primitive.ne_one (by omega)))
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (b-conj a)*(1-z^2)=0 by
    linear_combination -h₁ + z^2*h₀)).resolve_right hn

lemma product_bound {a b z : ℂ} {m : ℕ} (s : Samples m a b z) (hm : 2≤m) :
    ‖∏ j ∈ range m, wave a b z j‖ ≤ 2*‖a‖^m := by
  have h := X_pow_sub_C_eq_prod s.primitive (α := -a) (by omega : 0<m) (rfl : (-a)^m=(-a)^m)
  have hp := congrArg (Polynomial.eval b) h
  simp only [eval_sub,eval_pow,eval_X,eval_C,eval_prod,mul_neg,sub_neg_eq_add] at hp
  have hz := tors_ne_zero (tors_phase s.primitive (by omega))
  obtain ⟨t,ht,he⟩ := tors_phase s.primitive (by omega)
  have hzn := Complex.norm_eq_one_of_pow_eq_one he ht.ne'
  have fac j : z^j * wave a b z j = b+(z^2)^j*a := by
    rw [wave,pow_right_comm z 2 j]; field_simp; ring
  have comb : (∏ j ∈ range m, z^j)*(∏ j ∈ range m, wave a b z j)=b^m-(-a)^m := by
    rw [← prod_mul_distrib]; simpa only [fac] using hp.symm
  have zn : ‖∏ j ∈ range m, z^j‖=1 := by simp [norm_prod,hzn]
  have eq := congrArg (fun x : ℂ => ‖x‖) comb
  dsimp only at eq
  rw [norm_mul,zn,one_mul] at eq
  rw [eq]
  calc
    _ ≤ ‖b^m‖+‖(-a)^m‖ := norm_sub_le .. 
    _ = _ := by rw [conjugate_coefficients s hm]; simp [two_mul]

/-- At orders four and five a zero Fourier trace is forced for every
nondegenerate revival, including initially unrestricted complex phases. -/
theorem zero_sample {m : ℕ} {a b z : ℂ} (s : Samples m a b z) (hm : m=4 ∨ m=5)
    {r : ℝ} (hab : a*b=(r:ℂ)) (hr : 0<r) (hr' : r<1) :
    ∃ j<m, wave a b z j=0 := by
  classical
  have cls := sample_classification s hab hr hr'
  have he : (m:ℂ)*(a*b)*(1-a*b)=1 := by
    rw [hab]
    rcases hm with rfl|rfl
    · rw [cls.2.1 rfl]; norm_num
    · exact_mod_cast cls.2.2 rfl
  obtain ⟨K,hfin,ha,hb,hz,sk⟩ := number_field_model s (by omega)
  letI : FiniteDimensional ℚ K := hfin
  letI : NumberField K := {}
  let A : K := ⟨a,ha⟩
  let B : K := ⟨b,hb⟩
  let Z : K := ⟨z,hz⟩
  have heK : (m:K)*(A*B)*(1-A*B)=1 := Subtype.ext he
  have hi : IsIntegral ℤ (∏ j ∈ range m, wave A B Z j) :=
    IsIntegral.prod _ (fun j hj => trace_integral (sk.traces j (mem_range.mp hj)))
  have zero : (∏ j ∈ range m, wave A B Z j)=0 := by
    apply small_integer hi
    intro f
    let h := samples_map sk f
    have pb := product_bound h (by omega)
    have hb' := conjugate_coefficients h (by omega)
    have eqq := congrArg f heK
    simp only [map_mul,map_sub,map_one,map_natCast] at eqq
    rw [hb',Complex.mul_conj,Complex.normSq_eq_norm_sq] at eqq
    have eqR : (m:ℝ)*‖f A‖^2*(1-‖f A‖^2)=1 := by exact_mod_cast eqq
    have nm := norm_nonneg (f A)
    have small : 2*‖f A‖^m < 1 := by
      rcases hm with rfl|rfl
      · norm_num at eqR
        have hv : ‖f A‖^2=1/2 := by nlinarith [sq_nonneg (‖f A‖^2-1/2)]
        rw [show ‖f A‖^4=(‖f A‖^2)^2 by ring,hv]; norm_num
      · norm_num at eqR
        have hv : ‖f A‖^2 < 3/4 := by
          by_contra! hh
          nlinarith [mul_nonneg (by linarith : 0≤‖f A‖^2-3/4) (by linarith : 0≤‖f A‖^2-1/4)]
        have hh := pow_le_pow_left₀ (sq_nonneg ‖f A‖) hv.le 5
        nlinarith only [hh, sq_nonneg (2*‖f A‖^5-1), pow_nonneg nm 5]
    rw [map_prod]
    simpa only [wave,map_add,map_mul,map_pow,map_inv₀] using lt_of_le_of_lt pb small
  obtain ⟨j,hj,hv⟩ := prod_eq_zero_iff.mp zero
  exact ⟨j,mem_range.mp hj,congrArg Subtype.val hv⟩

end Revival
