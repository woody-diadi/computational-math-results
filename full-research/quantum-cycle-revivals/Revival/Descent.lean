import Revival.Cyclotomic

noncomputable section
open Finset Complex
namespace Revival

/-- An algebraic model for unrestricted complex coefficients whenever the
Fourier lines are distinct. The field contains all chosen torsion witnesses. -/
theorem number_field_model {m : ℕ} {a b z : ℂ} (s : Samples m a b z) (hm : 2≤m) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
      ∃ (ha : a∈K) (hb : b∈K) (hz : z∈K), Samples m (⟨a,ha⟩:K) (⟨b,hb⟩:K) (⟨z,hz⟩:K) := by
  classical
  let u (j : Fin m) := (s.traces j j.isLt).choose
  have hu (j : Fin m) : Tors (u j) ∧ wave a b z j = u j+(u j)⁻¹ :=
    (s.traces j j.isLt).choose_spec
  let S : Finset ℂ := insert z (univ.image u)
  let K := IntermediateField.adjoin ℚ (↑S : Set ℂ)
  have htz := tors_phase s.primitive (by omega)
  haveI : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    intro x hx
    change x∈insert z (univ.image u) at hx
    rcases mem_insert.mp hx with rfl|hh
    · exact (tors_isIntegral htz).tower_top
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hh
      exact (tors_isIntegral (hu j).1).tower_top)
  letI : NumberField K := {}
  have hz : z∈K := IntermediateField.subset_adjoin ℚ _ (mem_insert_self ..)
  have hmu (j : Fin m) : u j ∈ K := IntermediateField.subset_adjoin ℚ _
    (mem_insert_of_mem (mem_image_of_mem u (mem_univ j)))
  have htrace (j : ℕ) (hj : j<m) : wave a b z j ∈ K := by
    rw [(hu ⟨j,hj⟩).2]
    exact K.add_mem (hmu _) (K.inv_mem (hmu _))
  have sum_mem : a+b∈K := by simpa [wave] using htrace 0 (by omega)
  have sig : 1-z^2≠0 := sub_ne_zero.mpr (Ne.symm (s.primitive.ne_one (by omega)))
  have ha : a ∈ K := by
    have eq : a=(a+b-z*wave a b z 1)/(1-z^2) := by
      rw [eq_div_iff sig]
      simp only [wave,pow_one]
      field_simp [tors_ne_zero htz]
      ring
    rw [eq]
    exact K.div_mem (K.sub_mem sum_mem (K.mul_mem hz (htrace 1 (by omega))))
      (K.sub_mem K.one_mem (K.pow_mem hz 2))
  have hb : b ∈ K := by simpa using K.sub_mem sum_mem ha
  let A : K := ⟨a,ha⟩
  let B : K := ⟨b,hb⟩
  let Z : K := ⟨z,hz⟩
  have sk : Samples m A B Z := by
    constructor
    · exact IsPrimitiveRoot.of_map_of_injective (f:=K.val.toMonoidHom) s.primitive K.val.injective
    · intro j hj
      let U : K := ⟨u ⟨j,hj⟩,hmu _⟩
      obtain ⟨⟨t,ht,he⟩,htr⟩ := hu ⟨j,hj⟩
      exact ⟨U,⟨t,ht,Subtype.ext he⟩,Subtype.ext htr⟩
  exact ⟨K,inferInstance,ha,hb,hz,sk⟩

/-- Descent from arbitrary complex coefficients. Only the sampled phases are
adjoined. The first two traces recover the two initially unrestricted numbers. -/
theorem sample_classification {m : ℕ} {a b z : ℂ} (s : Samples m a b z)
    {r : ℝ} (hab : a*b=(r:ℂ)) (hr : 0<r) (hr' : r<1) :
    m≤5 ∧ (m=4 → r=1/2) ∧ (m=5 → 5*r*(1-r)=1) := by
  classical
  by_cases hm : 4≤m
  · obtain ⟨K,hfin,ha,hb,hz,sk⟩ := number_field_model s (by omega)
    letI : FiniteDimensional ℚ K := hfin
    letI : NumberField K := {}
    let A : K := ⟨a,ha⟩
    let B : K := ⟨b,hb⟩
    have nz : A*B≠0 := by
      intro h
      have hh : a*b=0 := congrArg Subtype.val h
      rw [hab] at hh; exact (Complex.ofReal_ne_zero.mpr hr.ne') hh
    have no : A*B≠1 := by
      intro h
      have hh : a*b=1 := congrArg Subtype.val h
      rw [hab] at hh; exact hr'.ne (Complex.ofReal_injective (by simpa using hh))
    have bound : m≤5 := by
      by_cases h : m≤5
      · exact h
      · exfalso
        by_cases h6 : m=6
        · subst m; exact (six_field sk).elim nz no
        · exact (large_field sk (by omega)).elim nz no
    have get (hh : m=4 ∨ m=5) : (m:ℝ)*(r*(1-r)) = 1 := by
      have pp := small_field sk hh
      have cast (t : ℤ) (h : (m:K)*(A*B*(1-A*B))=(t:K)) :
          (m:ℝ)*(r*(1-r)) = (t:ℝ) := by
        have e : (m:ℂ)*(a*b*(1-a*b))=(t:ℂ) := congrArg Subtype.val h
        rw [hab] at e
        exact_mod_cast e
      have mp : 0<(m:ℝ) := by exact_mod_cast (by omega : 0<m)
      have pos : 0<(m:ℝ)*(r*(1-r)) := mul_pos mp (mul_pos hr (sub_pos.mpr hr'))
      rcases pp with h|h|h
      · have he : (m:ℝ)*(r*(1-r))=0 := by simpa only [Int.cast_zero] using cast 0 (by simpa only [Int.cast_zero] using h)
        exact (ne_of_gt pos he).elim
      · simpa using cast 1 (by simpa using h)
      · have he : (m:ℝ)*(r*(1-r))= -1 := by simpa only [Int.cast_neg,Int.cast_one] using cast (-1) (by simpa using h)
        linarith only [he,pos]
    refine ⟨bound,?_,?_⟩
    · intro h4
      have e := get (Or.inl h4)
      rw [h4] at e
      norm_num at e
      nlinarith [sq_nonneg (r-1/2)]
    · intro h5
      have e := get (Or.inr h5)
      rw [h5] at e
      norm_num at e
      linarith only [e]
  · exact ⟨by omega, by omega, by omega⟩

end Revival
