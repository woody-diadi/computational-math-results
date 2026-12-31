import Revival.LowRings

noncomputable section
open Complex
open scoped ComplexConjugate
namespace Revival

/-- Unordered list of the three momentum traces, with multiplicities. -/
def triple (x y z : ℂ) : Multiset ℂ := {x} + {y} + {z}

def golden : ℂ := (((1 + Real.sqrt 5) / 2 : ℝ) : ℂ)

private lemma golden_sq : golden^2 = golden+1 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have e : ((1 + Real.sqrt 5)/2)^2 = (1 + Real.sqrt 5)/2+1 := by nlinarith
  unfold golden
  exact_mod_cast e

private lemma pair_from_coeffs {y z b c : ℂ} (hs : y+z=b+c) (hp : y*z=b*c) :
    (y=b ∧ z=c) ∨ (y=c ∧ z=b) := by
  have h : (y-b)*(y-c)=0 := by linear_combination y*hs - hp
  rcases mul_eq_zero.mp h with h|h
  · left; exact ⟨sub_eq_zero.mp h,by linear_combination hs-h⟩
  · right; exact ⟨sub_eq_zero.mp h,by linear_combination hs-h⟩

private lemma triple_from_coeffs {x y z a b c : ℂ} (hs : x+y+z=a+b+c)
    (hq : x*y+x*z+y*z=a*b+a*c+b*c) (hv : x*y*z=a*b*c) :
    triple x y z = triple a b c := by
  have h : (x-a)*(x-b)*(x-c)=0 := by linear_combination x^2*hs-x*hq+hv
  rcases mul_eq_zero.mp h with h|h
  · rcases mul_eq_zero.mp h with h|h
    · have he := sub_eq_zero.mp h; subst x
      obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩ := pair_from_coeffs (b:=b) (c:=c)
        (by linear_combination hs : y+z=b+c) (by linear_combination hq-a*hs)
      · rfl
      · simp only [triple,add_assoc,add_left_comm,add_comm]
    · have he := sub_eq_zero.mp h; subst x
      obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩ := pair_from_coeffs (b:=a) (c:=c)
        (by linear_combination hs : y+z=a+c) (by linear_combination hq-b*hs)
      all_goals simp only [triple,add_assoc,add_left_comm,add_comm]
  · have he := sub_eq_zero.mp h; subst x
    obtain ⟨rfl,rfl⟩|⟨rfl,rfl⟩ := pair_from_coeffs (b:=a) (c:=b)
      (by linear_combination hs : y+z=a+b) (by linear_combination hq-c*hs)
    all_goals simp only [triple,add_assoc,add_left_comm,add_comm]

private lemma data_of_triple {x y z a b c : ℂ} (h : triple x y z=triple a b c) :
    x*y*z=a*b*c ∧ x^2+y^2+z^2=a^2+b^2+c^2 := by
  constructor
  · simpa [triple,mul_assoc] using congrArg Multiset.prod h
  · simpa [triple,add_assoc] using congrArg (fun t : Multiset ℂ => (t.map (fun k => k^2)).sum) h

def listedThree (x y z : ℂ) : Prop :=
  (∃ t, TracePair t ∧ triple x y z = triple 0 t (-t)) ∨
    triple x y z = triple 1 (golden-1) (-golden) ∨
    triple x y z = triple (-1) (1-golden) golden

private lemma zero_list {x y z : ℂ} (hs : x+y+z=0) :
    zeroFamily x y z ↔ ∃ t, TracePair t ∧ triple x y z=triple 0 t (-t) := by
  constructor
  · rintro (⟨hx,ht⟩|⟨hy,ht⟩|⟨hz,ht⟩)
    · subst x; have he : z = -y := by linear_combination hs
      exact ⟨y,ht,by rw [he]⟩
    · subst y; have he : x = -z := by linear_combination hs
      exact ⟨z,ht,by rw [he]; simp only [triple,add_assoc,add_left_comm,add_comm]⟩
    · subst z; have he : y = -x := by linear_combination hs
      exact ⟨x,ht,by rw [he]; simp only [triple,add_assoc,add_left_comm,add_comm]⟩
  · rintro ⟨t,ht,e⟩
    have member (s : ℂ) (hh : s ∈ triple x y z) : TracePair s := by
      rw [e] at hh
      simp [triple] at hh
      rcases hh with rfl|rfl|rfl
      · exact trace_zero
      · exact ht
      · exact trace_neg ht
    have h := (data_of_triple e).1
    simp only [zero_mul] at h
    rcases mul_eq_zero.mp h with hp|hp
    · rcases mul_eq_zero.mp hp with h|h
      · exact Or.inl ⟨h,member y (by simp [triple])⟩
      · exact Or.inr (Or.inl ⟨h,member z (by simp [triple])⟩)
    · exact Or.inr (Or.inr ⟨hp,member x (by simp [triple])⟩)

private lemma golden_list {x y z : ℂ} (hs : x+y+z=0) :
    (x^2+x*y+y^2=2 ∧ (x*y*z=1 ∨ x*y*z= -1)) ↔
    triple x y z = triple 1 (golden-1) (-golden) ∨
      triple x y z = triple (-1) (1-golden) golden := by
  have hp := golden_sq
  constructor
  · rintro ⟨hq,h|h⟩
    · right; apply triple_from_coeffs
      · linear_combination hs
      · linear_combination (x+y)*hs - hq + hp
      · linear_combination h - hp
    · left; apply triple_from_coeffs
      · linear_combination hs
      · linear_combination (x+y)*hs - hq + hp
      · linear_combination h + hp
  · rintro (e|e)
    · obtain ⟨hv,hq⟩ := data_of_triple e
      exact ⟨by linear_combination (hq+(x+y-z)*hs)/2 + hp,Or.inr (by linear_combination hv-hp)⟩
    · obtain ⟨hv,hq⟩ := data_of_triple e
      exact ⟨by linear_combination (hq+(x+y-z)*hs)/2 + hp,Or.inl (by linear_combination hv+hp)⟩

/-- Literal radical and permutation form of the three-site parameter table. -/
theorem three_explicit {a u : ℂ} (hc : coinOK a u) (hm : mixing a) :
    Periodic 3 a u ↔ listedThree (mode a 3 0) (mode a 3 1) (mode a 3 2) := by
  have hs := sum_three_modes a
  have hq := quadratic_three_modes a
  have bias : normSq a=2/3 ↔
      (mode a 3 0)^2+(mode a 3 0)*(mode a 3 1)+(mode a 3 1)^2=2 := by
    rw [hq]
    constructor
    · intro h; rw [h]; norm_num
    · intro h
      have e : 3*normSq a=(2:ℝ) := by exact_mod_cast h
      linarith
  change Periodic 3 a u ↔ _ ∨ _ ∨ _
  have base := three_iff hc hm
  dsimp only at base
  rw [base]
  rw [zero_list hs,bias,golden_list hs]

private lemma pure_modes {a d : ℂ} (ha : mixing a) (hd : d≠0) :
    a*d+conj a*d⁻¹=0 ↔
    a*d=I*(Real.sqrt (normSq a) : ℝ) ∨ a*d= -(I*(Real.sqrt (normSq a) : ℝ)) := by
  have hpos := ha.1
  have an : a ≠ 0 := by rintro rfl; simp at hpos
  have r2 : ((Real.sqrt (normSq a) : ℝ) : ℂ)^2 = a*conj a := by
    rw [Complex.mul_conj,← Complex.ofReal_pow,Real.sq_sqrt hpos.le]
  rw [← sq_eq_sq_iff_eq_or_eq_neg,mul_pow I _ 2,I_sq,r2]
  constructor
  · intro h
    field_simp [hd] at h
    linear_combination a*h
  · intro h
    field_simp [hd]
    have e : a*(a*d*d+conj a)=0 := by linear_combination h
    linear_combination (mul_eq_zero.mp e).resolve_left an

/-- For even length, a zero trace means exactly that the normalized diagonal
phase is a rotation of an nth root by a quarter-turn. -/
private lemma even_phase {n : ℕ} (hn : 0<n) (he : Even n) (ha : mixing a) :
    (∃ d : ℂ, d^n=1 ∧ a*d+conj a*d⁻¹=0) ↔
    (a/(I*(Real.sqrt (normSq a) : ℝ)))^n=1 := by
  let v : ℂ := I*(Real.sqrt (normSq a) : ℝ)
  have pos := ha.1
  have vne : v≠0 := mul_ne_zero I_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr pos).ne')
  have an : a ≠ 0 := by rintro rfl; simp at pos
  change _ ↔ (a/v)^n=1
  rw [div_pow,div_eq_one_iff_eq (pow_ne_zero n vne)]
  constructor
  · rintro ⟨d,hd,h⟩
    have dn := tors_ne_zero (show Tors d from ⟨n,hn,hd⟩)
    have e : a*d=v ∨ a*d= -v := (pure_modes ha dn).mp h
    have p : (a*d)^n=v^n := by rcases e with e|e <;> simp [e,he.neg_pow]
    simpa [mul_pow,hd] using p
  · intro h
    refine ⟨v/a,by rw [div_pow,h,div_self (pow_ne_zero _ vne)],?_⟩
    apply (pure_modes ha (div_ne_zero vne an)).mpr
    left; change a*(v/a)=v; field_simp

/-- An explicit root-of-unity phase test, with no existential momentum. -/
theorem upper_explicit {n : ℕ} (hn : n=5 ∨ n=8 ∨ n=10) {a u : ℂ}
    (hc : coinOK a u) (hm : mixing a) :
    let v := a/(I*(Real.sqrt (normSq a) : ℝ))
    Periodic n a u ↔
      (n=8 ∧ normSq a=1/2 ∧ v^8=1) ∨
      (n≠8 ∧ 5*normSq a*(1-normSq a)=1 ∧ v^10=1) := by
  have eight := high_phase_iff (n:=8) (Or.inr (Or.inl rfl)) hc hm
  have ten := high_phase_iff (n:=10) (Or.inr (Or.inr rfl)) hc hm
  rw [even_phase (by decide : 0<8) (by decide) hm] at eight
  rw [even_phase (by decide : 0<10) (by decide) hm] at ten
  rcases hn with rfl|rfl|rfl
  · rw [← double_odd_iff (by decide : Odd 5)]
    simpa using ten
  · simpa using eight
  · simpa using ten

theorem diagonal_bias_roots (r : ℝ) :
    5*r*(1-r)=1 ↔ r=(5+Real.sqrt 5)/10 ∨ r=(5-Real.sqrt 5)/10 := by
  have hh := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  constructor
  · intro h
    have e : (r-(5+Real.sqrt 5)/10)*(r-(5-Real.sqrt 5)/10)=0 := by
      linear_combination -h/5-hh/100
    exact (mul_eq_zero.mp e).imp sub_eq_zero.mp sub_eq_zero.mp
  · rintro (rfl|rfl) <;> nlinarith

/-- The radical biases and phase groups in the final two rows of the table. -/
theorem upper_table {n : ℕ} (hn : n=5 ∨ n=8 ∨ n=10) {a u : ℂ}
    (hc : coinOK a u) (hm : mixing a) :
    let R : ℂ := (Real.sqrt (normSq a) : ℝ)
    Periodic n a u ↔
      (n=8 ∧ normSq a=1/2 ∧ (a/R)^8=1) ∨
      (n≠8 ∧ (normSq a=(5+Real.sqrt 5)/10 ∨ normSq a=(5-Real.sqrt 5)/10) ∧
        (a/(I*R))^10=1) := by
  have h := upper_explicit hn hc hm
  dsimp only at h ⊢
  have hi : I^8=1 := by rw [show 8=2*4 by decide,pow_mul,I_sq]; norm_num
  have e : (a/(I*(Real.sqrt (normSq a):ℝ)))^8 =
      (a/(Real.sqrt (normSq a):ℝ))^8 := by rw [div_pow,mul_pow,hi,one_mul,div_pow]
  rwa [e,diagonal_bias_roots] at h

/-- Inverse Fourier coefficient for the three ordered real modes. -/
theorem recover_three (a : ℂ) :
    3*a=mode a 3 0 + mode a 3 1*(root 3)^2 + mode a 3 2*root 3 := by
  let w := root 3
  have p : IsPrimitiveRoot w 3 := root_primitive 3 (by decide)
  have hw : w≠0 := p.isUnit (by decide) |>.ne_zero
  have h3 : w^3=1 := p.pow_eq_one
  have hg := p.geom_sum_eq_zero (by decide)
  change (∑ j ∈ Finset.range 3, w^j)=0 at hg
  norm_num [Finset.sum_range_succ] at hg
  have inv₁ : w⁻¹=w^2 := by field_simp; linear_combination -h3
  have inv₂ : (w^2)⁻¹=w := by field_simp; linear_combination -h3
  change 3*a=wave a (conj a) w 0 + wave a (conj a) w 1*w^2 + wave a (conj a) w 2*w
  simp only [wave,pow_zero,pow_one,inv_one,mul_one,inv₁,inv₂]
  linear_combination -(2*a+conj a*w)*h3-conj a*hg

end Revival
