import Revival.Rigidity

noncomputable section
open Finset Complex NumberField
namespace Revival

private lemma fourth_root_sq {K : Type*} [Field K] [CharZero K] {w : K}
    (p : IsPrimitiveRoot w 4) : w^2 = -1 := by
  have h := p.pow_eq_one
  have hn := p.pow_ne_one_of_pos_of_lt (by decide : 0<2) (by decide)
  have hf : (w^2-1)*(w^2+1)=0 := by linear_combination h
  rcases mul_eq_zero.mp hf with h|h
  · exact (hn (sub_eq_zero.mp h)).elim
  · linear_combination h

private lemma sixth_unit {K : Type*} [Field K] [CharZero K] {w : K}
    (p : IsPrimitiveRoot w 6) : w*(1-w)=1 := by
  have hn := p.pow_ne_one_of_pos_of_lt (by decide : 0<3) (by decide)
  have h2 := p.pow_ne_one_of_pos_of_lt (by decide : 0<2) (by decide)
  have : (w^3-1)*(w^3+1)=0 := by linear_combination p.pow_eq_one
  have h3 := (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hn)
  have ht : (w+1)*(w^2-w+1)=0 := by linear_combination h3
  have hn1 : w+1≠0 := by
    intro h
    have : w = -1 := by linear_combination h
    exact h2 (by rw [this]; norm_num)
  have h := (mul_eq_zero.mp ht).resolve_left hn1
  linear_combination -h

theorem six_field {K : Type*} [Field K] [NumberField K] {a b z : K}
    (s : Samples 6 a b z) : a*b=0 ∨ a*b=1 := by
  let w := z^2
  let q := a*b*(1-a*b)
  have h := denominator_integral s (by decide) 1 (by decide)
  simp only [pow_one] at h
  have hw : IsIntegral ℤ w := ((tors_isIntegral (tors_phase s.primitive (by decide))).pow 2)
  have he : w*(1-w)=1 := sixth_unit s.primitive
  have hq : IsIntegral ℤ q := by
    convert h.mul (hw.pow 4) using 1
    change q = q*(1-w)^4*w^4
    rw [mul_assoc,← mul_pow,mul_comm (1-w) w,he]; simp
  have van : q=0 := by
    apply small_integer hq
    intro f
    obtain ⟨r,hr,h₁,h₂⟩ := bias_bounds (samples_map s f) (by decide)
    have hqf : f q=((r*(1-r):ℝ):ℂ) := by simp [q,hr]
    rw [hqf,Complex.norm_real,Real.norm_eq_abs]
    exact lt_of_le_of_lt (bias_product_bound h₁ h₂) (by norm_num)
  rcases mul_eq_zero.mp van with h|h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h).symm

/-- A small algebraic integer in the interval common to all embeddings.
The cubic serves as an integer polynomial with absolute value less than one. -/
lemma cubic_small (x : ℝ) (h : |x| ≤ 5/4) : |x*(x-1)*(x+1)| < 1 := by
  have h₁ := abs_le.mp h
  rcases le_or_gt |x| 1 with h2|h2
  · have hs : x^2 ≤ 1 := by
      rw [← sq_abs]; nlinarith [mul_nonneg (abs_nonneg x) (sub_nonneg.mpr h2)]
    have id : |x*(x-1)*(x+1)| = |x| * (1-x^2) := by
      rw [show x*(x-1)*(x+1) = -(x*(1-x^2)) by ring,abs_neg,abs_mul,
        abs_of_nonneg (sub_nonneg.mpr hs)]
    rw [id]
    by_cases hx : x=0
    · simp [hx]
    · have hp : 0<x^2 := sq_pos_of_ne_zero hx
      calc
        _ ≤ 1*(1-x^2) := mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hs)
        _ < 1 := by linarith
  · have hs : 1≤x^2 := by
      rw [← sq_abs]; nlinarith [sq_nonneg (|x|-1)]
    have hu : x^2≤(5/4:ℝ)^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) h 2
    rw [show x*(x-1)*(x+1)=x*(x^2-1) by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr hs)]
    calc
      _ ≤ (5/4)*((5/4:ℝ)^2-1) := mul_le_mul h (by linarith) (by linarith) (by norm_num)
      _ < 1 := by norm_num

private lemma filter_bias {K : Type*} [Field K] [NumberField K] {a b z : K} {m c : ℕ}
    (s : Samples m a b z) (hm : 4≤m) (hc : c≤5)
    (hi : IsIntegral ℤ ((c:K)*(a*b*(1-a*b)))) :
    (c:K)*(a*b*(1-a*b))=0 ∨ (c:K)*(a*b*(1-a*b))=1 ∨ (c:K)*(a*b*(1-a*b))= -1 := by
  let y := (c:K)*(a*b*(1-a*b))
  have zero : y*(y-1)*(y+1)=0 := by
    apply small_integer ((hi.mul (hi.sub isIntegral_one)).mul (hi.add isIntegral_one))
    intro f
    obtain ⟨r,hr,h₁,h₂⟩ := bias_bounds (samples_map s f) hm
    let x : ℝ := c*(r*(1-r))
    have hxy : f y=(x:ℂ) := by simp [x,y,hr]
    have hx : |x|≤5/4 := by
      dsimp [x]
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      have hc' : (c:ℝ)≤5 := by exact_mod_cast hc
      exact (mul_le_mul hc' (bias_product_bound h₁ h₂) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have he : f (y*(y-1)*(y+1))=((x*(x-1)*(x+1):ℝ):ℂ) := by simp [hxy]
    rw [he,Complex.norm_real,Real.norm_eq_abs]
    exact cubic_small x hx
  change y=0 ∨ y=1 ∨ y= -1
  rcases mul_eq_zero.mp zero with h|h
  · rcases mul_eq_zero.mp h with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
  · exact Or.inr (Or.inr (by linear_combination h))

private lemma four_integral {K : Type*} [Field K] [CharZero K] {a b z : K}
    (s : Samples 4 a b z) : IsIntegral ℤ ((4:K)*(a*b*(1-a*b))) := by
  let w := z^2
  have h := denominator_integral s (by decide) 1 (by decide)
  have id : (1-w)^4 = -4 := by
    have e := fourth_root_sq s.primitive
    change w^2 = -1 at e
    linear_combination (w^2-4*w+5)*e
  change IsIntegral ℤ (a*b*(1-a*b)*(1-w^1)^4) at h
  rw [pow_one,id] at h
  convert h.neg using 1
  ring

private lemma five_integral {K : Type*} [Field K] [CharZero K] {a b z : K}
    (s : Samples 5 a b z) : IsIntegral ℤ ((5:K)*(a*b*(1-a*b))) := by
  let w := z^2
  have iw : IsIntegral ℤ w := (tors_isIntegral (tors_phase s.primitive (by decide))).pow 2
  let v := (1+w)*(1+w+w^2)*(1+w+w^2+w^3)
  have iv : IsIntegral ℤ v :=
    ((isIntegral_one.add iw).mul ((isIntegral_one.add iw).add (iw.pow 2))).mul
      (((isIntegral_one.add iw).add (iw.pow 2)).add (iw.pow 3))
  have he := s.primitive.prod_one_sub_pow_eq_order (n:=4)
  change (∏ j ∈ range 4, (1-w^(j+1))) = (4:K)+1 at he
  norm_num [Finset.prod_range_succ] at he
  have id : (1-w)^4*v=5 := by dsimp [v]; linear_combination he
  have h := denominator_integral s (by decide) 1 (by decide)
  change IsIntegral ℤ (a*b*(1-a*b)*(1-w^1)^4) at h
  rw [pow_one] at h
  convert h.mul iv using 1
  rw [mul_assoc _ ((1-w)^4) v,id,mul_comm]

theorem small_field {K : Type*} [Field K] [NumberField K] {a b z : K} {m : ℕ}
    (s : Samples m a b z) (hm : m=4 ∨ m=5) :
    (m:K)*(a*b*(1-a*b))=0 ∨ (m:K)*(a*b*(1-a*b))=1 ∨ (m:K)*(a*b*(1-a*b))= -1 := by
  rcases hm with rfl|rfl
  · exact filter_bias s (by decide) (by decide) (four_integral s)
  · exact filter_bias s (by decide) (by decide) (five_integral s)

end Revival
