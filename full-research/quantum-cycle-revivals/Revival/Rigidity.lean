import Revival.Arithmetic

noncomputable section
open Finset Complex
open NumberField
namespace Revival

/-- The three even moments bound the conjugate bias without any assumption
on the relative complex phases of the two coefficients. -/
theorem bias_bounds {m : ℕ} {a b z : ℂ} (s : Samples m a b z) (hm : 4≤m) :
    ∃ r : ℝ, a*b=(r:ℂ) ∧ 0≤r ∧ r≤6/5 := by
  let f := fun j => (wave a b z j).re
  have hr j (hj : j<m) : (f j : ℂ) = wave a b z j ∧ |f j| ≤ 2 :=
    real_trace (s.traces j hj)
  have mc (k : ℕ) (hk : k<m) :
      ((∑ j ∈ range m, (f j)^(2*k) : ℝ) : ℂ) =
          (m:ℂ)*((2*k).choose k : ℂ)*(a*b)^k := by
    push_cast
    calc
      _ = ∑ j ∈ range m, (wave a b z j)^(2*k) :=
        sum_congr rfl fun j hj => by rw [(hr j (mem_range.mp hj)).1]
      _ = _ := moment s.primitive hk a b
  let r := (∑ j ∈ range m, (f j)^2) / (2*(m:ℝ))
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0<m)
  have hrC : a*b=(r:ℂ) := by
    have h := mc 1 (by omega)
    norm_num [Nat.choose] at h
    dsimp [r]
    push_cast
    apply (eq_div_iff (by exact_mod_cast (by positivity : (2:ℝ)*(m:ℝ)≠0))).mpr
    linear_combination -h
  have mr (k : ℕ) (hk : k<m) :
      ∑ j ∈ range m, (f j)^(2*k) = (m:ℝ)*((2*k).choose k : ℝ)*r^k := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,← hrC] using mc k hk
  have h4 := mr 2 (by omega)
  have h6 := mr 3 (by omega)
  norm_num [Nat.choose] at h4 h6
  have hcompare : (∑ j ∈ range m, f j ^ 6) ≤ 4 * ∑ j ∈ range m, f j^4 := by
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    obtain ⟨hl,hu⟩ := abs_le.mp (hr j (mem_range.mp hj)).2
    have hs : f j ^ 2 ≤ 4 := by nlinarith [mul_nonneg (by linarith : 0≤2+f j) (by linarith : 0≤2-f j)]
    calc
      _ = f j ^ 2 * f j ^ 4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)
  rw [h4,h6] at hcompare
  have hr0 : 0≤r := by dsimp [r]; positivity
  refine ⟨r,hrC,hr0,?_⟩
  by_cases hz : r=0
  · norm_num [hz]
  · have hpos : 0 < (m:ℝ)*r^2 := by positivity
    have hc : (5*r)*((m:ℝ)*r^2) ≤ 6*((m:ℝ)*r^2) := by nlinarith only [hcompare]
    have hd := le_of_mul_le_mul_right hc hpos
    linarith only [hd]

lemma small_integer {K : Type*} [Field K] [NumberField K] {x : K}
    (hi : IsIntegral ℤ x) (hs : ∀ f : K →+* ℂ, ‖f x‖ < 1) : x=0 := by
  by_contra hx
  let v : InfinitePlace K := Classical.choice inferInstance
  have hv (w : InfinitePlace K) : w x < 1 := by
    rw [← w.norm_embedding_eq x]
    exact hs _
  have halg : (⟨x,hi⟩ : 𝓞 K) ≠ 0 := fun h => hx (congrArg Subtype.val h)
  exact (not_le_of_gt (hv v)) (InfinitePlace.one_le_of_lt_one (w:=v) halg (fun {w} _ => hv w))

lemma denominator_integral {K : Type*} [Field K] [CharZero K] {m : ℕ} {a b z : K}
    (s : Samples m a b z) (hm : 0<m) (j : ℕ) (hj : j<m) :
    IsIntegral ℤ ((a*b)*(1-a*b)*(1-(z^2)^j)^4) := by
  have tz := tors_phase s.primitive hm
  have hz := tors_ne_zero tz
  have zi := (tors_isIntegral tz).pow j
  have ti := trace_integral (s.traces j hj)
  have si := trace_integral (s.traces 0 hm)
  simp only [wave,pow_zero,inv_one,mul_one] at si
  let D := 1-(z^2)^j
  have aa : IsIntegral ℤ (a*D) := by
    convert si.sub (zi.mul ti) using 1
    dsimp [D,wave]; rw [pow_right_comm z 2 j]; field_simp; ring
  have bb : IsIntegral ℤ (b*D) := by
    convert (zi.mul ti).sub (((tors_isIntegral tz).pow (2*j)).mul si) using 1
    dsimp [D,wave]; rw [pow_right_comm z 2 j, Nat.mul_comm 2 j, pow_mul]; field_simp; ring
  have di : IsIntegral ℤ D := isIntegral_one.sub (((tors_isIntegral tz).pow 2).pow j)
  have cc := aa.mul bb
  convert cc.mul ((di.pow 2).sub cc) using 1
  dsimp [D]; ring

lemma global_integral {K : Type*} [Field K] [CharZero K] {m : ℕ} {a b z : K}
    (s : Samples m a b z) (hm : 0<m) :
    IsIntegral ℤ ((m:K)^4*((a*b)*(1-a*b))^(m-1)) := by
  cases m with
  | zero => omega
  | succ n =>
    have hp := s.primitive.prod_one_sub_pow_eq_order
    have hprod : IsIntegral ℤ (∏ j ∈ range n, (a*b)*(1-a*b)*(1-(z^2)^(j+1))^4) := by
      apply IsIntegral.prod
      intro j hj
      exact denominator_integral s hm _ (by have := mem_range.mp hj; omega)
    rw [prod_mul_distrib,prod_const,card_range,prod_pow,hp,mul_comm] at hprod
    simpa using hprod

lemma gap_integer (m : ℕ) (hm : 7≤m) : m^4 < 4^(m-1) := by
  induction m,hm using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hs : (n+1)^2 ≤ 2*n^2 := by nlinarith [Nat.mul_self_le_mul_self hn]
    have h4 : (n+1)^4 ≤ 4*n^4 := by
      have h := Nat.mul_le_mul hs hs
      nlinarith
    have he : n+1-1 = (n-1)+1 := by omega
    rw [he,pow_succ 4 (n-1)]; omega

lemma bias_product_bound {x : ℝ} (h₁ : 0≤x) (h₂ : x≤6/5) : |x*(1-x)| ≤ 1/4 := by
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (by linarith : 0≤6/5-x) (by linarith : 0≤x+1/5)]
  · nlinarith [sq_nonneg (x-1/2)]

theorem large_field {K : Type*} [Field K] [NumberField K] {m : ℕ} {a b z : K}
    (s : Samples m a b z) (hm : 7≤m) : a*b=0 ∨ a*b=1 := by
  let q := a*b*(1-a*b)
  have eq : (m:K)^4*q^(m-1)=0 := by
    apply small_integer (global_integral s (by omega))
    intro f
    obtain ⟨r,hr,hr₀,hr₁⟩ := bias_bounds (samples_map s f) (by omega)
    have hq : f q = ((r*(1-r) : ℝ):ℂ) := by simp [q,hr]
    rw [map_mul,map_pow,map_natCast,map_pow,hq,norm_mul,norm_pow,norm_pow,
      Complex.norm_real, Real.norm_eq_abs]
    have hi : (m:ℝ)^4 < 4^(m-1) := by exact_mod_cast gap_integer m hm
    calc
      _ ≤ (m:ℝ)^4*(1/4:ℝ)^(m-1) := by
        simp only [Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (bias_product_bound hr₀ hr₁) _) (by positivity)
      _ < 1 := by
        rw [one_div,inv_pow,← div_eq_mul_inv,div_lt_one (by positivity)]; exact hi
  have hmK : (m:K)≠0 := by exact_mod_cast (by omega : m≠0)
  have hq : q=0 := by
    apply by_contradiction; intro hn
    exact (mul_ne_zero (pow_ne_zero _ hmK) (pow_ne_zero _ hn)) eq
  rcases mul_eq_zero.mp hq with h|h
  · exact Or.inl h
  · exact Or.inr (sub_eq_zero.mp h).symm

end Revival
