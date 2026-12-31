import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Minpoly
import Mathlib.NumberTheory.NumberField.Embeddings
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

noncomputable section
open Finset Complex
namespace Revival

def Tors {K : Type*} [Monoid K] (x : K) : Prop := ∃ t : ℕ, 0 < t ∧ x^t = 1

def TracePair {K : Type*} [Field K] (x : K) : Prop :=
  ∃ u : K, Tors u ∧ x=u+u⁻¹

def wave {K : Type*} [Field K] (a b z : K) (j : ℕ) : K :=
  a*z^j+b*(z^j)⁻¹

structure Samples {K : Type*} [Field K] (m : ℕ) (a b z : K) : Prop where
  primitive : IsPrimitiveRoot (z^2) m
  traces : ∀ j < m, TracePair (wave a b z j)

lemma tors_ne_zero {K : Type*} [Field K] {u : K} (h : Tors u) : u ≠ 0 := by
  rintro rfl
  obtain ⟨t,ht,he⟩ := h
  simp [zero_pow ht.ne'] at he

lemma tors_isIntegral {K : Type*} [Field K] [CharZero K] {u : K} (h : Tors u) :
    IsIntegral ℤ u := by
  obtain ⟨t,ht,he⟩ := h
  apply IsIntegral.of_pow ht (x:=u)
  rw [he]; exact isIntegral_one

lemma tors_inv {K : Type*} [Field K] {u : K} (h : Tors u) : Tors u⁻¹ := by
  obtain ⟨t,ht,he⟩ := h
  exact ⟨t,ht,by rw [inv_pow,he,inv_one]⟩

lemma trace_integral {K : Type*} [Field K] [CharZero K] {x : K} (h : TracePair x) :
    IsIntegral ℤ x := by
  obtain ⟨u,hu,rfl⟩ := h
  exact (tors_isIntegral hu).add (tors_isIntegral (tors_inv hu))

lemma samples_map {K L : Type*} [Field K] [Field L] {m a b z}
    (s : Samples m a b z) (f : K →+* L) : Samples m (f a) (f b) (f z) := by
  constructor
  · simpa using s.primitive.map_of_injective f.injective
  · intro j hj
    obtain ⟨u,⟨t,ht,he⟩,h⟩ := s.traces j hj
    refine ⟨f u,⟨t,ht,by simpa using congrArg f he⟩,?_⟩
    simpa [wave] using congrArg f h

lemma tors_phase {K : Type*} [Field K] {m : ℕ} {z : K}
    (p : IsPrimitiveRoot (z^2) m) (hm : 0<m) : Tors z :=
  ⟨2*m,by omega,by rw [pow_mul,p.pow_eq_one]⟩

/-- Orthogonality in the quotient of orders: the exponent i may exceed m,
but its difference from k has absolute value less than m. -/
lemma char_sum {K : Type*} [Field K] {w : K} {m k i : ℕ}
    (p : IsPrimitiveRoot w m) (hk : k<m) (hi : i≤2*k) (hne : i≠k) :
    ∑ j ∈ range m, (w^i / w^k)^j = 0 := by
  have hw : w ≠ 0 := (p.isUnit (by omega)).ne_zero
  have hn : w^i / w^k ≠ 1 := by
    intro hd
    have eq : w^i=w^k := (div_eq_one_iff_eq (pow_ne_zero _ hw)).mp hd
    rcases le_or_gt k i with h | h
    · have he : w^(i-k)=1 := by
        apply mul_right_cancel₀ (pow_ne_zero k hw)
        rw [← pow_add, Nat.sub_add_cancel h,one_mul,eq]
      exact p.pow_ne_one_of_pos_of_lt (by omega) (by omega) he
    · have he : w^(k-i)=1 := by
        apply mul_right_cancel₀ (pow_ne_zero i hw)
        rw [← pow_add,Nat.sub_add_cancel (by omega : i≤k),one_mul,eq]
      exact p.pow_ne_one_of_pos_of_lt (by omega) (by omega) he
  have hz : (w^i / w^k)^m=1 := by
    rw [div_pow,← pow_mul,← pow_mul,Nat.mul_comm i m,Nat.mul_comm k m,
      pow_mul,pow_mul,p.pow_eq_one,one_pow,one_pow,div_one]
  have h := geom_sum_mul (w^i / w^k) m
  rw [hz,sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hn)

/-- Exact even moments for one pair of counterpropagating modes. -/
theorem moment {K : Type*} [Field K] {z : K} {m k : ℕ}
    (p : IsPrimitiveRoot (z^2) m) (hk : k<m) (a b : K) :
    ∑ j ∈ range m, (wave a b z j)^(2*k) =
      (m:K) * ((2*k).choose k : K) * (a*b)^k := by
  classical
  have hz := tors_ne_zero (tors_phase p (by omega))
  let w := z^2
  let cf (i : ℕ) := a^i*b^(2*k-i)*((2*k).choose i : K)
  have expand (j : ℕ) : (wave a b z j)^(2*k) =
      ∑ i ∈ range (2*k+1), cf i * (w^i / w^k)^j := by
    have hne : z^j ≠ 0 := pow_ne_zero _ hz
    have ht : wave a b z j = (a*w^j+b)/(z^j) := by
      dsimp [wave,w]
      rw [pow_right_comm]
      field_simp
      ring
    rw [ht,div_pow, add_pow, Finset.sum_div]
    apply sum_congr rfl
    intro i _
    dsimp [cf,w]
    rw [mul_pow,div_pow]
    simp only [← pow_mul]
    ring_nf
  simp_rw [expand]
  rw [sum_comm]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_eq_single k]
  · have hw : w ≠ 0 := pow_ne_zero 2 hz
    simp [cf, div_self (pow_ne_zero k hw), show 2*k-k=k by omega, mul_pow]
    ring
  · intro i hi hne
    rw [char_sum p hk (by simpa [Nat.lt_succ_iff] using mem_range.mp hi) hne, mul_zero]
  · intro hn
    exact (hn (mem_range.mpr (by omega))).elim

lemma real_trace {x : ℂ} (h : TracePair x) : ((x.re : ℝ) : ℂ) = x ∧ |x.re| ≤ 2 := by
  obtain ⟨u,⟨t,ht,he⟩,rfl⟩ := h
  have hu := Complex.norm_eq_one_of_pow_eq_one he ht.ne'
  have hu' : u⁻¹ = star u := by
    rw [Complex.inv_def,Complex.normSq_eq_norm_sq,hu]
    simp
  rw [hu']
  constructor
  · apply Complex.ext <;> simp
  · have hr := Complex.abs_re_le_norm u
    simp only [Complex.add_re,Complex.star_def,Complex.conj_re]
    rw [← two_mul,abs_mul]
    norm_num at *
    linarith

end Revival
