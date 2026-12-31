import Klamkin.Evaluation
import Klamkin.Generic

noncomputable section
namespace Klamkin
open MvPolynomial Certificate
variable {K : Type*} [Field K]
def index (k : Fin 5) : Nat := k.val+1
def multiplier (k : Fin 5) : ℤ := mult k

theorem line_target (k : Fin 5) (s : Fin 3 →₀ ℕ) (a : K) :
    a * (target k (s 0) (s 1) : ℤ) =
      (line (monomial s a)).coeff (index k) -
      (multiplier k : K)*(line (monomial s a)).coeff 0 := by
  rw [line_mono]
  by_cases hy : s 1 = 0
  · rw [if_pos hy]
    by_cases hx : s 0 = k.val+1
    · rw [hx]
      simp [index, multiplier, target, hy, Polynomial.coeff_C_mul_X_pow]
    · by_cases h0 : s 0 = 0
      · rw [h0]
        simp [index, multiplier, target, hy, Polynomial.coeff_C_mul_X_pow]
        ring
      · simp [index, multiplier, target, hy, hx, Ne.symm hx, h0, Ne.symm h0,
          Polynomial.coeff_C_mul_X_pow]
  · simp [hy,target]

theorem sampleP (k : Fin 5) (P : Ternary K) (hP : P.totalDegree ≤ 5) :
    sample k (Lp P) = (scale k:K) * ((line P).coeff (index k) -
      (multiplier k:K)*(line P).coeff 0) := by
  classical
  conv => lhs; rw [P.as_sum,Lp_sum,map_sum]
  conv => rhs; rw [P.as_sum,map_sum]
  simp only [Polynomial.finset_sum_coeff,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  have hd := (le_totalDegree hs).trans hP
  rw [xysum] at hd
  have hm := measuredP k (s 0) (s 1) (by omega)
  rw [sample_mul_int (fun n hn => ev_monoP hn s (coeff s P)),hm,Int.cast_mul]
  rw [← line_target]
  ring

theorem sampleQ (k : Fin 5) (Q : Ternary K) (hQ : Q.totalDegree ≤ 5) :
    sample k (Lq Q) = 0 := by
  classical
  conv => lhs; rw [Q.as_sum,Lq_sum,map_sum]
  apply Finset.sum_eq_zero
  intro s hs
  have hd := (le_totalDegree hs).trans hQ
  rw [xysum] at hd
  rw [sample_mul_int (fun n hn => ev_monoQ hn s (coeff s Q)), measuredQ k (s 0) (s 1) (by omega)]
  simp

theorem relation [CharZero K] (P Q : Ternary K) (hP : P.totalDegree ≤ 5) (hQ : Q.totalDegree ≤ 5)
    (hPQ : Lp P + Lq Q = 0) (k : Fin 5) :
    (line P).coeff (index k) = (multiplier k : K)*(line P).coeff 0 := by
  have h := congrArg (sample (K:=K) k) hPQ
  rw [map_add,map_zero,sampleP k P hP,sampleQ k Q hQ,add_zero] at h
  have hc : (scale k : K) ≠ 0 := by exact_mod_cast scale_ne_zero k
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hc)

#print axioms relation
end Klamkin
