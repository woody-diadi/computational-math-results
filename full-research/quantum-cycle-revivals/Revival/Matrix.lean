import Revival.Arithmetic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section
open Matrix Complex
open scoped Matrix ComplexConjugate
namespace Revival

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def coinOK (a u : ℂ) : Prop := Complex.normSq a + Complex.normSq u = 1
def mixing (a : ℂ) : Prop := 0 < Complex.normSq a ∧ Complex.normSq a < 1

/-- Fourier fibre of the conditional shift followed in operator notation by
the homogeneous determinant-one coin. -/
def block (a u z : ℂ) : Mat := !![z*a, z*u; -z⁻¹*conj u, z⁻¹*conj a]

lemma block_trace (a u z : ℂ) : (block a u z).trace = a*z+conj a*z⁻¹ := by
  rw [block,Matrix.trace_fin_two_of]; ring

lemma block_det {a u z : ℂ} (h : coinOK a u) (hz : z≠0) : (block a u z).det=1 := by
  rw [block,Matrix.det_fin_two_of]
  calc
    _ = a*conj a+u*conj u := by field_simp; ring
    _ = 1 := by rw [Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add,h]; simp

lemma cayley_two (M : Mat) (h : M.det=1) : M^2=M.trace • M-1 := by
  rw [Matrix.det_fin_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two,Matrix.mul_apply,Fin.sum_univ_two,Matrix.trace_fin_two,Matrix.one_apply] <;>
    first | linear_combination -h | ring

lemma pow_add_two (M : Mat) (h : M.det=1) (k : ℕ) :
    M^(k+2)=M.trace • M^(k+1)-M^k := by
  calc
    _ = M^2*M^k := by rw [← pow_add,Nat.add_comm]
    _ = _ := by rw [cayley_two M h,sub_mul,smul_mul_assoc,one_mul,← pow_succ']

lemma trace_pow (M : Mat) (h : M.det=1) (u : ℂ) (hu : u≠0) (ht : M.trace=u+u⁻¹) :
    ∀ k : ℕ, (M^k).trace=u^k+(u^k)⁻¹
  | 0 => by norm_num [Matrix.trace_fin_two]
  | 1 => by simpa using ht
  | k+2 => by
    rw [pow_add_two M h,Matrix.trace_sub,Matrix.trace_smul,trace_pow M h u hu ht (k+1),
      trace_pow M h u hu ht k,ht,smul_eq_mul]
    have id (v : ℂ) (hv : v≠0) : (u+u⁻¹)*(v*u+(v*u)⁻¹)-(v+v⁻¹)=
        v*u*u+(v*u*u)⁻¹ := by field_simp [hu,hv]; ring
    simpa only [pow_succ] using id (u^k) (pow_ne_zero k hu)

lemma matrix_torsion_trace {M : Mat} (h : M.det=1) {T : ℕ}
    (hT : 0<T) (hper : M^T=1) : TracePair M.trace := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (M.trace^2-4) (by decide : 0<2)
  let u := (M.trace+s)/2
  have hquad : u^2-M.trace*u+1=0 := by dsimp [u]; linear_combination hs/4
  have hu : u≠0 := by intro hz; simp [hz] at hquad
  have ht : M.trace=u+u⁻¹ := by field_simp; linear_combination -hquad
  have tr := trace_pow M h u hu ht T
  rw [hper] at tr
  have id : (1:Mat).trace=2 := by norm_num [Matrix.trace_fin_two]
  rw [id] at tr
  have hnon : u^T≠0 := pow_ne_zero _ hu
  field_simp at tr
  have hh : (u^T-1)^2=0 := by linear_combination -tr
  exact ⟨u,⟨T,hT,sub_eq_zero.mp (pow_eq_zero hh)⟩,ht⟩

def sine (t : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | k+2 => t*sine t (k+1)-sine t k

lemma matrix_power (M : Mat) (h : M.det=1) (n : ℕ) :
    M^(n+1)=sine M.trace (n+1) • M - sine M.trace n • (1:Mat) := by
  induction n with
  | zero => simp [sine]
  | succ n ih =>
    rw [pow_succ (n:=n+1),ih,sub_mul,smul_mul_assoc,smul_mul_assoc,one_mul,← sq,
      cayley_two M h,smul_sub,smul_smul,
      show sine M.trace (n+1+1)=M.trace*sine M.trace (n+1)-sine M.trace n by rfl,
      sub_smul,mul_comm (sine M.trace (n+1)) M.trace]
    abel

lemma period_from_sine (M : Mat) (h : M.det=1) (l : ℕ) (hs : sine M.trace (l+1)=0) :
    M^(2*(l+1))=1 := by
  have hp := matrix_power M h l
  rw [hs,zero_smul,zero_sub,← neg_smul] at hp
  have hd := congrArg Matrix.det hp
  rw [Matrix.det_pow,h,one_pow,Matrix.det_smul,Matrix.det_one,mul_one] at hd
  change 1=(-sine M.trace l)^2 at hd
  rw [Nat.mul_comm,pow_mul,hp,smul_pow,hd.symm,one_smul,one_pow]

/-- A common power returns every momentum fibre to the identity. -/
def Periodic (n : ℕ) (a u : ℂ) : Prop :=
  ∃ T : ℕ, 0<T ∧ ∀ z : ℂ, z^n=1 → (block a u z)^T=1

def Admits (n : ℕ) : Prop := ∃ a u : ℂ, coinOK a u ∧ mixing a ∧ Periodic n a u

end Revival
