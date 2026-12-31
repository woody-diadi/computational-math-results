import Revival.Classification
import Mathlib.LinearAlgebra.Matrix.Adjugate

noncomputable section
open Matrix Complex
open scoped Matrix ComplexConjugate
namespace Revival

/-- Every unitary two-state coin is a scalar phase times the normalized coin
used in the Fourier and position models. -/
theorem unitary_normal_form (M : Mat) (hU : Mᴴ*M=1) :
    ∃ g a u : ℂ, ‖g‖=1 ∧ coinOK a u ∧ M=g • block a u 1 := by
  have hu := congrArg Matrix.det hU
  rw [Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_one] at hu
  have hn := congrArg (fun x : ℂ => ‖x‖) hu
  dsimp only at hn
  rw [norm_mul,norm_one] at hn
  simp only [norm_star] at hn
  obtain ⟨g,hg⟩ := IsAlgClosed.exists_pow_nat_eq M.det (by decide : 0<2)
  have hmag := congrArg (fun x : ℂ => ‖x‖) hg
  dsimp only at hmag
  rw [norm_pow] at hmag
  have hnM : ‖M.det‖=1 := by nlinarith [norm_nonneg M.det]
  have h1 : ‖g‖=1 := by nlinarith [norm_nonneg g]
  have gn : g≠0 := by intro e; simp [e] at h1
  have gc : conj g=g⁻¹ := by rw [Complex.inv_def,Complex.normSq_eq_norm_sq,h1]; simp
  have adj : M.det • Mᴴ = M.adjugate := calc
    _ = Mᴴ*(M*M.adjugate) := by rw [Matrix.mul_adjugate,mul_smul_comm,mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,hU,one_mul]
  rw [Matrix.adjugate_fin_two] at adj
  have diag := congrArg (fun N : Mat => N 0 0) adj
  have off := congrArg (fun N : Mat => N 1 0) adj
  change M.det*conj (M 0 0)=M 1 1 at diag
  change M.det*conj (M 0 1)= -(M 1 0) at off
  let a := M 0 0/g
  let u := M 0 1/g
  have form : M=g • block a u 1 := by
    rw [← hg] at diag off
    ext i j
    fin_cases i <;> fin_cases j <;> simp [block,a,u,Matrix.smul_apply,smul_eq_mul,gc,gn]
    all_goals first | field_simp [gn] | skip
    all_goals first | linear_combination -diag | linear_combination off
  have he := congrArg Matrix.det form
  rw [Matrix.det_smul] at he
  change M.det=g^2*(block a u 1).det at he
  rw [hg] at he
  have det_nz : M.det≠0 := by rw [← hg]; exact pow_ne_zero _ gn
  have hdet : (block a u 1).det=1 :=
    mul_left_cancel₀ det_nz (show M.det*(block a u 1).det=M.det*1 by simpa using he.symm)
  have cb : coinOK a u := by
    simp [block,Matrix.det_fin_two_of,Complex.mul_conj] at hdet
    exact_mod_cast hdet
  exact ⟨g,a,u,h1,cb,form⟩

theorem normalized_unitary {a u : ℂ} (hc : coinOK a u) :
    (block a u 1)ᴴ*(block a u 1)=1 := by
  have h : a*conj a+u*conj u=1 := by rw [Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add,hc]; simp
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [block,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,
      Matrix.conjTranspose_apply,Complex.star_def] <;> first | linear_combination h | ring

theorem scalar_exact_iff {n : ℕ} {a u g : ℂ} (hc : coinOK a u) :
    (∃ T : ℕ, 0<T ∧ ∀ z : ℂ, z^n=1 → (g • block a u z)^T=1) ↔
      Tors g ∧ Periodic n a u := by
  constructor
  · rintro ⟨T,hT,h⟩
    have e := congrArg Matrix.det (h 1 (one_pow n))
    rw [Matrix.det_pow,Matrix.det_smul,block_det hc one_ne_zero,mul_one,Matrix.det_one] at e
    have hg : g^(2*T)=1 := by rw [pow_mul]; exact e
    refine ⟨⟨2*T,by omega,hg⟩,2*T,by omega,?_⟩
    intro z hz
    have h2 := congrArg (fun N : Mat => N^2) (h z hz)
    dsimp only at h2
    rw [← pow_mul,Nat.mul_comm T 2,smul_pow,hg,one_smul,one_pow] at h2
    exact h2
  · rintro ⟨⟨d,hd,hg⟩,T,hT,hp⟩
    refine ⟨d*T,Nat.mul_pos hd hT,?_⟩
    intro z hz
    rw [smul_pow,pow_mul g,hg,one_pow,one_smul,Nat.mul_comm,pow_mul,hp z hz,one_pow]

end Revival
