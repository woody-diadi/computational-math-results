import Revival.Abelian
import Revival.Unitary

noncomputable section
open Complex Matrix
open scoped Matrix ComplexConjugate
namespace Revival

section
variable {G : Type*} [AddCommGroup G]

def groupMatrixStep (M : Mat) (p q : G) (F : Fin 2 → G → ℂ) : Fin 2 → G → ℂ :=
  ![fun x => M 0 0*F 0 (x+p) + M 0 1*F 1 (x+p),
    fun x => M 1 0*F 0 (x+q) + M 1 1*F 1 (x+q)]

def GroupMatrixPeriodic (M : Mat) (p q : G) : Prop :=
  ∃ T : ℕ, 0<T ∧ (groupMatrixStep M p q)^[T]=id

private def flatState (v : Fin 2 → ℂ) : Fin 2 → G → ℂ := fun i _ => v i

private lemma flat_step (M : Mat) (p q : G) (v : Fin 2 → ℂ) :
    groupMatrixStep M p q (flatState v) = flatState (M *ᵥ v) := by
  funext i x; fin_cases i <;> simp [groupMatrixStep,flatState,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

private lemma flat_evolve (M : Mat) (p q : G) (v : Fin 2 → ℂ) (t : ℕ) :
    (groupMatrixStep M p q)^[t] (flatState v) = flatState ((M^t) *ᵥ v) := by
  induction t with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',ih,flat_step,Matrix.mulVec_mulVec,pow_succ']

private lemma constant_block {M : Mat} {p q : G} {T : ℕ}
    (h : (groupMatrixStep M p q)^[T]=id) : M^T=1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  let v : Fin 2 → ℂ := Pi.single j 1
  have e := flat_evolve M p q v T
  rw [h] at e
  rw [Matrix.one_mulVec]
  funext i
  exact (congrFun (congrFun e i) (0:G)).symm

private def scaleGroup (g : ℂ) (F : Fin 2 → G → ℂ) : Fin 2 → G → ℂ :=
  fun i x => g*F i x

private lemma scaled_step (a u g : ℂ) (p q : G) :
    groupMatrixStep (g • block a u 1) p q = scaleGroup g ∘ groupStep a u p q := by
  funext F i x; fin_cases i <;> simp [groupMatrixStep,groupStep,scaleGroup,Function.comp_def,block] <;> ring

private lemma scale_comm (a u g : ℂ) (p q : G) :
    Function.Commute (scaleGroup g) (groupStep a u p q) := by
  intro F; funext i x; fin_cases i <;> simp [groupStep,scaleGroup] <;> ring

omit [AddCommGroup G] in
private lemma scale_iter (g : ℂ) (t : ℕ) :
    (scaleGroup (G:=G) g)^[t]=scaleGroup (g^t) := by
  induction t with
  | zero => funext F i x; simp [scaleGroup]
  | succ n ih =>
    rw [Function.iterate_succ',ih]
    funext F i x; simp [scaleGroup,Function.comp_def,pow_succ']; ring

private lemma scale_cancel (a u g : ℂ) (p q : G) {T : ℕ} (h : g^T=1) :
    (groupMatrixStep (g • block a u 1) p q)^[T] = (groupStep a u p q)^[T] := by
  rw [scaled_step,(scale_comm a u g p q).comp_iterate,scale_iter,h]
  funext F i x; simp [scaleGroup,Function.comp_def]

/-- Exact revival with an absolute coin phase on any finite abelian group.
The constant spatial mode forces that phase to be torsion. -/
theorem group_scalar_exact_iff {a u g : ℂ} (hc : coinOK a u) (p q : G) :
    GroupMatrixPeriodic (g • block a u 1) p q ↔ Tors g ∧ GroupPeriodic a u p q := by
  constructor
  · rintro ⟨T,hT,h⟩
    have e := congrArg Matrix.det (constant_block h)
    rw [Matrix.det_pow,Matrix.det_smul,block_det hc one_ne_zero,mul_one,Matrix.det_one] at e
    have hg : g^(2*T)=1 := by rw [pow_mul]; exact e
    refine ⟨⟨_,by omega,hg⟩,2*T,by omega,?_⟩
    rw [← scale_cancel a u g p q hg,Nat.mul_comm 2 T,Function.iterate_mul,h,Function.iterate_id]
  · rintro ⟨⟨d,hd,hg⟩,T,hT,h⟩
    have e : g^(d*T)=1 := by rw [pow_mul,hg,one_pow]
    exact ⟨d*T,Nat.mul_pos hd hT,by
      rw [scale_cancel a u g p q e,Nat.mul_comm d T,Function.iterate_mul,h,Function.iterate_id]⟩

/-- Existence theorem quantified directly over physical unitary matrices. -/
theorem abelian_unitary_classification [Fintype G] (p q : G) :
    (∃ M : Mat, Mᴴ*M=1 ∧ mixing (M 0 0) ∧ GroupMatrixPeriodic M p q) ↔
      addOrderOf (p-q)≤5 := by
  rw [← abelian_classification p q]
  constructor
  · rintro ⟨M,hU,hm,hp⟩
    obtain ⟨g,a,u,hg,hc,form⟩ := unitary_normal_form M hU
    rw [form] at hm hp
    have e : normSq ((g • block a u 1) 0 0) = normSq a := by
      simp [block,Complex.normSq_eq_norm_sq,norm_mul,hg]
    unfold mixing at hm; rw [e] at hm
    exact ⟨a,u,hc,hm,((group_scalar_exact_iff hc p q).mp hp).2⟩
  · rintro ⟨a,u,hc,hm,hp⟩
    refine ⟨block a u 1,normalized_unitary hc,by simpa [block] using hm,?_⟩
    simpa only [one_smul] using (group_scalar_exact_iff (g:=1) hc p q).mpr
      ⟨⟨1,by decide,one_pow _⟩,hp⟩

end
end Revival
