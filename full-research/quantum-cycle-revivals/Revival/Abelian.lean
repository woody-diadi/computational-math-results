import Revival.Offsets

noncomputable section
open Complex
open scoped ComplexConjugate
namespace Revival

section
variable {G : Type*} [AddCommGroup G]

def groupStep (a u : ℂ) (p q : G) (F : Fin 2 → G → ℂ) : Fin 2 → G → ℂ :=
  ![fun x => a*F 0 (x+p)+u*F 1 (x+p),
    fun x => -(conj u)*F 0 (x+q)+conj a*F 1 (x+q)]

def translate (q : G) (F : Fin 2 → G → ℂ) : Fin 2 → G → ℂ :=
  fun i x => F i (x+q)

def GroupPeriodic (a u : ℂ) (p q : G) : Prop :=
  ∃ T : ℕ, 0<T ∧ (groupStep a u p q)^[T]=id

private lemma trans_iter (q : G) (n : ℕ) : ((translate q)^[n]) = translate (n • q) := by
  induction n with
  | zero => funext F i x; simp [translate]
  | succ n ih =>
    rw [Function.iterate_succ',ih]
    funext F i x
    simp [translate,Function.comp_def,succ_nsmul,add_assoc,add_comm,add_left_comm]

private lemma common_comm (a u : ℂ) (q d : G) :
    Function.Commute (translate q) (groupStep a u d 0) := by
  intro F; funext i x; fin_cases i <;> simp [groupStep,translate,add_right_comm]

private lemma drift (a u : ℂ) (p q : G) :
    groupStep a u p q = translate q ∘ groupStep a u (p-q) 0 := by
  funext F i x; fin_cases i <;> simp [groupStep,translate,Function.comp_def,add_assoc]

private lemma iter_multiple {X : Type*} {f : X → X} {t : ℕ} (h : f^[t]=id) (l : ℕ) :
    f^[t*l]=id := by rw [Function.iterate_mul,h,Function.iterate_id]

variable [Fintype G]

private lemma erase_drift (a u : ℂ) (p q : G) :
    GroupPeriodic a u p q ↔ GroupPeriodic a u (p-q) 0 := by
  have ho : 0<addOrderOf q := addOrderOf_pos q
  have eh (T : ℕ) : (groupStep a u p q)^[T*addOrderOf q] =
      (groupStep a u (p-q) 0)^[T*addOrderOf q] := by
    rw [drift a u p q,(common_comm a u q (p-q)).comp_iterate,trans_iter,mul_nsmul,
      smul_comm (addOrderOf q) T q,addOrderOf_nsmul_eq_zero,nsmul_zero]
    funext F i x; simp [translate]
  constructor
  · rintro ⟨T,hT,h⟩
    exact ⟨_,Nat.mul_pos hT ho,by rw [← eh]; exact iter_multiple h _⟩
  · rintro ⟨T,hT,h⟩
    exact ⟨_,Nat.mul_pos hT ho,by rw [eh]; exact iter_multiple h _⟩

private def orbit (d : G) (j : ZMod (addOrderOf d)) := j.val • d

omit [Fintype G] in
private lemma orbit_next (d : G) [NeZero (addOrderOf d)] (j : ZMod (addOrderOf d)) :
    orbit d (j+1)=orbit d j+d := by
  have h : j+1=((j.val+1 : ℕ) : ZMod (addOrderOf d)) := by simp
  rw [h]; unfold orbit; rw [ZMod.val_natCast,mod_addOrderOf_nsmul,succ_nsmul]

omit [Fintype G] in
private lemma orbit_injective (d : G) [NeZero (addOrderOf d)] : Function.Injective (orbit d) := by
  intro i j h
  have he : i.val=j.val := nsmul_injOn_Iio_addOrderOf i.val_lt j.val_lt h
  simpa using congrArg (fun l : ℕ => (l : ZMod (addOrderOf d))) he

private def restrictOrbit (d x : G) (F : Fin 2 → G → ℂ) : State (addOrderOf d) :=
  fun i j => F i (x+orbit d j)

omit [Fintype G] in
private lemma orbit_evolution (a u : ℂ) (d x : G) [NeZero (addOrderOf d)]
    (F : Fin 2 → G → ℂ) (t : ℕ) :
    restrictOrbit d x ((groupStep a u d 0)^[t] F) =
      evolve a u (1:ZMod (addOrderOf d)) 0 t (restrictOrbit d x F) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',evolve,← ih]
    funext i j; fin_cases i <;> simp [restrictOrbit,groupStep,step,orbit_next,add_assoc]

omit [Fintype G] in
private lemma reduction_orbit (a u : ℂ) (d : G) [NeZero (addOrderOf d)] :
    GroupPeriodic a u d 0 ↔ PositionPeriodic a u (1:ZMod (addOrderOf d)) 0 := by
  constructor
  · rintro ⟨T,hT,h⟩
    refine ⟨T,hT,?_⟩
    intro F
    let H : Fin 2 → G → ℂ := fun i => Function.extend (orbit d) (F i) (fun _ => 0)
    have rest : restrictOrbit d 0 H=F := by
      funext i j; simp [restrictOrbit,H,(orbit_injective d).extend_apply]
    have eq := orbit_evolution a u d 0 H T
    rw [h] at eq
    simpa [rest] using eq.symm
  · rintro ⟨T,hT,h⟩
    refine ⟨T,hT,?_⟩
    funext F i x
    have e := orbit_evolution a u d x F T
    rw [h] at e
    simpa [restrictOrbit,orbit] using congrFun (congrFun e i) 0

/-- Complete reduction for any finite abelian position space and any pair of
offsets, preserving which individual coin parameters admit a return. -/
theorem abelian_reduction (a u : ℂ) (p q : G) :
    GroupPeriodic a u p q ↔ Periodic (2*addOrderOf (p-q)) a u := by
  letI : NeZero (addOrderOf (p-q)) := ⟨(addOrderOf_pos _).ne'⟩
  rw [erase_drift,reduction_orbit,offsets_reduction,sub_zero,ZMod.addOrderOf_one]

theorem abelian_classification (p q : G) :
    (∃ a u : ℂ, coinOK a u ∧ mixing a ∧ GroupPeriodic a u p q) ↔ addOrderOf (p-q)≤5 := by
  simp_rw [abelian_reduction]
  change Admits (2*addOrderOf (p-q)) ↔ _
  have h := addOrderOf_pos (p-q)
  rw [cycle_length_iff _ (by omega)]; omega

end
end Revival
