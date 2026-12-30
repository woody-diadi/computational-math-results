import Factors
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace RectangleFamily
open RectangleExact RectangleProduct

theorem empty_winner : (winners ∅).card=1 := by
  apply Finset.card_eq_one.mpr
  refine ⟨∅,?_⟩
  ext M
  constructor
  · intro hw
    apply Finset.mem_singleton.mpr
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro e he
    have x := ((win_iff.mp hw).1.1 e he).1
    exact Finset.not_mem_empty _ x
  · intro hm; obtain rfl:=Finset.mem_singleton.mp hm
    apply win_iff.mpr
    refine ⟨⟨by simp,by simp⟩,fun _ _=>by simp [cost]⟩

/-- Any explicitly given finite disjoint decomposition whose seams are avoided by
all whole-board optima contributes the product of the *unrestricted* local counts. -/
theorem count_family {ι : Type*} [DecidableEq ι] (F : ι→Finset Cell) (I : Finset ι)
    (disj : ∀i∈I,∀j∈I,i≠j→ Disjoint (F i) (F j))
    {W : Matching} (w : W∈winners (I.biUnion F))
    (mono : ∀M∈winners (I.biUnion F), ∀e∈M,∃i∈I,e.1∈F i ∧ e.2∈F i) :
    (winners (I.biUnion F)).card=∏i∈I,(winners (F i)).card := by
  classical
  induction I using Finset.induction_on generalizing W with
  | empty => simp [empty_winner]
  | @insert i I out ih =>
    let G := I.biUnion F
    let V := (insert i I).biUnion F
    let f : Mark := fun p => decide (p∈F i)
    have un : V=F i∪G := Finset.biUnion_insert
    have dj : Disjoint (F i) G := by
      apply Finset.disjoint_left.mpr
      intro p hp hi
      obtain ⟨k,hk,pp⟩:=Finset.mem_biUnion.mp hi
      have ni : i≠k := by intro eq; exact out (eq.symm ▸ hk)
      exact Finset.disjoint_left.mp (disj i (Finset.mem_insert_self ..) k (Finset.mem_insert_of_mem hk) ni) hp pp
    have vl : side V f=F i := by
      rw [un]; ext p
      simp only [side,Finset.mem_filter,Finset.mem_union,f,decide_eq_true_eq]
      tauto
    have vr : side V (other f)=G := by
      rw [un]; ext p
      simp only [side,Finset.mem_filter,Finset.mem_union,other,f,Bool.not_eq_true',
        decide_eq_false_iff_not]
      exact ⟨fun ⟨h,n⟩=>h.resolve_left n,fun z=>⟨Or.inr z,fun a=>Finset.disjoint_left.mp dj a z⟩⟩
    have pure : ∀M∈winners V,noCross M f := by
      intro M hm e he
      obtain ⟨k,hk,a,b⟩:=mono M hm e he
      rcases Finset.mem_insert.mp hk with rfl|t
      · simp [f,a,b]
      · have left : e.1∈G := Finset.mem_biUnion.mpr ⟨_,t,a⟩
        have right : e.2∈G := Finset.mem_biUnion.mpr ⟨_,t,b⟩
        have x : e.1∉F i := fun h=>Finset.disjoint_left.mp dj h left
        have y : e.2∉F i := fun h=>Finset.disjoint_left.mp dj h right
        simp [f,x,y]
    have wp:=winning_parts w (pure _ w)
    have ds : ∀a∈I,∀b∈I,a≠b→Disjoint (F a) (F b) :=
      fun a ha b hb=>disj a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
    have small : ∀M∈winners G, ∀e∈M,∃i∈I,e.1∈F i ∧ e.2∈F i := by
      intro M hm e he
      have gh := glue_winners w (pure _ w) wp.1 (vr.symm ▸ hm)
      obtain ⟨k,hk,a,b⟩:=mono _ gh e (Finset.mem_union_right _ he)
      rcases Finset.mem_insert.mp hk with rfl|mem
      · exact False.elim (Finset.disjoint_left.mp dj a ((win_iff.mp hm).1.1 _ he).1)
      · exact ⟨_,mem,a,b⟩
    have outG:=ih ds (vr ▸ wp.2) small
    have fact:=count_product w pure
    change (winners V).card=_
    rw [fact,vl,vr,outG,Finset.prod_insert out]

#print axioms count_family
end RectangleFamily
