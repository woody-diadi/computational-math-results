import TripleCount
import Transpose
import Mathlib.Data.Nat.Factorial.Basic

namespace RectangleFactors
open RectangleExact RectangleRows RectangleLine RectanglePath RectangleResidual
open RectangleLinewise RectangleEnumeration RectangleProduct RectangleTriple RectangleTripleCount RectangleTranspose

theorem even_line_winners (r c m : ℕ) : (winners (row r c (2*m))).card=1 := by
  let V:=row r c (2*m)
  have closedV : closed V := by
    change closed (row ..)
    rw [←empty_mask,mask_closed,←unique_cover,no_holes]
    omega
  obtain ⟨M,⟨ph,empty⟩,uq⟩:=shots_uniq closedV
  have zero : cost M=0 := by change (straightSet M).card=0; simp [empty]
  have diag {T : Matching} (p : Physical V T) : straightSet T=∅ := by
    apply Finset.eq_empty_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨et,st⟩:=Finset.mem_filter.mp he
    have ⟨sp,tp,fw⟩:=p.1 e et
    have eq : level e.1=level e.2 := (level_row sp).trans (level_row tp).symm
    obtain ⟨⟨i,j⟩,⟨k,l⟩⟩:=e
    simp only [level,RectangleMatchings.level,isStraight,Fwd] at eq st fw
    omega
  apply Finset.card_eq_one.mpr
  refine ⟨M,?_⟩
  ext T
  constructor
  · intro h
    have p:=(win_iff.mp h).1
    exact Finset.mem_singleton.mpr (uq T ⟨p,diag p⟩)
  · intro h
    obtain rfl:=Finset.mem_singleton.mp h
    exact win_iff.mpr ⟨ph,fun Q _=>by rw [zero]; omega⟩

theorem reflected_ramp (r c j : ℕ) (pos : 0<j) :
    (winners (row c (r+2) (2*j-1) ∪ row c (r+1) (2*j) ∪ row c r (2*j+1))).card=j*(j+1) := by
  have eq : trans (board3 r c j)=row c (r+2) (2*j-1) ∪ row c (r+1) (2*j) ∪ row c r (2*j+1) := by
    unfold board3
    rw [show ∀ P Q : Finset Cell,trans (P∪Q)=trans P∪trans Q from fun P Q=>Finset.image_union P Q]
    rw [show ∀ P Q : Finset Cell,trans (P∪Q)=trans P∪trans Q from fun P Q=>Finset.image_union P Q]
    unfold short mid large
    rw [row_trans,row_trans,row_trans]
  rw [←eq,winners_transpose,triple_winners r c j pos]

/-- Multiplying the *actual* ramp triple counts through lengths 2,6,10,...
gives (2t)!, independent of all translation parameters. -/
theorem ramp_product (r c t : ℕ) :
    (∏ h∈Finset.range t,(winners (board3 r c (2*h+1))).card)=(2*t).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.prod_range_succ,ih,triple_winners _ _ _ (by omega),show 2*(t+1)=(2*t+1)+1 by omega,
      Nat.factorial_succ,Nat.factorial_succ]
    ac_rfl

#print axioms even_line_winners
#print axioms reflected_ramp
#print axioms ramp_product
end RectangleFactors
