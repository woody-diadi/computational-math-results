import OddZones
import Pair
import Mathlib.Algebra.BigOperators.Fin
namespace RectangleOddSizes
open RectangleExact RectangleRows RectangleTriple RectangleOddZones RectangleFactors RectangleTripleCount RectangleProduct RectangleLinewise

theorem left_triple {t ε s} (bit : ε≤1) (pos : 0<s) (h : Fin (t+ε)) :
    piece (Sum.inl (.inl h) : Id t ε s) = board3 ((4*t+2*ε+1)-(4*h.val+3)) 0 (2*h.val+1) := by
  have u := h.isLt
  ext p
  simp only [piece,Finset.mem_filter,zone,board3,short,mid,large,Finset.mem_union]
  rw [show 2*(2*h.val+1)-1=4*h.val+1 by omega,show 2*(2*h.val+1)=4*h.val+2 by omega,
    show 4*h.val+2+1=4*h.val+3 by omega,
    show (4*t+2*ε+1)-(4*h.val+3)+2=(4*t+2*ε+1)-(4*h.val+1) by omega,
    show (4*t+2*ε+1)-(4*h.val+3)+1=(4*t+2*ε+1)-(4*h.val+2) by omega]
  rw [RectangleZones.left_row (a:=(4*t+2*ε+1)) (b:=(4*t+2*ε+2*s)) (by omega) (by omega),
      RectangleZones.left_row (a:=(4*t+2*ε+1)) (b:=(4*t+2*ε+2*s)) (by omega) (by omega),
      RectangleZones.left_row (a:=(4*t+2*ε+1)) (b:=(4*t+2*ε+2*s)) (by omega) (by omega)]
  push_cast
  by_cases hp : p∈board ((4*t+2*ε+1)) ((4*t+2*ε+2*s))
  · simp [hp]; omega
  · simp [hp]

theorem right_triple {t ε s} (bit : ε≤1) (pos : 0<s) (h : Fin (t+ε)) :
    piece (Sum.inr (.inr (.inl h)) : Id t ε s) =
     row 0 ((4*t+2*ε+2*s)-(4*h.val+3)+2) (2*(2*h.val+1)-1) ∪
     row 0 ((4*t+2*ε+2*s)-(4*h.val+3)+1) (2*(2*h.val+1)) ∪
     row 0 ((4*t+2*ε+2*s)-(4*h.val+3)) (2*(2*h.val+1)+1) := by
  have u := h.isLt
  ext p
  simp only [piece,Finset.mem_filter,zone,Finset.mem_union]
  rw [show 2*(2*h.val+1)-1=4*h.val+1 by omega,show 2*(2*h.val+1)=4*h.val+2 by omega,
    show 4*h.val+2+1=4*h.val+3 by omega,
    show (4*t+2*ε+2*s)-(4*h.val+3)+2=(4*t+2*ε+2*s)-(4*h.val+1) by omega,
    show (4*t+2*ε+2*s)-(4*h.val+3)+1=(4*t+2*ε+2*s)-(4*h.val+2) by omega]
  rw [RectangleZones.right_row (a:=(4*t+2*ε+1)) (b:=(4*t+2*ε+2*s)) (by omega) (by omega),
      RectangleZones.right_row (a:=(4*t+2*ε+1)) (b:=(4*t+2*ε+2*s)) (by omega) (by omega),
      RectangleZones.right_row (a:=(4*t+2*ε+1)) (b:=(4*t+2*ε+2*s)) (by omega) (by omega)]
  push_cast
  by_cases hp : p∈board ((4*t+2*ε+1)) ((4*t+2*ε+2*s))
  · simp [hp]; omega
  · simp [hp]

theorem left_single {t ε s} (pos : 0<s) (h : Fin t) : piece (Sum.inl (.inr h) : Id t ε s) =
    row ((4*t+2*ε+1)-(4*h.val+4)) 0 (4*h.val+4) := by
  ext p
  rw [RectangleZones.left_row (a:=(4*t+2*ε+1)) (b:=(4*t+2*ε+2*s)) (by omega) (by have:=h.isLt; omega)]
  simp only [piece,Finset.mem_filter,zone]
  push_cast; constructor <;> intro z <;> exact ⟨z.1,by omega⟩

theorem right_single {t ε s} (pos : 0<s) (h : Fin t) : piece (Sum.inr (.inr (.inr h)) : Id t ε s) =
    row 0 ((4*t+2*ε+2*s)-(4*h.val+4)) (4*h.val+4) := by
  ext p
  rw [RectangleZones.right_row (a:=(4*t+2*ε+1)) (b:=(4*t+2*ε+2*s)) (by omega) (by have:=h.isLt; omega)]
  simp only [piece,Finset.mem_filter,zone]
  push_cast; constructor <;> intro z <;> exact ⟨z.1,by omega⟩


theorem center {t ε s} (v : Fin (s-ε)) : piece (Sum.inr (.inl v) : Id t ε s)=
    RectanglePair.strip 0 (ε+2*v.val) (4*t+2*ε+1) := by
  have u:=v.isLt
  ext p
  rw [RectanglePair.strip,Finset.mem_union,RectangleZones.middle_row (b:=(4*t+2*ε+2*s)) (by omega),
      RectangleZones.middle_row (b:=(4*t+2*ε+2*s)) (by omega)]
  simp only [piece,Finset.mem_filter,zone]
  push_cast
  by_cases hp : p∈board (4*t+2*ε+1) (4*t+2*ε+2*s)
  · simp [hp]; omega
  · simp [hp]

def value {t ε s} : Id t ε s → ℕ
 | .inl (.inl h) | .inr (.inr (.inl h)) => (2*h.val+1)*(2*h.val+2)
 | .inr (.inl _) => 2*t+ε+1
 | _ => 1

theorem piece_value {t ε s} (bit : ε≤1) (pos : 0<s) (z : Id t ε s) : (winners (piece z)).card=value z := by
  rcases z with (h|h)|(v|(h|h))
  · rw [left_triple bit pos,triple_winners _ _ _ (by omega)]; rfl
  · rw [left_single pos,show 4*h.val+4=2*(2*h.val+2) by omega,even_line_winners]; rfl
  · rw [center,show 4*t+2*ε+1=2*(2*t+ε)+1 by omega, RectanglePair.plateau_pair_winners]; rfl
  · rw [right_triple bit pos,reflected_ramp _ _ _ (by omega)]; rfl
  · rw [right_single pos,show 4*h.val+4=2*(2*h.val+2) by omega,even_line_winners]; rfl
private theorem factorial (t : ℕ) :
  (∏ h : Fin t,(2*h.val+1)*(2*h.val+2))=(2*t).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.coe_castSucc,Fin.val_last] at *
    rw [ih,show 2*(t+1)=(2*t+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
    ring


theorem all_piece_product (t ε s : ℕ) (bit : ε≤1) (pos : 0<s) :
    (∏ z : Id t ε s,(winners (piece z)).card)=((2*(t+ε)).factorial)^2*(2*t+ε+1)^(s-ε) := by
  simp only [piece_value bit pos]
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp [value,factorial,pow_two]
  ring

#print axioms all_piece_product
end RectangleOddSizes
