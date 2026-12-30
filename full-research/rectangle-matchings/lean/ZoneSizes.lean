import Zones
import Mathlib.Algebra.BigOperators.Fin
namespace RectangleZoneSizes
open RectangleExact RectangleRows RectangleTriple RectangleZones RectangleFactors RectangleTripleCount RectangleProduct RectangleLinewise

theorem left_triple {t k} (h : Fin t) :
    piece (Sum.inl (.inl h) : Id t k) = board3 (4*t-(4*h.val+3)) 0 (2*h.val+1) := by
  have u := h.isLt
  ext p
  simp only [piece,Finset.mem_filter,zone,board3,short,mid,large,Finset.mem_union]
  rw [show 2*(2*h.val+1)-1=4*h.val+1 by omega,show 2*(2*h.val+1)=4*h.val+2 by omega,
    show 4*h.val+2+1=4*h.val+3 by omega,
    show 4*t-(4*h.val+3)+2=4*t-(4*h.val+1) by omega,
    show 4*t-(4*h.val+3)+1=4*t-(4*h.val+2) by omega]
  rw [left_row (a:=4*t) (b:=4*t+k) (by omega) (by omega),
      left_row (a:=4*t) (b:=4*t+k) (by omega) (by omega),
      left_row (a:=4*t) (b:=4*t+k) (by omega) (by omega)]
  push_cast
  by_cases hp : p∈board (4*t) (4*t+k)
  · simp [hp]; omega
  · simp [hp]

theorem right_triple {t k} (h : Fin t) :
    piece (Sum.inr (.inr (.inl h)) : Id t k) =
     row 0 (4*t+k-(4*h.val+3)+2) (2*(2*h.val+1)-1) ∪
     row 0 (4*t+k-(4*h.val+3)+1) (2*(2*h.val+1)) ∪
     row 0 (4*t+k-(4*h.val+3)) (2*(2*h.val+1)+1) := by
  have u := h.isLt
  ext p
  simp only [piece,Finset.mem_filter,zone,Finset.mem_union]
  rw [show 2*(2*h.val+1)-1=4*h.val+1 by omega,show 2*(2*h.val+1)=4*h.val+2 by omega,
    show 4*h.val+2+1=4*h.val+3 by omega,
    show 4*t+k-(4*h.val+3)+2=4*t+k-(4*h.val+1) by omega,
    show 4*t+k-(4*h.val+3)+1=4*t+k-(4*h.val+2) by omega]
  rw [right_row (a:=4*t) (b:=4*t+k) (by omega) (by omega),
      right_row (a:=4*t) (b:=4*t+k) (by omega) (by omega),
      right_row (a:=4*t) (b:=4*t+k) (by omega) (by omega)]
  push_cast
  by_cases hp : p∈board (4*t) (4*t+k)
  · simp [hp]; omega
  · simp [hp]

theorem left_single {t k} (h : Fin (t-1)) : piece (Sum.inl (.inr h) : Id t k) =
    row (4*t-(4*h.val+4)) 0 (4*h.val+4) := by
  ext p
  rw [left_row (a:=4*t) (b:=4*t+k) (by omega) (by have:=h.isLt; omega)]
  simp only [piece,Finset.mem_filter,zone]
  push_cast; constructor <;> intro z <;> exact ⟨z.1,by omega⟩

theorem right_single {t k} (h : Fin (t-1)) : piece (Sum.inr (.inr (.inr h)) : Id t k) =
    row 0 (4*t+k-(4*h.val+4)) (4*h.val+4) := by
  ext p
  rw [right_row (a:=4*t) (b:=4*t+k) (by omega) (by have:=h.isLt; omega)]
  simp only [piece,Finset.mem_filter,zone]
  push_cast; constructor <;> intro z <;> exact ⟨z.1,by omega⟩

theorem plain {t k} (v : Fin (k+1)) : piece (Sum.inr (.inl v) : Id t k)=row 0 v (4*t) := by
  ext p
  rw [middle_row (b:=4*t+k) (by have:=v.isLt; omega)]
  exact Finset.mem_filter

def value {t k} : Id t k → ℕ
 | .inl (.inl h) | .inr (.inr (.inl h)) => (2*h.val+1)*(2*h.val+2)
 | _ => 1

theorem piece_value {t k} (z : Id t k) : (winners (piece z)).card=value z := by
  rcases z with (h|h)|(v|(h|h))
  · rw [left_triple,triple_winners _ _ _ (by omega)]; rfl
  · rw [left_single,show 4*h.val+4=2*(2*h.val+2) by omega,even_line_winners]; rfl
  · rw [plain,show 4*t=2*(2*t) by omega,even_line_winners]; rfl
  · rw [right_triple,reflected_ramp _ _ _ (by omega)]; rfl
  · rw [right_single,show 4*h.val+4=2*(2*h.val+2) by omega,even_line_winners]; rfl

private theorem factorial (t : ℕ) :
  (∏ h : Fin t,(2*h.val+1)*(2*h.val+2))=(2*t).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.coe_castSucc,Fin.val_last] at *
    rw [ih,show 2*(t+1)=(2*t+1)+1 by omega,Nat.factorial_succ,Nat.factorial_succ]
    ring

theorem all_piece_product (t k : ℕ) :
    (∏ z : Id t k,(winners (piece z)).card)=((2*t).factorial)^2 := by
  simp only [piece_value]
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp [value,factorial,pow_two]

#print axioms piece_value
#print axioms all_piece_product
end RectangleZoneSizes
