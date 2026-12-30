import EvenZones
import Mathlib.Algebra.BigOperators.Fin
namespace RectangleEvenSizes
open RectangleExact RectangleRows RectangleTriple RectangleEvenZones RectangleFactors RectangleTripleCount RectangleProduct RectangleLinewise

theorem left_triple {t k} (h : Fin t) :
    piece k (Sum.inl (.inl h) : RectangleEvenZones.Id t) = board3 ((4*t+2)-(4*h.val+3)) 0 (2*h.val+1) := by
  have u := h.isLt
  ext p
  simp only [piece,Finset.mem_filter,zone,board3,short,mid,large,Finset.mem_union]
  rw [show 2*(2*h.val+1)-1=4*h.val+1 by omega,show 2*(2*h.val+1)=4*h.val+2 by omega,
    show 4*h.val+2+1=4*h.val+3 by omega,
    show (4*t+2)-(4*h.val+3)+2=(4*t+2)-(4*h.val+1) by omega,
    show (4*t+2)-(4*h.val+3)+1=(4*t+2)-(4*h.val+2) by omega]
  rw [RectangleZones.left_row (a:=(4*t+2)) (b:=(4*t+2+k)) (by omega) (by omega),
      RectangleZones.left_row (a:=(4*t+2)) (b:=(4*t+2+k)) (by omega) (by omega),
      RectangleZones.left_row (a:=(4*t+2)) (b:=(4*t+2+k)) (by omega) (by omega)]
  push_cast
  by_cases hp : p∈board ((4*t+2)) ((4*t+2+k))
  · simp [hp]; omega
  · simp [hp]

theorem right_triple {t k} (h : Fin t) :
    piece k (Sum.inr (.inr (.inl h)) : RectangleEvenZones.Id t) =
     row 0 ((4*t+2+k)-(4*h.val+3)+2) (2*(2*h.val+1)-1) ∪
     row 0 ((4*t+2+k)-(4*h.val+3)+1) (2*(2*h.val+1)) ∪
     row 0 ((4*t+2+k)-(4*h.val+3)) (2*(2*h.val+1)+1) := by
  have u := h.isLt
  ext p
  simp only [piece,Finset.mem_filter,zone,Finset.mem_union]
  rw [show 2*(2*h.val+1)-1=4*h.val+1 by omega,show 2*(2*h.val+1)=4*h.val+2 by omega,
    show 4*h.val+2+1=4*h.val+3 by omega,
    show (4*t+2+k)-(4*h.val+3)+2=(4*t+2+k)-(4*h.val+1) by omega,
    show (4*t+2+k)-(4*h.val+3)+1=(4*t+2+k)-(4*h.val+2) by omega]
  rw [RectangleZones.right_row (a:=(4*t+2)) (b:=(4*t+2+k)) (by omega) (by omega),
      RectangleZones.right_row (a:=(4*t+2)) (b:=(4*t+2+k)) (by omega) (by omega),
      RectangleZones.right_row (a:=(4*t+2)) (b:=(4*t+2+k)) (by omega) (by omega)]
  push_cast
  by_cases hp : p∈board ((4*t+2)) ((4*t+2+k))
  · simp [hp]; omega
  · simp [hp]

theorem left_single {t k} (h : Fin t) : piece k (Sum.inl (.inr h) : RectangleEvenZones.Id t) =
    row ((4*t+2)-(4*h.val+4)) 0 (4*h.val+4) := by
  ext p
  rw [RectangleZones.left_row (a:=(4*t+2)) (b:=(4*t+2+k)) (by omega) (by have:=h.isLt; omega)]
  simp only [piece,Finset.mem_filter,zone]
  push_cast; constructor <;> intro z <;> exact ⟨z.1,by omega⟩

theorem right_single {t k} (h : Fin t) : piece k (Sum.inr (.inr (.inr h)) : RectangleEvenZones.Id t) =
    row 0 ((4*t+2+k)-(4*h.val+4)) (4*h.val+4) := by
  ext p
  rw [RectangleZones.right_row (a:=(4*t+2)) (b:=(4*t+2+k)) (by omega) (by have:=h.isLt; omega)]
  simp only [piece,Finset.mem_filter,zone]
  push_cast; constructor <;> intro z <;> exact ⟨z.1,by omega⟩


def cap (m k : ℕ) := (board (2*m) (2*m+k)).filter
    (fun p=>-1≤level p ∧ level p≤(k:ℤ)+1)

def value (t k : ℕ) : RectangleEvenZones.Id t → ℕ
 | .inl (.inl h) | .inr (.inr (.inl h)) => (2*h.val+1)*(2*h.val+2)
 | .inr (.inl _) => (winners (cap (2*t+1) k)).card
 | _ => 1

theorem piece_value {t k} (z : RectangleEvenZones.Id t) : (winners (piece k z)).card=value t k z := by
  rcases z with (h|h)|(v|(h|h))
  · rw [left_triple,triple_winners _ _ _ (by omega)]; rfl
  · rw [left_single,show 4*h.val+4=2*(2*h.val+2) by omega,even_line_winners]; rfl
  · change (winners ((board (4*t+2) (4*t+2+k)).filter _)).card=(winners (cap (2*t+1) k)).card
    simp only [cap,show 2*(2*t+1)=4*t+2 by omega]; rfl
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
    (∏ z : RectangleEvenZones.Id t,(winners (piece k z)).card)=((2*t).factorial)^2*(winners (cap (2*t+1) k)).card := by
  simp only [piece_value]
  rw [Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp [value,factorial,pow_two]
  ring

#print axioms all_piece_product
end RectangleEvenSizes
