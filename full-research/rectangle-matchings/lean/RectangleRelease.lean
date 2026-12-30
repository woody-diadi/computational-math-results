import CapCount
import ScalarMGF
import Quarter
import OddShort
import OddArea
namespace RectangleRelease
open RectangleExact RectangleEnumeration RectangleTransfer
/-- The manuscript's scalar rational series counts genuine physical optimal domino
matchings of the board, not only abstract matrix paths. No range cutoff. -/
theorem physical_scalar (t k : ℕ) :
    (Fintype.card (Witness (board (4*t+2) (4*t+2+k)) (4*t+2+k)) : ℚ) =
      (((2*t).factorial:ℚ)^2)*PowerSeries.coeff ℚ (k+2) (RectangleScalar.B (2*t+1))⁻¹ := by
  rw [RectangleScalar.scalar_coefficient, RectangleCapCount.count_matrix]
  simp only [Nat.cast_mul,Nat.cast_pow]
  rfl

theorem transpose_board (a b : ℕ) :
    RectangleTranspose.trans (board a b)=board b a := by
  ext p
  rw [RectangleTranspose.mem_trans, RectangleZones.bm, RectangleZones.bm]
  exact and_comm

/-- Swapping the board dimensions preserves every score fibre on labelled cells. -/
theorem transpose_count (a b s : ℕ) :
    Fintype.card (Witness (board a b) s)=Fintype.card (Witness (board b a) s) := by
  simpa only [transpose_board] using RectangleTranspose.count_transpose (board b a) s

/-- The four article cases do cover every positive board after transposition. -/
theorem four_cases {a b : ℕ} (positive : 0<a) (sorted : a≤b) :
    (a%2=1 ∧ b%2=1) ∨ (∃ t, 0<t ∧ a=4*t) ∨
    (∃ t k, a=4*t+2 ∧ b=a+k) ∨ (∃ m s, 0<s ∧ a=2*m+1 ∧ b=2*m+2*s) := by
  by_cases even : a%2=0
  · by_cases q : a%4=0
    · exact .inr (.inl ⟨a/4,by omega,by omega⟩)
    · exact .inr (.inr (.inl ⟨a/4,b-a,by omega,by omega⟩))
  · by_cases bo : b%2=1
    · exact .inl ⟨by omega,bo⟩
    · exact .inr (.inr (.inr ⟨a/2,b/2-a/2,by omega,by omega,by omega⟩))

#print axioms transpose_count
#print axioms four_cases
#print axioms physical_scalar
#print axioms RectangleQuarter.count_four
#print axioms RectangleOddShort.count_odd_short
#print axioms RectangleOddArea.odd_by_odd_no_matching
end RectangleRelease
