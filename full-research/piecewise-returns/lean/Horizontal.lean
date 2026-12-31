import PiecewiseReturns

/-! Horizontal sections of the actual integer orbit. For each natural height h
  a full explicitly indexed sequence of distinct orbit points lies at height h.
  No polynomial separation or density hypothesis is used. -/
namespace PiecewiseReturns

def sliceTime (h i : Nat) : Nat :=
  (i+h+1)*(i+h+1) + (i+2*h+1)

theorem slice_coords (h i : Nat) :
    2*(orbit (sliceTime h i)).1 = -↑((i+2*h+1)*(i+2)) ∧
    (orbit (sliceTime h i)).2 = (h : Int) := by
  have hh := block (i+h+1) (orbit_square _) (i+2*h+1) (by omega) (by omega)
  have hd : 2*(i+h+1)+1-(i+2*h+1) = i+2 := by omega
  rw [hd] at hh
  change _ ∧ (orbit ((i+h+1)*(i+h+1)+(i+2*h+1))).2 = _
  exact ⟨hh.1, by rw [hh.2]; omega⟩

theorem slice_strict (h : Nat) {i j : Nat} (lt : i < j) :
    (orbit (sliceTime h j)).1 < (orbit (sliceTime h i)).1 := by
  have a := (slice_coords h i).1
  have b := (slice_coords h j).1
  have up : (i+2*h+1)*(i+2) < (j+2*h+1)*(j+2) := by
    exact Nat.lt_of_lt_of_le
      (Nat.mul_lt_mul_of_pos_right (show i+2*h+1<j+2*h+1 by omega) (by omega))
      (Nat.mul_le_mul_left _ (by omega))
  omega

theorem slice_injective (h i j : Nat)
    (e : (orbit (sliceTime h i)).1 = (orbit (sliceTime h j)).1) : i=j := by
  by_cases lt : i < j
  · have := slice_strict h lt; omega
  · by_cases gt : j<i
    · have := slice_strict h gt; omega
    · omega

end PiecewiseReturns
