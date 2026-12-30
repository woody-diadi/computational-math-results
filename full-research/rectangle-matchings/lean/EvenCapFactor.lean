import GeneralSlabs
import EvenSizes
import EvenFlags
import CapGeometry

namespace RectangleEvenCapFactor
open RectangleExact RectangleProduct RectangleGeneralSlabs RectangleCutProduct RectanglePacked
open RectangleEvenZones RectangleEvenSizes RectangleEvenFlags

/-- All exterior corners have been counted on the real board. Exactly one
middle subboard remains, with k+1 full diagonals and two shorter adjacent
ones. Its matching count is a mathematical object, not a postulated factor. -/
theorem winners_factor (t k : ℕ) :
    (winners (board (4*t+2) (4*t+2+k))).card=
      ((2*t).factorial)^2*(winners (RectangleCapGeometry.cap (2*t+1) k)).card := by
  let a:=4*t+2
  let b:=4*t+2+k
  have ar : a*b=2*((2*t+1)*b) := by dsimp [a,b]; ring
  have even : (a*b)%2=0 := by rw [ar]; omega
  have g:=genuine_optimum (by dsimp [a]; omega : 0<a) (by dsimp [a,b]; omega : a≤b) even
  exact (factor (piece k) (piece_cover t k) (fun _ _ ne=>piece_disj ne)
    g (fun _ w _ h=>every_optimal_edge w h)).trans (all_piece_product t k)

theorem count_factor (t k : ℕ) :
    Fintype.card (Witness (board (4*t+2) (4*t+2+k)) (4*t+2+k)) =
      ((2*t).factorial)^2*(winners (RectangleCapGeometry.cap (2*t+1) k)).card := by
  let a:=4*t+2
  let b:=4*t+2+k
  have ar : a*b=2*((2*t+1)*b) := by dsimp [a,b]; ring
  have even : (a*b)%2=0 := by rw [ar]; omega
  have eq := RectangleCutCounts.even_short_forced (2*t+1) b (by omega) (by dsimp [b]; omega)
  rw [show 2*(2*t+1)=a by dsimp [a]; omega,
     if_neg (by omega : ¬(2*t+1)%2=0)] at eq
  have fi : fibre (board a b) b=winners (board a b) := by
    ext S
    constructor
    · intro h
      obtain ⟨p,c⟩:=Finset.mem_filter.mp h
      refine win_iff.mpr ⟨(mem_solutions ..).mp p,?_⟩
      intro M hM
      have lo:=all_cost_lower hM
      rw [eq] at lo
      exact c ▸ lo
    · intro h
      have sc:=winner_cost (by dsimp [a]; omega) (by dsimp [a,b]; omega) even h
      exact Finset.mem_filter.mpr ⟨(mem_solutions ..).mpr (win_iff.mp h).1,sc.trans eq⟩
  rw [←exact_count,fi]
  exact winners_factor t k

#print axioms count_factor
end RectangleEvenCapFactor
