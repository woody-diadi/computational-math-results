import GeneralSlabs
import OddSizes
import OddFlags

namespace RectangleOddShort
open RectangleExact RectangleProduct RectangleOddZones RectangleOddSizes RectangleOddFlags
open RectangleCutProduct RectanglePacked RectangleGeneralSlabs

theorem winners_eps (t ε s : ℕ) (bit : ε≤1) (pos : 0<s) :
    (winners (board (4*t+2*ε+1) (4*t+2*ε+2*s))).card=
        ((2*(t+ε)).factorial)^2*(2*t+ε+1)^(s-ε) := by
  let a:=4*t+2*ε+1
  let b:=4*t+2*ε+2*s
  have ab : a*b=2*(a*(2*t+ε+s)) := by dsimp [a,b]; ring
  have even : (a*b)%2=0 := by rw [ab]; omega
  have g := genuine_optimum (by dsimp [a]; omega : 0<a) (by dsimp [a,b]; omega : a≤b) even
  exact (factor piece (piece_cover t ε s bit pos) (fun _ _ ne=>piece_disj bit pos ne)
    g (fun _ w _ h=>every_optimal_edge bit pos w h)).trans (all_piece_product t ε s bit pos)

private theorem simpl_count (t ε s : ℕ) (bit : ε≤1) (pos : 0<s) :
    ((2*(t+ε)).factorial)^2*(2*t+ε+1)^(s-ε)=
      ((2*t+ε).factorial)^2*(2*t+ε+1)^(s+ε) := by
  rcases (show ε=0 ∨ ε=1 by omega) with rfl|rfl
  · simp
  · simp only [show 2*(t+1)=(2*t+1)+1 by omega,Nat.factorial_succ (2*t+1)]
    rw [show s+1=(s-1)+2 by omega,pow_add]
    ring

/-- Exact count of all real labelled domino matchings attaining the minimum,
including one-row boards. No restrictions on m or upper bound on s. -/
theorem count_odd_short (m s : ℕ) (pos : 0<s) :
    Fintype.card (Witness (board (2*m+1) (2*m+2*s)) (2*m+s+m%2))=
      (m.factorial)^2*(m+1)^(s+m%2) := by
  have ar : ((2*m+1)*(2*m+2*s))%2=0 := by
    rw [show (2*m+1)*(2*m+2*s)=2*((2*m+1)*(m+s)) by ring]; omega
  have all := RectangleCutCounts.odd_short_forced m s pos
  have eq : fibre (board (2*m+1) (2*m+2*s)) (2*m+s+m%2)=winners (board (2*m+1) (2*m+2*s)) := by
    ext S
    constructor
    · intro h
      obtain ⟨p,c⟩:=Finset.mem_filter.mp h
      refine win_iff.mpr ⟨(mem_solutions ..).mp p,?_⟩
      intro M hM
      have lower:=all_cost_lower hM
      rw [all] at lower
      exact c ▸ lower
    · intro h
      have sc:=winner_cost (by omega) (by omega) ar h
      exact Finset.mem_filter.mpr ⟨(mem_solutions ..).mpr (win_iff.mp h).1,sc.trans all⟩
  rw [←exact_count,eq]
  have bit : m%2≤1 := by omega
  have g := (winners_eps (m/2) (m%2) s bit pos).trans (simpl_count (m/2) (m%2) s bit pos)
  rw [show 4*(m/2)+2*(m%2)+1=2*m+1 by omega,show 4*(m/2)+2*(m%2)+2*s=2*m+2*s by omega,
    show 2*(m/2)+m%2=m by omega] at g
  exact g

#print axioms count_odd_short
end RectangleOddShort
