import Family
import ZoneSizes
import ZoneFlags

/-! First unrestricted closed-count family of the article. -/
namespace RectangleQuarter
open RectangleExact RectangleProduct RectangleZones RectangleFamily RectangleZoneSizes RectangleZoneFlags
open RectangleCutProduct RectanglePacked RectangleMinimum

theorem winners_four (t k : ℕ) (pos : 0<t) :
    (winners (board (4*t) (4*t+k))).card=((2*t).factorial)^2 := by
  let F:=piece (t:=t) (k:=k)
  have whole : Finset.univ.biUnion F=board (4*t) (4*t+k) := piece_cover t k pos
  have even : ((4*t)*(4*t+k))%2=0 := by rw [Nat.mul_assoc]; omega
  have ref:=genuine_optimum (by omega : 0<4*t) (by omega : 4*t≤4*t+k) even
  have eq := count_family F Finset.univ (fun _ _ _ _ ne=>piece_disj pos ne) (whole.symm ▸ ref)
    (fun M hm e he=>by
      have ⟨z,p,q⟩:=every_optimal_edge pos (whole ▸ hm) he
      exact ⟨z,Finset.mem_univ _,p,q⟩)
  rw [whole] at eq
  exact eq.trans (all_piece_product t k)

theorem count_four {t b : ℕ} (pos : 0<t) (hb : 4*t≤b) :
    Fintype.card (Witness (board (4*t) b) (4*t))=((2*t).factorial)^2 := by
  have ar : ((4*t)*b)%2=0 := by rw [Nat.mul_assoc]; omega
  have all := RectangleCutCounts.even_short_forced (2*t) b (by omega) (by omega)
  rw [show 2*(2*t)=4*t by omega] at all
  simp only [show 2*t%2=0 by omega, if_true] at all
  have eq : fibre (board (4*t) b) (4*t)=winners (board (4*t) b) := by
    ext s
    constructor
    · intro h
      obtain ⟨p,c⟩:=Finset.mem_filter.mp h
      refine win_iff.mpr ⟨(mem_solutions ..).mp p,?_⟩
      intro M hM
      have lower:=all_cost_lower hM
      rw [all] at lower
      exact c ▸ lower
    · intro h
      have sc:=winner_cost (by omega) hb ar h
      exact Finset.mem_filter.mpr ⟨(mem_solutions ..).mpr (win_iff.mp h).1,sc.trans all⟩
  rw [←exact_count,eq]
  have h:=winners_four t (b-4*t) pos
  rwa [show 4*t+(b-4*t)=b by omega] at h

#print axioms count_four
end RectangleQuarter
