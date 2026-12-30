import Family
import Zones
namespace RectangleGeneralSlabs
open RectangleExact RectangleProduct RectangleFamily RectangleZones

/-- Geometric factorization for an arbitrary finite partition of actual
rectangle cells. It suffices to put both endpoints of every optimal tile of
the rectangle in the same cell-set; no claims about other matchings are used. -/
theorem factor {ι : Type*} [DecidableEq ι] [Fintype ι] {a b : ℕ}
    (F : ι→Finset Cell) (cover : Finset.univ.biUnion F=board a b)
    (disj : ∀i j,i≠j→Disjoint (F i) (F j)) {W}
    (winner : W∈winners (board a b))
    (edges : ∀M∈winners (board a b),∀e∈M,∃i,e.1∈F i ∧ e.2∈F i) :
    (winners (board a b)).card=∏i,(winners (F i)).card := by
  have win : W∈winners (Finset.univ.biUnion F) := by rwa [cover]
  rw [←cover]
  exact count_family F Finset.univ (fun i _ j _ hi=>disj i j hi) win (by
    intro M hw e he
    rw [cover] at hw
    obtain ⟨i,a,b⟩:=edges M hw e he
    exact ⟨i,Finset.mem_univ _,a,b⟩)

end RectangleGeneralSlabs
