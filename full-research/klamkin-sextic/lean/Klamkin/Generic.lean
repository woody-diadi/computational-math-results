import Klamkin.Certificate

namespace Klamkin.Certificate
private theorem foldP0 (i j : Nat) (h : i+j ≤ 5) : measure 0 (fun n => aP n i j) = scale 0 * target 0 i j := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rowP0.1
    · exact rowP0.2.1
    · exact rowP0.2.2.1
    · exact rowP0.2.2.2.1
    · exact rowP0.2.2.2.2.1
    · exact rowP0.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · exact rowP0.2.2.2.2.2.2.1
    · exact rowP0.2.2.2.2.2.2.2.1
    · exact rowP0.2.2.2.2.2.2.2.2.1
    · exact rowP0.2.2.2.2.2.2.2.2.2.1
    · exact rowP0.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact rowP0.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP0.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact rowP0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact rowP0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · have hj : j = 0 := by omega
    subst j
    exact rowP0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem foldP1 (i j : Nat) (h : i+j ≤ 5) : measure 1 (fun n => aP n i j) = scale 1 * target 1 i j := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rowP1.1
    · exact rowP1.2.1
    · exact rowP1.2.2.1
    · exact rowP1.2.2.2.1
    · exact rowP1.2.2.2.2.1
    · exact rowP1.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · exact rowP1.2.2.2.2.2.2.1
    · exact rowP1.2.2.2.2.2.2.2.1
    · exact rowP1.2.2.2.2.2.2.2.2.1
    · exact rowP1.2.2.2.2.2.2.2.2.2.1
    · exact rowP1.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact rowP1.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP1.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact rowP1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact rowP1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · have hj : j = 0 := by omega
    subst j
    exact rowP1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem foldP2 (i j : Nat) (h : i+j ≤ 5) : measure 2 (fun n => aP n i j) = scale 2 * target 2 i j := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rowP2.1
    · exact rowP2.2.1
    · exact rowP2.2.2.1
    · exact rowP2.2.2.2.1
    · exact rowP2.2.2.2.2.1
    · exact rowP2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · exact rowP2.2.2.2.2.2.2.1
    · exact rowP2.2.2.2.2.2.2.2.1
    · exact rowP2.2.2.2.2.2.2.2.2.1
    · exact rowP2.2.2.2.2.2.2.2.2.2.1
    · exact rowP2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact rowP2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact rowP2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact rowP2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · have hj : j = 0 := by omega
    subst j
    exact rowP2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem foldP3 (i j : Nat) (h : i+j ≤ 5) : measure 3 (fun n => aP n i j) = scale 3 * target 3 i j := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rowP3.1
    · exact rowP3.2.1
    · exact rowP3.2.2.1
    · exact rowP3.2.2.2.1
    · exact rowP3.2.2.2.2.1
    · exact rowP3.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · exact rowP3.2.2.2.2.2.2.1
    · exact rowP3.2.2.2.2.2.2.2.1
    · exact rowP3.2.2.2.2.2.2.2.2.1
    · exact rowP3.2.2.2.2.2.2.2.2.2.1
    · exact rowP3.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact rowP3.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP3.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact rowP3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact rowP3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · have hj : j = 0 := by omega
    subst j
    exact rowP3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem foldP4 (i j : Nat) (h : i+j ≤ 5) : measure 4 (fun n => aP n i j) = scale 4 * target 4 i j := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rowP4.1
    · exact rowP4.2.1
    · exact rowP4.2.2.1
    · exact rowP4.2.2.2.1
    · exact rowP4.2.2.2.2.1
    · exact rowP4.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · exact rowP4.2.2.2.2.2.2.1
    · exact rowP4.2.2.2.2.2.2.2.1
    · exact rowP4.2.2.2.2.2.2.2.2.1
    · exact rowP4.2.2.2.2.2.2.2.2.2.1
    · exact rowP4.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact rowP4.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP4.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact rowP4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact rowP4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowP4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · have hj : j = 0 := by omega
    subst j
    exact rowP4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem measuredP (k : Fin 5) (i j : Nat) (h : i+j ≤ 5) :
    measure k (fun n => aP n i j) = scale k * target k i j :=
  match k with
  | 0 => foldP0 i j h
  | 1 => foldP1 i j h
  | 2 => foldP2 i j h
  | 3 => foldP3 i j h
  | 4 => foldP4 i j h
private theorem foldQ0 (i j : Nat) (h : i+j ≤ 5) : measure 0 (fun n => aQ n i j) = 0 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rowQ0.1
    · exact rowQ0.2.1
    · exact rowQ0.2.2.1
    · exact rowQ0.2.2.2.1
    · exact rowQ0.2.2.2.2.1
    · exact rowQ0.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · exact rowQ0.2.2.2.2.2.2.1
    · exact rowQ0.2.2.2.2.2.2.2.1
    · exact rowQ0.2.2.2.2.2.2.2.2.1
    · exact rowQ0.2.2.2.2.2.2.2.2.2.1
    · exact rowQ0.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact rowQ0.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ0.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact rowQ0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact rowQ0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · have hj : j = 0 := by omega
    subst j
    exact rowQ0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem foldQ1 (i j : Nat) (h : i+j ≤ 5) : measure 1 (fun n => aQ n i j) = 0 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rowQ1.1
    · exact rowQ1.2.1
    · exact rowQ1.2.2.1
    · exact rowQ1.2.2.2.1
    · exact rowQ1.2.2.2.2.1
    · exact rowQ1.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · exact rowQ1.2.2.2.2.2.2.1
    · exact rowQ1.2.2.2.2.2.2.2.1
    · exact rowQ1.2.2.2.2.2.2.2.2.1
    · exact rowQ1.2.2.2.2.2.2.2.2.2.1
    · exact rowQ1.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact rowQ1.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ1.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact rowQ1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact rowQ1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · have hj : j = 0 := by omega
    subst j
    exact rowQ1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem foldQ2 (i j : Nat) (h : i+j ≤ 5) : measure 2 (fun n => aQ n i j) = 0 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rowQ2.1
    · exact rowQ2.2.1
    · exact rowQ2.2.2.1
    · exact rowQ2.2.2.2.1
    · exact rowQ2.2.2.2.2.1
    · exact rowQ2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · exact rowQ2.2.2.2.2.2.2.1
    · exact rowQ2.2.2.2.2.2.2.2.1
    · exact rowQ2.2.2.2.2.2.2.2.2.1
    · exact rowQ2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact rowQ2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact rowQ2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact rowQ2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · have hj : j = 0 := by omega
    subst j
    exact rowQ2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem foldQ3 (i j : Nat) (h : i+j ≤ 5) : measure 3 (fun n => aQ n i j) = 0 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rowQ3.1
    · exact rowQ3.2.1
    · exact rowQ3.2.2.1
    · exact rowQ3.2.2.2.1
    · exact rowQ3.2.2.2.2.1
    · exact rowQ3.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · exact rowQ3.2.2.2.2.2.2.1
    · exact rowQ3.2.2.2.2.2.2.2.1
    · exact rowQ3.2.2.2.2.2.2.2.2.1
    · exact rowQ3.2.2.2.2.2.2.2.2.2.1
    · exact rowQ3.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact rowQ3.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ3.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ3.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact rowQ3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact rowQ3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · have hj : j = 0 := by omega
    subst j
    exact rowQ3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
private theorem foldQ4 (i j : Nat) (h : i+j ≤ 5) : measure 4 (fun n => aQ n i j) = 0 := by
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5) with rfl | rfl | rfl | rfl | rfl | rfl
    · exact rowQ4.1
    · exact rowQ4.2.1
    · exact rowQ4.2.2.1
    · exact rowQ4.2.2.2.1
    · exact rowQ4.2.2.2.2.1
    · exact rowQ4.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4) with rfl | rfl | rfl | rfl | rfl
    · exact rowQ4.2.2.2.2.2.2.1
    · exact rowQ4.2.2.2.2.2.2.2.1
    · exact rowQ4.2.2.2.2.2.2.2.2.1
    · exact rowQ4.2.2.2.2.2.2.2.2.2.1
    · exact rowQ4.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl
    · exact rowQ4.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ4.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ4.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · exact rowQ4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact rowQ4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact rowQ4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  · have hj : j = 0 := by omega
    subst j
    exact rowQ4.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
theorem measuredQ (k : Fin 5) (i j : Nat) (h : i+j ≤ 5) :
    measure k (fun n => aQ n i j) = 0 :=
  match k with
  | 0 => foldQ0 i j h
  | 1 => foldQ1 i j h
  | 2 => foldQ2 i j h
  | 3 => foldQ3 i j h
  | 4 => foldQ4 i j h
end Klamkin.Certificate
