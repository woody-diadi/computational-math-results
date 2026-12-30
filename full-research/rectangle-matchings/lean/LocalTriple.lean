import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Path

/-! The parameter count in a single isolated ramp triple, with actual ordered
positions for both holes and unique compatible even neighbor choices. This
does not presume that all rectangular matchings split into those triples. -/
namespace RectangleLocalTriple

/-- Left and right, in increasing order along the middle path, before
assigning which interfaces receive which hole. -/
abbrev Holes (j : ℕ) := {u : Fin (2*j) × Fin (2*j) //
    u.1.val < u.2.val ∧ u.1.val % 2 = 0 ∧ u.2.val % 2 = 1}
abbrev Triangle (j : ℕ) := (k : Fin j) × Fin (k.val + 1)

def holesEquiv (j : ℕ) : Holes j ≃ Triangle j where
  toFun x :=
    ⟨⟨x.val.2.val/2,by have := x.val.2.isLt; omega⟩,
      ⟨x.val.1.val/2,by dsimp; have := x.property; omega⟩⟩
  invFun x := ⟨(⟨2*x.2.val,by have := x.1.isLt; have := x.2.isLt; omega⟩,
               ⟨2*x.1.val+1,by have := x.1.isLt; omega⟩),
               by have := x.2.isLt; dsimp; omega⟩
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> dsimp
    · have := x.property.2.1; omega
    · have := x.property.2.2; omega
  right_inv x := by
    obtain ⟨⟨k,hk⟩,⟨i,hi⟩⟩ := x
    simp [show (2*k+1)/2=k by omega]
    apply (Fin.heq_ext_iff (by omega)).mpr
    rfl

private theorem tri_sum (j : ℕ) : 2*(∑ k : Fin j, (k.val+1)) = j*(j+1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.coe_castSucc,Fin.val_last,Nat.mul_add]
    rw [ih]
    ring

theorem holes_count (j : ℕ) : 2 * Fintype.card (Holes j) = j*(j+1) := by
  rw [Fintype.card_congr (holesEquiv j)]
  simpa [Triangle,Fintype.card_sigma] using tri_sum j

/-- Label the two distinct boundary interfaces (left/right). -/
theorem assigned_holes_count (j : ℕ) :
    Fintype.card (Bool × Holes j) = j*(j+1) := by
  rw [Fintype.card_prod,Fintype.card_bool,holes_count]

theorem shorter_neighbor {j h : ℕ} (hh : h<2*j) :
  ∃! k : ℕ, k<2*j-1 ∧ k%2=0 ∧ (k=h ∨ k+1=h) := by
  refine ⟨2*(h/2),?_,?_⟩
  · omega
  · rintro x ⟨_,a,b⟩; omega

theorem longer_neighbor {j h : ℕ} (hh : h<2*j) :
  ∃! k : ℕ, k<2*j+1 ∧ k%2=0 ∧ (k=h ∨ k=h+1) := by
  refine ⟨2*((h+1)/2),?_,?_⟩
  · omega
  · rintro x ⟨_,a,b⟩; omega

/-- Genuine path completion with holes at exactly the coordinates in Holes j. -/
theorem holes_realizable {j : ℕ} (x : Holes j) :
    let i := x.val.1.val
    let k := x.val.2.val
    ∃! es, RectanglePath.cover false (List.replicate i false ++ true ::
      (List.replicate (k-i-1) false ++ true :: List.replicate (2*j-k-1) false)) es = true := by
  dsimp
  rw [RectanglePath.two_holes]
  have := x.property
  have := x.val.2.isLt
  omega

#print axioms assigned_holes_count
#print axioms shorter_neighbor
#print axioms longer_neighbor
#print axioms holes_realizable
end RectangleLocalTriple
