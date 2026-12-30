import Rows
namespace RectangleTwo
open RectangleExact RectangleRows RectangleLine RectanglePath RectangleResidual

theorem erase_pair (r c n i k : ℕ) (ik : i<k) (kn : k<n) :
    ((row r c n).erase (coord r c i)).erase (coord r c k) =
    mask r c (List.replicate i false ++ true :: (List.replicate (k-i-1) false ++
      true :: List.replicate (n-k-1) false)) := by
  rw [mask_append,List.length_replicate,mask,mask_append,List.length_replicate,mask,
      empty_mask,empty_mask,empty_mask]
  ext p
  simp only [Finset.mem_erase,Finset.mem_union,mem_row]
  constructor
  · rintro ⟨nk,ni,⟨h,hh,rfl⟩⟩
    by_cases a : h<i
    · exact .inl ⟨h,a,rfl⟩
    have d₁ : h≠i := by intro z; exact ni (congrArg (coord r c) z)
    have d₂ : h≠k := by intro z; exact nk (congrArg (coord r c) z)
    by_cases b : h<k
    · exact .inr (.inl ⟨h-i-1,by omega,by unfold coord; congr 1 <;> omega⟩)
    · exact .inr (.inr ⟨h-k-1,by omega,by unfold coord; congr 1 <;> omega⟩)
  · rintro (⟨j,hj,rfl⟩|⟨j,hj,rfl⟩|⟨j,hj,rfl⟩)
    · refine ⟨?_,?_,j,by omega,rfl⟩ <;>
        (intro eq; have v := congrArg Prod.fst eq; dsimp [coord] at v; omega)
    · refine ⟨?_,?_,i+1+j,by omega,by unfold coord; congr 1 <;> omega⟩ <;>
        (intro eq; have v := congrArg Prod.fst eq; dsimp [coord] at v; omega)
    · refine ⟨?_,?_,k+1+j,by omega,by unfold coord; congr 1 <;> omega⟩ <;>
        (intro eq; have v := congrArg Prod.fst eq; dsimp [coord] at v; omega)

theorem even_row_holes (r c j : ℕ) {i k : ℕ} (ik : i<k) (kh : k<2*j) :
  closed (((row r c (2*j)).erase (coord r c i)).erase (coord r c k)) ↔
    i%2=0 ∧ k%2=1 := by
  rw [erase_pair r c _ i k ik kh,mask_closed,←unique_cover,two_holes]; omega

#print axioms even_row_holes
end RectangleTwo
