import Linewise

namespace RectangleRows
open RectangleExact RectangleLine RectangleResidual RectanglePath

def coord (r c i : ℕ) : Cell := (r+i,c+i)

def row (r c n : ℕ) := (Finset.range n).image (coord r c)

theorem mem_row {r c n} {p : Cell} : p∈row r c n ↔ ∃i<n,p=coord r c i := by
  simp [row,eq_comm]

theorem level_row {r c n} {p : Cell} (h : p∈row r c n) :
    RectangleMatchings.level p=(c:ℤ)-(r:ℤ) := by
  obtain ⟨i,_,rfl⟩ := mem_row.mp h
  simp [coord,RectangleMatchings.level]

theorem row_union {r c n m : ℕ} :
    row r c n ∪ row (r+n) (c+n) m = row r c (n+m) := by
  ext p
  simp only [Finset.mem_union,mem_row]
  constructor
  · rintro (⟨i,hi,rfl⟩|⟨j,hj,rfl⟩)
    · exact ⟨i,by omega,rfl⟩
    · exact ⟨n+j,by omega,by simp [coord,Nat.add_assoc]⟩
  · rintro ⟨i,hi,rfl⟩
    by_cases a : i<n
    · exact .inl ⟨i,a,rfl⟩
    · exact .inr ⟨i-n,by omega,by unfold coord; congr 1 <;> omega⟩

theorem mask_append (r c : ℕ) (xs ys : List Bool) :
    mask r c (xs++ys) =
      mask r c xs ∪ mask (r+xs.length) (c+xs.length) ys := by
  induction xs generalizing r c with
  | nil => simp [mask]
  | cons h xs ih =>
    cases h
    · simp [mask,ih,Nat.add_assoc,Nat.add_comm 1]
    · simp [mask,ih,Nat.add_assoc,Nat.add_comm 1]

theorem empty_mask (r c n : ℕ) : mask r c (List.replicate n false)=row r c n := by
  induction n generalizing r c with
  | zero => simp [mask,row]
  | succ n ih =>
    rw [List.replicate_succ,mask,ih]
    ext p
    simp only [Finset.mem_insert,mem_row]
    constructor
    · rintro (eq|⟨i,hi,rfl⟩)
      · exact ⟨0,by omega,by simpa [coord] using eq⟩
      · exact ⟨i+1,by omega,by unfold coord; congr 1 <;> omega⟩
    · rintro ⟨i,hi,rfl⟩
      cases i with
      | zero => exact .inl (by simp [coord])
      | succ i => exact .inr ⟨i,by omega,by unfold coord; congr 1 <;> omega⟩

theorem erase_site (r c n i : ℕ) (hi : i<n) :
    (row r c n).erase (coord r c i) =
    mask r c (List.replicate i false ++ true :: List.replicate (n-i-1) false) := by
  rw [mask_append,List.length_replicate,mask,empty_mask,empty_mask]
  ext p
  simp only [Finset.mem_erase,Finset.mem_union,mem_row]
  constructor
  · rintro ⟨ne,⟨k,hk,rfl⟩⟩
    by_cases lt : k<i
    · exact .inl ⟨k,lt,rfl⟩
    · have kt : k≠i := by intro eq; exact ne (congrArg (coord r c) eq)
      exact .inr ⟨k-i-1,by omega,by unfold coord; congr 1 <;> omega⟩
  · rintro (⟨k,hk,rfl⟩|⟨j,hj,rfl⟩)
    · exact ⟨fun eq => by have same := congrArg Prod.fst eq; dsimp [coord] at same; omega,
        k,by omega,rfl⟩
    · exact ⟨fun eq => by have same := congrArg Prod.fst eq; dsimp [coord] at same; omega,
        i+1+j,by omega,by unfold coord; congr 1 <;> omega⟩

theorem row_hole (r c n i : ℕ) (hi : i<n) :
    closed ((row r c n).erase (coord r c i)) ↔ i%2=0 ∧ (n-i-1)%2=0 := by
  rw [erase_site r c n i hi,mask_closed,← unique_cover,one_hole]

theorem odd_row_hole (r c m i : ℕ) (hi : i<2*m+1) :
    closed ((row r c (2*m+1)).erase (coord r c i)) ↔ i%2=0 := by
  rw [row_hole r c _ i hi]; omega

#print axioms row_hole
#print axioms odd_row_hole
end RectangleRows
