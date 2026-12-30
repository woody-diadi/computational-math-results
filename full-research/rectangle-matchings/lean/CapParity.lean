import CapGeometry
import AnyParity

namespace RectangleCapParity
open RectangleExact RectangleRows RectangleCapGeometry RectangleLinewise RectangleAnyParity

def prefixBoard (m k : ℕ) (d : ℤ) := (cap m k).filter (fun p=>level p≤d)
theorem rowsize (r c n : ℕ) : (row r c n).card=n := by
  rw [row,Finset.card_image_of_injective]
  · simp
  · intro i j eq; have h:=congrArg Prod.fst eq; simp [coord] at h; exact h

theorem prefix_size (m n : ℕ) (pos : 0<m) (v : ℕ) (len : v≤n+1) :
    (prefixBoard m n ((v:ℤ)-1)).card=2*m-1+v*(2*m) := by
  induction v with
  | zero =>
    have base : prefixBoard m n (-1)=slice (cap m n) (-1) := by
      ext x
      simp only [prefixBoard,slice,Finset.mem_filter]
      exact ⟨fun h=>⟨h.1,by have:= (bounds h.1).1; omega⟩,
             fun h=>⟨h.1,le_of_eq h.2⟩⟩
    simp [base,left_slice m n pos,rowsize]
  | succ v ih =>
    have vien : v<n+1 := by omega
    have split : prefixBoard m n (v:ℤ)=prefixBoard m n ((v:ℤ)-1)∪slice (cap m n) (v:ℤ) := by
      ext x
      simp only [prefixBoard,slice,Finset.mem_filter,Finset.mem_union]
      constructor
      · rintro ⟨xv,le⟩
        by_cases z : level x=v
        · exact .inr ⟨xv,z⟩
        · exact .inl ⟨xv,by omega⟩
      · rintro (h|h) <;> exact ⟨h.1,by omega⟩
    have disj : Disjoint (prefixBoard m n ((v:ℤ)-1)) (slice (cap m n) (v:ℤ)) := by
      apply Finset.disjoint_left.mpr
      intro p hp hq
      have h':= (Finset.mem_filter.mp hp).2
      have h'' := (Finset.mem_filter.mp hq).2
      change level p≤(v:ℤ)-1 at h'
      change level p=(v:ℤ) at h''
      omega
    rw [show ((v+1:ℕ):ℤ)-1=(v:ℤ) by omega,split,Finset.card_union_of_disjoint disj,
        middle_slice m n ⟨v,vien⟩,rowsize,ih (by omega),Nat.succ_mul v (2*m)]
    omega

theorem prefix_odd (m n : ℕ) (pos : 0<m) (v : Fin (n+2)) :
   (prefixBoard m n ((v.val:ℤ)-1)).card%2=1 := by
  rw [prefix_size m n pos _ (by have:=v.isLt; omega),show v.val*(2*m)=2*(v.val*m) by ring]
  omega

/-- Every physical matching needs at least one actual tile at each of the n+2
interfaces of the even-width plateau including both odd end paths. -/
theorem compulsory {m n : ℕ} (pos : 0<m) {S : Matching} (ph : Physical (cap m n) S)
    (v : Fin (n+2)) : ∃ e∈S, RectangleMatchings.cross ((v.val:ℤ)-1) e=true := by
  let d:=(v.val:ℤ)-1
  have prev : ((cap m n).filter (fun x=>RectangleMatchings.leftOf d x=true))=prefixBoard m n d := by
    ext x; simp [RectangleMatchings.leftOf,prefixBoard,level]
  have p:=cut_parity ph d
  rw [prev,prefix_odd m n pos v] at p
  have h : 0<(S.filter (fun e=>RectangleMatchings.cross d e=true)).card := by omega
  obtain ⟨e,he⟩:=Finset.card_pos.mp h
  exact ⟨e,(Finset.mem_filter.mp he).1,(Finset.mem_filter.mp he).2⟩

#print axioms compulsory
end RectangleCapParity
