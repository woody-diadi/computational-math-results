import Rows
namespace RectangleTranspose
open RectangleExact RectangleEnumeration RectangleRows

def sw (p : Cell) : Cell := p.swap
def swE (e : Edge) : Edge := (sw e.1,sw e.2)
def trans (V : Finset Cell) := V.image sw
def flip (M : Matching) := M.image swE

@[simp] theorem sw2 (p : Cell) : sw (sw p)=p := rfl
@[simp] theorem swE2 (e : Edge) : swE (swE e)=e := rfl

theorem mem_trans {V : Finset Cell} {p} : p∈trans V ↔ sw p∈V := by
  constructor
  · intro h; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h; exact hq
  · intro h; exact Finset.mem_image.mpr ⟨_,h,sw2 _⟩

theorem mem_flip {M : Matching} {e} : e∈flip M ↔ swE e∈M := by
  constructor
  · intro h; obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp h; exact hq
  · intro h; exact Finset.mem_image.mpr ⟨_,h,swE2 _⟩

theorem flip2 (M : Matching) : flip (flip M)=M := by
  ext e; rw [mem_flip,mem_flip,swE2]

theorem trans2 (V : Finset Cell) : trans (trans V)=V := by
  ext p; rw [mem_trans,mem_trans,sw2]

private theorem sw_fwd (p q : Cell) (h : Fwd p q) : Fwd (sw p) (sw q) := by
  obtain ⟨r,c⟩:=p; obtain ⟨s,t⟩:=q; simp only [Fwd,sw,Prod.swap_prod_mk] at *; omega

theorem flip_physical {V : Finset Cell} {M : Matching} (h : Physical V M) : Physical (trans V) (flip M) := by
  constructor
  · intro e he
    obtain ⟨f,hm,rfl⟩ := Finset.mem_image.mp he
    have ⟨a,b,fw⟩ := h.1 f hm
    exact ⟨mem_trans.mpr a,mem_trans.mpr b,sw_fwd _ _ fw⟩
  · intro p hp
    obtain ⟨e,⟨he,t⟩,uq⟩ := h.2 _ (mem_trans.mp hp)
    refine ⟨swE e,⟨mem_flip.mpr he,?_⟩,?_⟩
    · rcases t with a|b
      · exact Or.inl (congrArg sw a)
      · exact Or.inr (congrArg sw b)
    · rintro f ⟨hf,t'⟩
      have touched : Touch (swE f) (sw p) := by
        rcases t' with a|b; exact Or.inl (congrArg sw a); exact Or.inr (congrArg sw b)
      exact congrArg swE (uq _ ⟨mem_flip.mp hf,touched⟩)

theorem flip_cost (M : Matching) : cost (flip M)=cost M := by
  have h : straightSet (flip M)=flip (straightSet M) := by
    ext e; rw [mem_flip]
    simp only [straightSet,Finset.mem_filter,mem_flip,isStraight,swE,sw,Prod.fst_swap,Prod.snd_swap,or_comm]
  change (straightSet (flip M)).card=(straightSet M).card
  rw [h,flip,Finset.card_image_of_injective _]
  intro a b eq
  exact congrArg swE eq

def matchingEquiv (V : Finset Cell) (m : ℕ) : Witness V m ≃ Witness (trans V) m where
  toFun x:=⟨flip x.val, flip_physical x.property.1,(flip_cost _).trans x.property.2⟩
  invFun x:=⟨flip x.val,by simpa only [trans2] using flip_physical x.property.1,(flip_cost _).trans x.property.2⟩
  left_inv x:=Subtype.ext (flip2 _)
  right_inv x:=Subtype.ext (flip2 _)

theorem count_transpose (V : Finset Cell) (m : ℕ) :
    Fintype.card (Witness (trans V) m)=Fintype.card (Witness V m) :=
  (Fintype.card_congr (matchingEquiv V m)).symm

theorem row_trans (r c n : ℕ) : trans (row r c n)=row c r n := by
  ext p
  rw [mem_trans,mem_row,mem_row]
  constructor <;> rintro ⟨i,hi,eq⟩
  · exact ⟨i,hi,congrArg sw eq⟩
  · exact ⟨i,hi,congrArg sw eq⟩

theorem flip_win {V : Finset Cell} {M : Matching} (w : M∈RectangleProduct.winners V) :
    flip M∈RectangleProduct.winners (trans V) := by
  obtain ⟨h,lo⟩ := RectangleProduct.win_iff.mp w
  apply RectangleProduct.win_iff.mpr
  refine ⟨flip_physical h,?_⟩
  intro T t
  have rt := flip_physical t
  rw [trans2] at rt
  have lb:=lo _ rt
  simpa only [flip_cost] using (show cost (flip M)≤cost (flip T) by rw [flip_cost M]; exact lb)

theorem winners_transpose (V : Finset Cell) :
    (RectangleProduct.winners (trans V)).card=(RectangleProduct.winners V).card := by
  have eq : RectangleProduct.winners (trans V)=(RectangleProduct.winners V).image flip := by
    ext M
    constructor
    · intro h
      have r:=flip_win h; rw [trans2] at r
      exact Finset.mem_image.mpr ⟨flip M,r,flip2 _⟩
    · intro h; obtain ⟨N,hN,rfl⟩:=Finset.mem_image.mp h
      exact flip_win hN
  rw [eq, Finset.card_image_of_injective _]
  intro x y eq
  simpa only [flip2] using congrArg flip eq

#print axioms winners_transpose
#print axioms count_transpose
end RectangleTranspose
