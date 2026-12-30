import Triple
namespace RectangleTripleEdges
open RectangleExact RectangleRows RectangleEnumeration RectangleTriple RectangleIndependent RectangleAssembly RectangleResidual RectangleLinewise

def Small (r c j : ℕ) (e : Edge) :=
    ∃s<2*j-1,∃x<2*j, e=connect (sP r c s) (mP r c x) ∧ (s=x ∨ s+1=x)
def Big (r c j : ℕ) (e : Edge) :=
    ∃l<2*j+1,∃y<2*j, e=connect (mP r c y) (lP r c l) ∧ (l=y ∨ l=y+1)

theorem oriented {r c a b i j : ℕ} :
  (Fwd (coord (r+a) c i) (coord (r+b) c j) ∧
     isStraight (coord (r+a) c i,coord (r+b) c j)) ↔
    (a=b+1 ∧ i+1=j) ∨ (a+1=b ∧ i=j) := by
  simp only [coord,Fwd,isStraight]; omega

theorem classify {r c j} {e : Edge} (boardMem : e∈pool (board3 r c j)) (st : isStraight e) :
    Small r c j e ∨ Big r c j e := by
  obtain ⟨vs,fw⟩ := Finset.mem_filter.mp boardMem
  obtain ⟨p,q⟩ := Finset.mem_product.mp vs
  have prop : Fwd e.1 e.2 ∧ isStraight (e.1,e.2) := ⟨fw,st⟩
  have off (a b i k : ℕ) (x : e.1=coord (r+a) c i) (y : e.2=coord (r+b) c k) :
      (a=b+1 ∧ i+1=k) ∨ (a+1=b ∧ i=k) := by
    rw [x,y] at prop; exact oriented.mp prop
  simp only [board3,Finset.mem_union] at p q
  rcases p with (p|p)|p <;> rcases q with (q|q)|q <;>
    obtain ⟨i,hi,hp⟩ := mem_row.mp p <;> obtain ⟨k,hk,hq⟩ := mem_row.mp q
  · have := off 2 2 i k hp hq; omega
  · have w := off 2 1 i k hp hq
    exact Or.inl ⟨i,hi,k,hk,raw_connect fw (Or.inl (Prod.ext hp hq)),by omega⟩
  · have := off 2 0 i k hp hq; omega
  · have w := off 1 2 i k hp hq
    exact Or.inl ⟨k,hk,i,hi,raw_connect fw (Or.inr (Prod.ext hp hq)),by omega⟩
  · have := off 1 1 i k hp hq; omega
  · have w := off 1 0 i k hp hq
    exact Or.inr ⟨k,hk,i,hi,raw_connect fw (Or.inl (Prod.ext hp hq)),by omega⟩
  · have := off 0 2 i k hp hq; omega
  · have w := off 0 1 i k hp hq
    exact Or.inr ⟨i,hi,k,hk,raw_connect fw (Or.inr (Prod.ext hp hq)),by omega⟩
  · have := off 0 0 i k hp hq; omega

theorem big_no_short {r c j p e} (he : Big r c j e) (hp : p∈short r c j) : ¬Touch e p := by
  obtain ⟨l,_,y,_,rfl,_⟩ := he
  rw [connect_touch]
  rintro (rfl|rfl) <;> have d:=ss hp
  · rw [mc] at d; omega
  · rw [lc] at d; omega

theorem small_no_large {r c j p e} (he : Small r c j e) (hp : p∈large r c j) : ¬Touch e p := by
  obtain ⟨s,_,x,_,rfl,_⟩ := he
  rw [connect_touch]
  rintro (rfl|rfl) <;> have d:=ll hp
  · rw [sc] at d; omega
  · rw [mc] at d; omega

theorem types_disjoint {r c j e} (a : Small r c j e) (b : Big r c j e) : False := by
  obtain ⟨s,hs,x,_,rfl,_⟩ := a
  exact big_no_short b (mem_row.mpr ⟨s,hs,rfl⟩) ((connect_touch ..).mpr (Or.inl rfl))

private theorem odd_no_closed {r c n : ℕ} (h : n%2=1) : ¬closed (row r c n) := by
  rw [←empty_mask,RectangleLine.mask_closed,←RectanglePath.unique_cover,RectanglePath.no_holes]; omega

theorem has_small_big {r c j : ℕ} (pos : 0<j) {A : Matching} (ok : completable (board3 r c j) A) :
    (∃ e∈A,Small r c j e) ∧ (∃ e∈A,Big r c j e) := by
  have loc := (split3 r c j A).mp ok.2
  constructor
  · by_contra! no
    have fr : free (short r c j) A=short r c j := by
      apply free_none
      rintro p hp ⟨e,he,inc⟩
      have v := ok.1.1 e he
      have big := (classify v.1 v.2).resolve_left (no _ he)
      exact big_no_short big hp inc
    have cc := fr ▸ loc.1.1
    exact odd_no_closed (n:=2*j-1) (by omega) cc
  · by_contra! no
    have fr : free (large r c j) A=large r c j := by
      apply free_none
      rintro p hp ⟨e,he,inc⟩
      have v := ok.1.1 e he
      have sm := (classify v.1 v.2).resolve_right (no _ he)
      exact small_no_large sm hp inc
    have cc := fr ▸ loc.2
    exact odd_no_closed (n:=2*j+1) (by omega) cc

theorem two_as_pair {r c j} (pos : 0<j) {A : Matching}
    (leg : completable (board3 r c j) A) (size : A.card=2) :
    ∃ s<2*j-1,∃x<2*j,∃y<2*j,∃l<2*j+1,
      A=assignments r c s x y l ∧ (s=x ∨ s+1=x) ∧ (l=y ∨ l=y+1) ∧ x≠y := by
  obtain ⟨⟨e,he,sm⟩,⟨f,hf,bg⟩⟩ := has_small_big pos leg
  have neq : e≠f := by intro eq; exact types_disjoint sm (eq.symm ▸ bg)
  have sets : A={e,f} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl|one
      · exact he
      · rwa [Finset.mem_singleton.mp one]
    · rw [size,Finset.card_pair neq]
  obtain ⟨s,hs,x,hx,es,step⟩ := sm
  obtain ⟨l,hl,y,hy,ft,next⟩ := bg
  refine ⟨s,hs,x,hx,y,hy,l,hl,by simpa [assignments,es,ft] using sets,step,next,?_⟩
  intro xy
  have et : Touch e (mP r c x) := by rw [es,connect_touch]; exact Or.inr rfl
  have ft' : Touch f (mP r c x) := by rw [ft,xy,connect_touch]; exact Or.inl rfl
  apply neq.symm
  apply leg.1.2 _ he _ hf
  rcases et with h|h
  · exact .inl (h.symm ▸ ft')
  · exact .inr (h.symm ▸ ft')

#print axioms classify
#print axioms two_as_pair
end RectangleTripleEdges
