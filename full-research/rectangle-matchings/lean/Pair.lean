import Rows

/-! Physical enumerator for a pair of equal odd diagonals on a plateau.
Coordinates can be translated arbitrarily. -/
namespace RectanglePair
open RectangleExact RectangleEnumeration RectangleAssembly RectangleResidual RectangleRows
open RectangleLinewise

theorem side_closed {P Q : Finset Cell} {d e : ℤ} (ne : d≠e)
    (hp : ∀ p∈P,level p=d) (hq : ∀ p∈Q,level p=e) :
    closed (P∪Q) ↔ closed P ∧ closed Q := by
  have cutP : slice (P∪Q) d=P := by
    ext p
    simp only [slice,Finset.mem_filter,Finset.mem_union]
    exact ⟨fun ⟨h,l⟩ => h.elim id (fun q => False.elim (ne (l.symm.trans (hq p q)))),
      fun h => ⟨.inl h,hp p h⟩⟩
  have cutQ : slice (P∪Q) e=Q := by
    ext p
    simp only [slice,Finset.mem_filter,Finset.mem_union]
    exact ⟨fun ⟨h,l⟩ => h.elim (fun q => False.elim (ne ((hp p q).symm.trans l))) id,
      fun h => ⟨.inr h,hq p h⟩⟩
  have none : closed ∅ := by simp [closed]
  rw [closed_slices]
  constructor
  · intro hh
    constructor
    · by_cases nz : P.Nonempty
      · obtain ⟨p,hm⟩ := nz
        have ih := hh d (Finset.mem_image.mpr ⟨p,Finset.mem_union_left _ hm,hp p hm⟩)
        rwa [cutP] at ih
      · simpa [Finset.not_nonempty_iff_eq_empty.mp nz] using none
    · by_cases nz : Q.Nonempty
      · obtain ⟨p,hm⟩ := nz
        have ih := hh e (Finset.mem_image.mpr ⟨p,Finset.mem_union_right _ hm,hq p hm⟩)
        rwa [cutQ] at ih
      · simpa [Finset.not_nonempty_iff_eq_empty.mp nz] using none
  · rintro ⟨l,r⟩ k hk
    obtain ⟨p,hi,rfl⟩ := Finset.mem_image.mp hk
    rcases Finset.mem_union.mp hi with x|y
    · rwa [hp p x,cutP]
    · rwa [hq p y,cutQ]

def strip (r c n : ℕ) := row r c n ∪ row r (c+1) n

def bar (r c i : ℕ) : Edge := (coord r c i,coord r (c+1) i)

private theorem phaseA {r c n} {p : Cell} (h : p∈row r c n) : level p=(c:ℤ)-(r:ℤ) := level_row h
private theorem phaseB {r c n} {p : Cell} (h : p∈row r (c+1) n) :
    level p=((c:ℤ)-(r:ℤ))+1 := by change RectangleMatchings.level p=_; rw [level_row h]; push_cast; omega

/-- Deleting one endpoint from each of the neighboring diagonals leaves two
independent line masks. The orientation of the proposed tile is immaterial. -/
private theorem residual1 {r c n i j : ℕ} (hi : i<n) (hj : j<n) {e : Edge}
    (orient : e=(coord r c i,coord r (c+1) j) ∨ e=(coord r (c+1) j,coord r c i)) :
    closed (free (strip r c n) {e}) ↔
      (i%2=0 ∧ (n-i-1)%2=0) ∧ (j%2=0 ∧ (n-j-1)%2=0) := by
  have a : coord r c i ∈ row r c n := mem_row.mpr ⟨i,hi,rfl⟩
  have b : coord r (c+1) j ∈ row r (c+1) n := mem_row.mpr ⟨j,hj,rfl⟩
  have na : coord r c i ∉ row r (c+1) n := by
    intro h; have := phaseA a; have := phaseB h; omega
  have nb : coord r (c+1) j ∉ row r c n := by
    intro h; have := phaseB b; have := phaseA h; omega
  have eq : free (strip r c n) {e} =
      (row r c n).erase (coord r c i) ∪ (row r (c+1) n).erase (coord r (c+1) j) := by
    ext p
    simp only [free,Finset.mem_filter,strip,Finset.mem_union,Finset.mem_erase,occupied,
      Finset.mem_singleton,exists_eq_left]
    rcases orient with rfl|rfl <;> simp only [Touch] <;> aesop
  rw [eq,side_closed (d:=(c:ℤ)-(r:ℤ)) (e:=(c:ℤ)-(r:ℤ)+1) (by omega)
    (fun _ h=> phaseA (Finset.mem_erase.mp h).2) (fun _ h=> phaseB (Finset.mem_erase.mp h).2)]
  rw [row_hole _ _ _ _ hi,row_hole _ _ _ _ hj]

private theorem same_impossible {p q : Cell} (same : level p=level q) (fw : Fwd p q)
    (st : isStraight (p,q)) : False := by
  obtain ⟨r,c⟩ := p
  obtain ⟨s,t⟩ := q
  simp only [level,RectangleMatchings.level,Fwd,isStraight] at *
  omega

private theorem locate {r c n} {e : Edge} (leg : legal (strip r c n) {e}) :
    ∃i<n,∃j<n, e=(coord r c i,coord r (c+1) j) ∨ e=(coord r (c+1) j,coord r c i) := by
  obtain ⟨can,st⟩ := leg.1 e (by simp)
  obtain ⟨vp,fw⟩ := Finset.mem_filter.mp can
  obtain ⟨l,r'⟩ := Finset.mem_product.mp vp
  rcases Finset.mem_union.mp l with la|lb <;> rcases Finset.mem_union.mp r' with ra|rb
  · exact False.elim (same_impossible ((phaseA la).trans (phaseA ra).symm) fw st)
  · obtain ⟨i,hi,ei⟩ := mem_row.mp la
    obtain ⟨j,hj,ej⟩ := mem_row.mp rb
    exact ⟨i,hi,j,hj,Or.inl (Prod.ext ei ej)⟩
  · obtain ⟨j,hj,ej⟩ := mem_row.mp lb
    obtain ⟨i,hi,ei⟩ := mem_row.mp ra
    exact ⟨i,hi,j,hj,Or.inr (Prod.ext ej ei)⟩
  · exact False.elim (same_impossible ((phaseB lb).trans (phaseB rb).symm) fw st)

private theorem unique_bar {r c m} {e : Edge} (ok : completable (strip r c (2*m+1)) {e}) :
    ∃t<m+1,e=bar r c (2*t) := by
  obtain ⟨i,hi,j,hj,orient⟩ := locate ok.1
  obtain ⟨⟨ei,_⟩,ej,_⟩ := (residual1 hi hj orient).mp ok.2
  have fw := (Finset.mem_filter.mp (ok.1.1 e (by simp)).1).2
  refine ⟨i/2,by omega,?_⟩
  rcases orient with x|x <;> rw [x] at fw <;> rw [x] <;>
    simp only [Fwd,coord,bar] at * <;> (congr 2 <;> omega)

private theorem all_bar (r c m t : ℕ) (ht : t<m+1) :
    completable (strip r c (2*m+1)) {bar r c (2*t)} := by
  have hi : 2*t<2*m+1 := by omega
  have a : coord r c (2*t)∈strip r c (2*m+1) :=
    Finset.mem_union_left _ (mem_row.mpr ⟨_,hi,rfl⟩)
  have b : coord r (c+1) (2*t) ∈strip r c (2*m+1) :=
    Finset.mem_union_right _ (mem_row.mpr ⟨_,hi,rfl⟩)
  constructor
  · constructor
    · intro e he
      obtain rfl := Finset.mem_singleton.mp he
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a,b⟩,Or.inl ⟨rfl,?_⟩⟩,Or.inl rfl⟩
      simp only [bar,coord]; omega
    · intro e he f hf _
      exact (Finset.mem_singleton.mp hf).trans (Finset.mem_singleton.mp he).symm
  · exact (residual1 hi hi (Or.inl (rfl : bar r c (2*t)=_))).mpr (by omega)

theorem plateau_pair_count (r c m : ℕ) :
    Fintype.card (Witness (strip r c (2*m+1)) 1) = m+1 := by
  let f := fun t => ({bar r c (2*t)} : Matching)
  have classify : interfaces (strip r c (2*m+1)) 1 = (Finset.range (m+1)).image f := by
    ext A
    constructor
    · intro h
      obtain ⟨_,one,ok⟩ := Finset.mem_filter.mp h
      obtain ⟨e,rfl⟩ := Finset.card_eq_one.mp one
      obtain ⟨k,hk,rfl⟩ := unique_bar ok
      exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hk,rfl⟩
    · intro h
      obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
      have ok := all_bar r c m k (Finset.mem_range.mp hk)
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun e he=>(ok.1.1 e he).1),by simp [f],ok⟩
  have inj : Function.Injective f := by
    intro i j h
    have eq : bar r c (2*i)=bar r c (2*j) := Finset.singleton_injective h
    have er := congrArg (fun x : Edge=>x.1.1) eq
    dsimp [bar,coord] at er
    omega
  rw [←interface_count,classify,Finset.card_image_of_injective _ inj,Finset.card_range]

private theorem odd_zero_impossible {r c m : ℕ} {M : Matching}
    (ph : Physical (strip r c (2*m+1)) M) : cost M≠0 := by
  intro h
  have emp : straightSet M=∅ := Finset.card_eq_zero.mp h
  have out := (extract ph).2
  have allFree : free (strip r c (2*m+1)) (straightSet M)=strip r c (2*m+1) := by
    simp [emp,free,occupied]
  rw [allFree] at out
  have closed0 := ((side_closed (d:=(c:ℤ)-(r:ℤ)) (e:=(c:ℤ)-(r:ℤ)+1) (by omega)
    (fun _ h => phaseA h) (fun _ h => phaseB h)).mp out).1
  rw [←empty_mask,RectangleLine.mask_closed,←RectanglePath.unique_cover,RectanglePath.no_holes] at closed0
  omega

/-- Thus the m+1 configurations are all *optimal*, not merely all score-one
matchings with an unspecified true optimum. -/
theorem plateau_pair_winners (r c m : ℕ) :
    (RectangleProduct.winners (strip r c (2*m+1))).card = m+1 := by
  let V := strip r c (2*m+1)
  let A := ({bar r c (2*0)} : Matching)
  have ok := all_bar r c m 0 (by omega)
  have ⟨ph,st⟩ := restore ok
  have score : cost (assemble V A)=1 := by
    change (straightSet _).card=1
    rw [st]; simp
  have eq : RectangleProduct.winners V=fibre V 1 := by
    ext M
    constructor
    · intro hw
      have ⟨p,lo⟩ := RectangleProduct.win_iff.mp hw
      have lower := odd_zero_impossible p
      have upper := lo _ ph
      change cost M≤cost (assemble V A) at upper
      exact Finset.mem_filter.mpr ⟨(mem_solutions ..).mpr p,by omega⟩
    · intro h
      obtain ⟨sol,cost1⟩ := Finset.mem_filter.mp h
      apply RectangleProduct.win_iff.mpr
      refine ⟨(mem_solutions ..).mp sol,?_⟩
      intro T ht
      have := odd_zero_impossible ht
      change cost M=1 at cost1
      omega
  change (RectangleProduct.winners V).card=_
  rw [eq,exact_count]
  exact plateau_pair_count r c m

#print axioms plateau_pair_winners
#print axioms plateau_pair_count
end RectanglePair
