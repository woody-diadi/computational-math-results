import Assembly

/-! Gluing physically disjoint components, including the precise statement
that their independent minimizing-match counts multiply. -/
namespace RectangleProduct
open RectangleExact
abbrev Mark := Cell → Bool
def other (f : Mark) : Mark := fun p => !f p
def side (V : Finset Cell) (f : Mark) := V.filter (fun p=> f p=true)
def restrictE (M : Matching) (f : Mark) := M.filter (fun e=> f e.1=true)
def noCross (M : Matching) (f : Mark) := ∀ e∈M, f e.1=f e.2

theorem separated_restrict {V : Finset Cell} {M : Matching} {f : Mark}
    (h : Physical V M) (nc : noCross M f) : Physical (side V f) (restrictE M f) := by
  constructor
  · intro e hsub
    obtain ⟨he,fe⟩ := Finset.mem_filter.mp hsub
    have ⟨a,b,c⟩ := h.1 _ he
    exact ⟨Finset.mem_filter.mpr ⟨a,fe⟩,Finset.mem_filter.mpr ⟨b,(nc e he).symm.trans fe⟩,c⟩
  · intro p hp
    obtain ⟨hv,mark⟩ := Finset.mem_filter.mp hp
    obtain ⟨e,⟨he,t⟩,u⟩ := h.2 _ hv
    have fm : f e.1=true := by
      rcases t with a|b
      · rw [a]; exact mark
      · rw [nc e he,b]; exact mark
    exact ⟨e,⟨Finset.mem_filter.mpr ⟨he,fm⟩,t⟩,
      fun x hx => u x ⟨(Finset.mem_filter.mp hx.1).1,hx.2⟩⟩

private theorem mark_touch {V : Finset Cell} {M : Matching} {f : Mark}
    (h : Physical (side V f) M) {e p} (he : e∈M) (t : Touch e p) : f p=true := by
  obtain ⟨a,b,_⟩ := h.1 e he
  rcases t with rfl|rfl
  · exact (Finset.mem_filter.mp a).2
  · exact (Finset.mem_filter.mp b).2

theorem glue {V : Finset Cell} {L R : Matching} {f : Mark}
    (l : Physical (side V f) L) (r : Physical (side V (other f)) R) :
    Physical V (L∪R) := by
  constructor
  · intro e he
    rcases Finset.mem_union.mp he with le|re
    · have ⟨a,b,fw⟩ := l.1 e le
      exact ⟨(Finset.mem_filter.mp a).1,(Finset.mem_filter.mp b).1,fw⟩
    · have ⟨a,b,fw⟩ := r.1 e re
      exact ⟨(Finset.mem_filter.mp a).1,(Finset.mem_filter.mp b).1,fw⟩
  · intro p hp
    by_cases mark : f p=true
    · obtain ⟨e,⟨he,hit⟩,u⟩ := l.2 p (Finset.mem_filter.mpr ⟨hp,mark⟩)
      refine ⟨e,⟨Finset.mem_union_left _ he,hit⟩,?_⟩
      rintro x ⟨hm,ht⟩
      rcases Finset.mem_union.mp hm with lx|rx
      · exact u x ⟨lx,ht⟩
      · have v := mark_touch r rx ht; simp [other,mark] at v
    · have rev : other f p=true := by simp [other,mark]
      obtain ⟨e,⟨he,hit⟩,u⟩ := r.2 p (Finset.mem_filter.mpr ⟨hp,rev⟩)
      refine ⟨e,⟨Finset.mem_union_right _ he,hit⟩,?_⟩
      rintro x ⟨hm,ht⟩
      rcases Finset.mem_union.mp hm with lx|rx
      · exact False.elim (mark (mark_touch l lx ht))
      · exact u x ⟨rx,ht⟩

private theorem disjointJoin {V : Finset Cell} {L R : Matching} {f : Mark}
    (l : Physical (side V f) L) (r : Physical (side V (other f)) R) :
    Disjoint L R := by
  apply Finset.disjoint_left.mpr
  intro e hl hr
  have yes := mark_touch l hl (Or.inl rfl)
  have no := mark_touch r hr (Or.inl rfl)
  simp [other,yes] at no

theorem cost_glue {V : Finset Cell} {L R : Matching} {f : Mark}
    (l : Physical (side V f) L) (r : Physical (side V (other f)) R) :
    cost (L∪R)=cost L+cost R := by
  unfold cost
  rw [Finset.filter_union,Finset.card_union_of_disjoint]
  exact (disjointJoin l r).mono (Finset.filter_subset ..) (Finset.filter_subset ..)

private theorem parts_union (M : Matching) (f : Mark) :
    restrictE M f ∪ restrictE M (other f)=M := by
  ext e; cases x : f e.1 <;> simp [restrictE,other,x]

theorem unglue {V : Finset Cell} {L R : Matching} {f : Mark}
    (l : Physical (side V f) L) (r : Physical (side V (other f)) R) :
    restrictE (L∪R) f=L ∧ restrictE (L∪R) (other f)=R := by
  constructor
  · ext e
    simp only [restrictE,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨h,y⟩
      rcases h with le|re
      · exact le
      · have no := mark_touch r re (Or.inl rfl); simp [other,y] at no
    · intro le; exact ⟨Or.inl le,mark_touch l le (Or.inl rfl)⟩
  · ext e
    simp only [restrictE,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨h,y⟩
      rcases h with le|re
      · have no := mark_touch l le (Or.inl rfl); simp [other,no] at y
      · exact re
    · intro re; exact ⟨Or.inr re,mark_touch r re (Or.inl rfl)⟩

def winners (V : Finset Cell) :=
  (solutions V).filter (fun M => ∀ T∈solutions V, cost M≤cost T)

theorem win_iff {V : Finset Cell} {M : Matching} :
    M∈winners V ↔ Physical V M ∧ ∀ T, Physical V T → cost M≤cost T := by
  simp [winners]

private theorem swap_separate {M : Matching} {f : Mark} (h : noCross M f) : noCross M (other f) :=
  fun e he => congrArg Bool.not (h e he)

theorem winning_parts {V : Finset Cell} {M : Matching} {f : Mark}
    (win : M∈winners V) (nc : noCross M f) :
    restrictE M f∈winners (side V f) ∧ restrictE M (other f)∈winners (side V (other f)) := by
  obtain ⟨ph,best⟩ := win_iff.mp win
  have l := separated_restrict ph nc
  have r := separated_restrict ph (swap_separate nc)
  have sum := cost_glue l r
  rw [parts_union] at sum
  constructor
  · apply win_iff.mpr
    refine ⟨l,?_⟩
    intro T ht
    have le := best _ (glue ht r)
    rw [cost_glue ht r] at le
    omega
  · apply win_iff.mpr
    refine ⟨r,?_⟩
    intro T ht
    have le := best _ (glue l ht)
    rw [cost_glue l ht] at le
    omega

/-- A complete product law, valid even if there are nonoptimal crossing
placements. It is enough that all global minimizers avoid this cut. -/
theorem count_product {V : Finset Cell} {f : Mark} {W : Matching}
    (existsWinner : W∈winners V) (uncrossed : ∀ M∈winners V,noCross M f) :
    (winners V).card=(winners (side V f)).card*(winners (side V (other f))).card := by
  let pairs := (winners (side V f)).product (winners (side V (other f)))
  let join := fun x : Matching×Matching => x.1∪x.2
  have ln {x : Matching×Matching} (hp : x∈pairs) := (win_iff.mp (Finset.mem_product.mp hp).1).1
  have rn {x : Matching×Matching} (hp : x∈pairs) := (win_iff.mp (Finset.mem_product.mp hp).2).1
  have exactly : winners V=pairs.image join := by
    ext M
    constructor
    · intro hm
      have sp := winning_parts hm (uncrossed M hm)
      exact Finset.mem_image.mpr ⟨(_, _),Finset.mem_product.mpr sp,parts_union M f⟩
    · intro hm
      obtain ⟨⟨L,R⟩,hp,rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨wl,wr⟩ := Finset.mem_product.mp hp
      obtain ⟨pl,bl⟩ := win_iff.mp wl
      obtain ⟨pr,br⟩ := win_iff.mp wr
      have hs := winning_parts existsWinner (uncrossed W existsWinner)
      have L' := (win_iff.mp hs.1).1
      have R' := (win_iff.mp hs.2).1
      have les := Nat.add_le_add (bl _ L') (br _ R')
      have costW := cost_glue L' R'
      rw [parts_union] at costW
      apply win_iff.mpr
      refine ⟨glue pl pr,?_⟩
      intro T ht
      have le := (win_iff.mp existsWinner).2 _ ht
      have own := cost_glue pl pr
      change cost (L∪R) ≤ cost T
      dsimp at own les
      omega
  have inj : Set.InjOn join (↑pairs) := by
    rintro x hx y hy eq
    have xx := unglue (ln hx) (rn hx)
    have yy := unglue (ln hy) (rn hy)
    exact Prod.ext (xx.1.symm.trans ((congrArg (fun m=>restrictE m f) eq).trans yy.1))
      (xx.2.symm.trans ((congrArg (fun m=>restrictE m (other f)) eq).trans yy.2))
  rw [exactly,Finset.card_image_of_injOn inj]
  exact Finset.card_product _ _

theorem glue_winners {V : Finset Cell} {f : Mark} {W L R : Matching}
    (win : W∈winners V) (uncrossed : noCross W f)
    (wl : L∈winners (side V f)) (wr : R∈winners (side V (other f))) :
    L∪R∈winners V := by
  obtain ⟨pl,bl⟩ := win_iff.mp wl
  obtain ⟨pr,br⟩ := win_iff.mp wr
  have sp := winning_parts win uncrossed
  have l := (win_iff.mp sp.1).1
  have r := (win_iff.mp sp.2).1
  have le := Nat.add_le_add (bl _ l) (br _ r)
  have costW := cost_glue l r
  rw [parts_union] at costW
  have own := cost_glue pl pr
  apply win_iff.mpr
  exact ⟨glue pl pr,fun T ht => by have w := (win_iff.mp win).2 T ht; omega⟩

/-- Compute the product over subboards cut out by all the marks, including
empty intersections (an empty board has one empty matching). -/
def pieceProduct : List Mark → Finset Cell → ℕ
  | [],V => (winners V).card
  | f::fs,V => pieceProduct fs (side V f) * pieceProduct fs (side V (other f))

theorem count_pieces (fs : List Mark) {V : Finset Cell} {W : Matching}
    (win : W∈winners V) (separate : ∀f∈fs,∀M∈winners V,noCross M f) :
    (winners V).card=pieceProduct fs V := by
  induction fs generalizing V W with
  | nil => rfl
  | cons f fs ih =>
    have sep := separate f (.head _)
    have lw := winning_parts win (sep W win)
    rw [pieceProduct, count_product win sep]
    congr 1
    · apply ih lw.1
      intro g hg M hm e he
      have glued := glue_winners win (sep W win) hm lw.2
      exact separate g (.tail _ hg) _ glued e (Finset.mem_union_left _ he)
    · apply ih lw.2
      intro g hg M hm e he
      have glued := glue_winners win (sep W win) lw.1 hm
      exact separate g (.tail _ hg) _ glued e (Finset.mem_union_right _ he)

#print axioms count_pieces
#print axioms count_product
end RectangleProduct
