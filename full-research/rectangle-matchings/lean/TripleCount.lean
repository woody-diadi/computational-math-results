import TripleEdges
namespace RectangleTripleCount
open RectangleExact RectangleRows RectangleEnumeration RectangleTriple RectangleTripleEdges
open RectangleIndependent RectangleAssembly RectangleResidual RectangleLinewise RectangleLocalTriple

def sIdx (i : ℕ) := 2*(i/2)
def lIdx (k : ℕ) := 2*((k+1)/2)
def chart (r c i k : ℕ) := assignments r c (sIdx i) i k (lIdx k)

theorem sFacts {j i} (ix : i<2*j) :
    sIdx i<2*j-1 ∧ sIdx i%2=0 ∧ (sIdx i=i ∨ sIdx i+1=i) := by unfold sIdx; omega
theorem lFacts {j k} (kx : k<2*j) :
    lIdx k<2*j+1 ∧ lIdx k%2=0 ∧ (lIdx k=k ∨ lIdx k=k+1) := by unfold lIdx; omega

private theorem connValid {V : Finset Cell} {x y : Cell} (hx : x∈V) (hy : y∈V)
    (fw : Fwd x y ∨ Fwd y x) (str : x.1=y.1 ∨ x.2=y.2) :
    connect x y∈pool V ∧ isStraight (connect x y) := by
  have valid := connect_valid fw
  have same : y.1=x.1 ∨ y.2=x.2 := by rcases str with h|h; exact Or.inl h.symm; exact Or.inr h.symm
  rcases connect_or x y with e|e <;> rw [e] at valid ⊢
  · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩,valid⟩,str⟩
  · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hy,hx⟩,valid⟩,same⟩

private theorem legal2 {V : Finset Cell} {e f : Edge}
    (eok : e∈pool V ∧ isStraight e) (fok : f∈pool V ∧ isStraight f)
    (apart : ∀z,Touch e z → ¬Touch f z) : legal V {e,f} := by
  constructor
  · intro h hh; simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with rfl|rfl; exact eok; exact fok
  · intro a ha b hb touch
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · rfl
    · rcases touch with h|h
      · exact False.elim (apart _ (Or.inl rfl) h)
      · exact False.elim (apart _ (Or.inr rfl) h)
    · rcases touch with h|h
      · exact False.elim (apart _ h (Or.inl rfl))
      · exact False.elim (apart _ h (Or.inr rfl))
    · rfl

theorem chart_ok {r c j i k : ℕ} (hi : i<2*j) (hk : k<2*j) (ok : admissible i k) :
    completable (board3 r c j) (chart r c i k) := by
  let s:=sIdx i; let l:=lIdx k
  have sf := sFacts hi
  have lf := lFacts hk
  have sa : s=i ∨ s+1=i := sf.2.2
  have la : l=k ∨ l=k+1 := lf.2.2
  have sIn : sP r c s∈board3 r c j :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (mem_row.mpr ⟨_,sf.1,rfl⟩))
  have mIn {z} (hz : z<2*j) : mP r c z∈board3 r c j :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (mem_row.mpr ⟨_,hz,rfl⟩))
  have lIn : lP r c l∈board3 r c j := Finset.mem_union_right _ (mem_row.mpr ⟨_,lf.1,rfl⟩)
  have sv := connValid sIn (mIn hi)
    (by simp only [sP,mP,coord,Fwd]; omega) (by simp only [sP,mP,coord]; omega)
  have lv := connValid (mIn hk) lIn
    (by simp only [mP,lP,coord,Fwd]; omega) (by simp only [mP,lP,coord]; omega)
  have dif : i≠k := by unfold admissible at ok; omega
  constructor
  · apply legal2 sv lv
    intro z az bz
    rw [connect_touch] at az bz
    rcases az with rfl|rfl <;> rcases bz with eq|eq
    · have u:=congrArg level eq; rw [mc,sc] at u; omega
    · have u:=congrArg level eq; rw [lc,sc] at u; omega
    · have u:=congrArg Prod.fst eq; dsimp [mP,coord] at u; omega
    · have u:=congrArg level eq; rw [lc,mc] at u; omega
  · exact (triple_completion sf.1 hi hk lf.1 dif).mpr ⟨sf.2.1,ok,lf.2.1⟩

theorem invert_chart {r c j} (pos : 0<j) {A : Matching}
    (leg : completable (board3 r c j) A) (size : A.card=2) :
    ∃i<2*j,∃k<2*j, admissible i k ∧ A=chart r c i k := by
  obtain ⟨s,hs,x,hx,y,hy,l,hl,rfl,st,lt,dif⟩ := two_as_pair pos leg size
  have ⟨se,holes,le⟩ := (triple_completion hs hx hy hl dif).mp leg.2
  have a : s=sIdx x := by unfold sIdx; omega
  have b : l=lIdx y := by unfold lIdx; omega
  exact ⟨x,hx,y,hy,holes,by rw [a,b]; rfl⟩

private theorem lower_upper_ne (r c s x y l : ℕ) :
    connect (sP r c s) (mP r c x) ≠ connect (mP r c y) (lP r c l) := by
  intro eq
  have ht : Touch (connect (sP r c s) (mP r c x)) (sP r c s) := (connect_touch ..).mpr (Or.inl rfl)
  rw [eq,connect_touch] at ht
  rcases ht with ab|ab <;> have u := congrArg level ab
  · rw [mc,sc] at u; omega
  · rw [lc,sc] at u; omega

theorem size_chart (r c i k : ℕ) : (chart r c i k).card=2 :=
  Finset.card_pair (lower_upper_ne r c (sIdx i) i k (lIdx k))

theorem chart_inj {r c i k u v : ℕ} (eq : chart r c i k=chart r c u v) : i=u ∧ k=v := by
  have low : connect (sP r c (sIdx i)) (mP r c i)∈chart r c u v := eq ▸ Finset.mem_insert_self ..
  have up : connect (mP r c k) (lP r c (lIdx k))∈chart r c u v :=
    eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [chart,assignments,Finset.mem_insert,Finset.mem_singleton] at low up
  have le := low.resolve_right (lower_upper_ne r c (sIdx i) i v (lIdx v))
  have ue := up.resolve_left (Ne.symm (lower_upper_ne r c (sIdx u) u k (lIdx k)))
  have lt : Touch (connect (sP r c (sIdx i)) (mP r c i)) (mP r c i) :=
    (connect_touch ..).mpr (Or.inr rfl)
  have ut : Touch (connect (mP r c k) (lP r c (lIdx k))) (mP r c k) :=
    (connect_touch ..).mpr (Or.inl rfl)
  rw [le,connect_touch] at lt; rw [ue,connect_touch] at ut
  constructor
  · rcases lt with h|h
    · have z := congrArg level h; rw [sc,mc] at z; omega
    · have z := congrArg Prod.fst h; dsimp [mP,coord] at z; omega
  · rcases ut with h|h
    · have z := congrArg Prod.fst h; dsimp [mP,coord] at z; omega
    · have z := congrArg level h; rw [lc,mc] at z; omega

def cellOf (r c j : ℕ) (p : Bool × Holes j) : Matching :=
  if p.1 then chart r c p.2.val.1 p.2.val.2 else chart r c p.2.val.2 p.2.val.1

theorem ramp_triple_count (r c j : ℕ) (pos : 0<j) :
    Fintype.card (Witness (board3 r c j) 2)=j*(j+1) := by
  let f:= cellOf r c j
  have same : interfaces (board3 r c j) 2=Finset.univ.image f := by
    ext A
    constructor
    · intro he
      obtain ⟨_,size,ok⟩ := Finset.mem_filter.mp he
      obtain ⟨i,hi,k,hk,order,rfl⟩ := invert_chart pos ok size
      rcases order with ⟨a,b,c'⟩|⟨a,b,c'⟩
      · exact Finset.mem_image.mpr ⟨(true,⟨(⟨i,hi⟩,⟨k,hk⟩),a,b,c'⟩),Finset.mem_univ _,rfl⟩
      · exact Finset.mem_image.mpr ⟨(false,⟨(⟨k,hk⟩,⟨i,hi⟩),a,b,c'⟩),Finset.mem_univ _,rfl⟩
    · intro he
      obtain ⟨⟨b,p⟩,_,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨⟨⟨i,hi⟩,⟨k,hk⟩⟩,lt,ei,ok⟩ := p
      cases b
      · have out := chart_ok (r:=r) (c:=c) hk hi (Or.inr ⟨lt,ei,ok⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun e he=>(out.1.1 e he).1),size_chart ..,out⟩
      · have out := chart_ok (r:=r) (c:=c) hi hk (Or.inl ⟨lt,ei,ok⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun e he=>(out.1.1 e he).1),size_chart ..,out⟩
  have inj : Function.Injective f := by
    rintro ⟨b,⟨⟨⟨i,hi⟩,⟨k,hk⟩⟩,lt,ei,ok⟩⟩ ⟨b',⟨⟨⟨u,hu⟩,⟨v,hv⟩⟩,lt',eu,ov⟩⟩ eq
    change i<k at lt
    change u<v at lt'
    cases b <;> cases b' <;> simp only [f,cellOf,Bool.false_eq_true,if_false,if_true,reduceCtorEq] at eq <;>
      have z := chart_inj eq
    all_goals
      first
      | (obtain ⟨rfl,rfl⟩:=z; rfl)
      | (simp only at z; omega)
  rw [←interface_count,same,Finset.card_image_of_injective _ inj,Finset.card_univ,assigned_holes_count]

theorem triple_winners (r c j : ℕ) (pos : 0<j) :
    (RectangleProduct.winners (board3 r c j)).card=j*(j+1) := by
  let V:=board3 r c j
  have lower {S : Matching} (p : Physical V S) : 2≤cost S := by
    have ⟨⟨e,he,sm⟩,⟨f,hf,bg⟩⟩ := has_small_big pos (extract p)
    have ne : e≠f := by intro eq; exact types_disjoint sm (eq.symm ▸ bg)
    have subs : ({e,f} : Matching)⊆straightSet S := by
      intro z hz; rcases Finset.mem_insert.mp hz with rfl|h; exact he; rwa [Finset.mem_singleton.mp h]
    have le := Finset.card_le_card subs
    rw [Finset.card_pair ne] at le; exact le
  have ok := chart_ok (r:=r) (c:=c) (i:=0) (k:=1) (j:=j) (by omega) (by omega) (Or.inl (by decide))
  obtain ⟨ph,st⟩ := restore ok
  have score : cost (assemble V (chart r c 0 1))=2 :=
    (congrArg Finset.card st).trans (size_chart ..)
  have eq : RectangleProduct.winners V=fibre V 2 := by
    ext M
    constructor
    · intro hw
      have ⟨p,lo⟩ := RectangleProduct.win_iff.mp hw
      have ub := lo _ ph
      change cost M≤cost (assemble V (chart r c 0 1)) at ub
      exact Finset.mem_filter.mpr ⟨(mem_solutions ..).mpr p,Nat.le_antisymm (score ▸ ub) (lower p)⟩
    · intro h
      have ⟨hm,sc⟩ := Finset.mem_filter.mp h
      exact RectangleProduct.win_iff.mpr ⟨(mem_solutions ..).mp hm,fun T ht=> sc ▸ lower ht⟩
  change (RectangleProduct.winners V).card=_
  rw [eq,exact_count]
  exact ramp_triple_count r c j pos

#print axioms triple_winners
#print axioms ramp_triple_count
end RectangleTripleCount
