import Residual

/-! A genuine two-way counting reduction: prescribe the straight edges, delete
their actual endpoints, scan each residual diagonal from its corner, and
restore its unique completion. No perfect matching is needed as input. -/
namespace RectangleAssembly
open RectangleExact RectangleEnumeration RectangleResidual

def occupied (A : Matching) (p : Cell) : Prop := ∃ e∈A, Touch e p
instance (A : Matching) (p : Cell) : Decidable (occupied A p) := by
  unfold occupied; infer_instance

def free (V : Finset Cell) (A : Matching) := V.filter (fun p => ¬ occupied A p)

def legal (V : Finset Cell) (A : Matching) : Prop :=
  (∀ e∈A, e∈pool V ∧ isStraight e) ∧
  (∀ e∈A, ∀ f∈A, Touch f e.1 ∨ Touch f e.2 → f=e)
instance (V : Finset Cell) (A : Matching) : Decidable (legal V A) := by
  unfold legal; infer_instance

def completable (V : Finset Cell) (A : Matching) := legal V A ∧ closed (free V A)
instance (V : Finset Cell) (A : Matching) : Decidable (completable V A) := by
  unfold completable; infer_instance

private theorem common {V : Finset Cell} {S : Matching} (ph : Physical V S) {e f p}
    (he : e∈S) (hf : f∈S) (et : Touch e p) (ft : Touch f p) : e=f := by
  obtain ⟨x,y,_⟩ := ph.1 e he
  have mem : p∈V := by rcases et with rfl|rfl <;> assumption
  obtain ⟨_,_,un⟩ := ph.2 p mem
  exact (un e ⟨he,et⟩).trans (un f ⟨hf,ft⟩).symm

private theorem validPool {V : Finset Cell} {e : Edge} :
    e∈pool V ↔ e.1∈V ∧ e.2∈V ∧ Fwd e.1 e.2 := by simp [pool,and_assoc]

private theorem is_d {e : Edge} (f : Fwd e.1 e.2) (ns : ¬isStraight e) : e=dEdge e.1 := by
  obtain ⟨⟨r,c⟩,⟨s,t⟩⟩ := e
  simp only [Fwd,isStraight] at f ns
  rcases f with a|a|⟨w,z⟩
  · exact False.elim (ns (Or.inl a.1))
  · exact False.elim (ns (Or.inr a.2))
  · subst s; subst t; rfl

theorem extract {V : Finset Cell} {S : Matching} (ph : Physical V S) :
    completable V (straightSet S) := by
  set A := straightSet S
  have ae {e : Edge} : e∈A ↔ e∈S ∧ isStraight e := Finset.mem_filter
  constructor
  · constructor
    · intro e he
      obtain ⟨s,st⟩ := ae.mp he
      exact ⟨validPool.mpr (ph.1 _ s),st⟩
    · intro e he f hf tt
      rcases tt with t|t
      · exact common ph (ae.mp hf).1 (ae.mp he).1 t (Or.inl rfl)
      · exact common ph (ae.mp hf).1 (ae.mp he).1 t (Or.inr rfl)
  · apply (diagonal_solution_iff _).mp
    refine ⟨S.filter (fun e => ¬isStraight e),?_,?_⟩
    · constructor
      · intro e hm
        obtain ⟨he,ns⟩ := Finset.mem_filter.mp hm
        obtain ⟨p,q,fw⟩ := ph.1 e he
        have notOcc {j} (ht : Touch e j) : ¬ occupied A j := by
          rintro ⟨f,hf,ft⟩
          have eq := common ph (ae.mp hf).1 he ft ht
          exact ns (eq ▸ (ae.mp hf).2)
        exact ⟨Finset.mem_filter.mpr ⟨p,notOcc (Or.inl rfl)⟩,
          Finset.mem_filter.mpr ⟨q,notOcc (Or.inr rfl)⟩,fw⟩
      · intro p hp
        obtain ⟨hv,no⟩ := Finset.mem_filter.mp hp
        obtain ⟨e,⟨s,t⟩,uq⟩ := ph.2 p hv
        have ns : ¬isStraight e := fun y => no ⟨e,ae.mpr ⟨s,y⟩,t⟩
        exact ⟨e,⟨Finset.mem_filter.mpr ⟨s,ns⟩,t⟩,
          fun f hf => uq f ⟨(Finset.mem_filter.mp hf.1).1,hf.2⟩⟩
    · intro e h
      obtain ⟨s,ns⟩ := Finset.mem_filter.mp h
      exact is_d (ph.1 e s).2.2 ns

def assemble (V : Finset Cell) (A : Matching) := A ∪ shots (free V A)

theorem restore {V : Finset Cell} {A : Matching} (ok : completable V A) :
    Physical V (assemble V A) ∧ straightSet (assemble V A)=A := by
  obtain ⟨leg,cls⟩ := ok
  have dg := diag_closed.mpr cls
  have residual_free {e : Edge} {p : Cell} (hs : e∈shots (free V A)) (ht : Touch e p) :
      ¬ occupied A p := by
    obtain ⟨u,v,_⟩ := dg.1 e hs
    rcases ht with rfl|rfl
    · exact (Finset.mem_filter.mp u).2
    · exact (Finset.mem_filter.mp v).2
  constructor
  · constructor
    · intro e h
      rcases Finset.mem_union.mp h with a|d
      · exact validPool.mp (leg.1 e a).1
      · obtain ⟨u,v,f⟩ := dg.1 _ d
        exact ⟨(Finset.mem_filter.mp u).1,(Finset.mem_filter.mp v).1,f⟩
    · intro p hp
      by_cases occ : occupied A p
      · obtain ⟨e,hm,ht⟩ := occ
        refine ⟨e,⟨Finset.mem_union_left _ hm,ht⟩,?_⟩
        rintro f ⟨hf,ft⟩
        rcases Finset.mem_union.mp hf with a|d
        · rcases ht with rfl|rfl
          · exact leg.2 e hm f a (Or.inl ft)
          · exact leg.2 e hm f a (Or.inr ft)
        · exact False.elim (residual_free d ft ⟨e,hm,ht⟩)
      · obtain ⟨e,⟨he,ht⟩,uq⟩ := dg.2 p (Finset.mem_filter.mpr ⟨hp,occ⟩)
        refine ⟨e,⟨Finset.mem_union_right _ he,ht⟩,?_⟩
        rintro f ⟨hf,ft⟩
        rcases Finset.mem_union.mp hf with a|d
        · exact False.elim (occ ⟨_,a,ft⟩)
        · exact uq _ ⟨d,ft⟩
  · ext e
    constructor
    · intro h
      obtain ⟨hm,st⟩ := Finset.mem_filter.mp h
      rcases Finset.mem_union.mp hm with a|d
      · exact a
      · have eq := ((mem_shots _ _).mp d).2
        exact False.elim (not_straight_d _ (eq ▸ st))
    · intro a
      exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ a,(leg.1 _ a).2⟩

/-- A canonical explicit necessary and sufficient criterion, including
uniqueness of the matching for every admissible set of straight edges. -/
theorem prescribed_iff (V : Finset Cell) (A : Matching) :
   (∃! S : Matching, Physical V S ∧ straightSet S=A) ↔ completable V A := by
  constructor
  · rintro ⟨S,⟨p,eq⟩,_⟩
    exact eq ▸ extract p
  · intro h
    have out := restore h
    exact ⟨assemble V A,out,fun S a => straight_set_injective a.1 out.1 (a.2.trans out.2.symm)⟩

def interfaces (V : Finset Cell) (m : ℕ) :=
 (pool V).powerset.filter (fun A => A.card=m ∧ completable V A)

theorem interface_count (V : Finset Cell) (m : ℕ) :
    (interfaces V m).card = Fintype.card (Witness V m) := by
  rw [← exact_count,← Finset.card_image_of_injOn (s:=fibre V m) (f:=straightSet) (by
    intro S hs T ht eq
    exact straight_set_injective ((mem_solutions ..).mp (Finset.mem_filter.mp hs).1)
      ((mem_solutions ..).mp (Finset.mem_filter.mp ht).1) eq)]
  congr 1
  ext A
  constructor
  · intro ha
    obtain ⟨_,len,ok⟩ := Finset.mem_filter.mp ha
    obtain ⟨ph,st⟩ := restore ok
    refine Finset.mem_image.mpr ⟨assemble V A,Finset.mem_filter.mpr
      ⟨(mem_solutions ..).mpr ph,?_⟩,st⟩
    change (straightSet (assemble V A)).card=m
    rwa [st]
  · intro ha
    obtain ⟨M,hM,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hm,score⟩ := Finset.mem_filter.mp hM
    have ok := extract ((mem_solutions ..).mp hm)
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun e he => (ok.1.1 e he).1),score,ok⟩

#print axioms prescribed_iff
#print axioms interface_count
end RectangleAssembly
