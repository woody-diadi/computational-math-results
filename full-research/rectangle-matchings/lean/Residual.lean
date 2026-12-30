import Enumeration

/-! Reconstruction from a set of prescribed straight edges. Along each diagonal
the first still-free cell is forced to point forward, the next one backward,
and so on, restarting at every hole. This gives a directly computable extension
test without enumerating diagonal placements. -/
namespace RectangleResidual
open RectangleExact RectangleEnumeration

/-- At a residual cell: does it start a diagonal domino?
At a left or top edge there is no incoming diagonal. -/
def fire (V : Finset Cell) : ℕ → ℕ → Bool
 | 0,c => decide ((0,c)∈V)
 | r+1,0 => decide ((r+1,0)∈V)
 | r+1,c+1 => decide ((r+1,c+1)∈V) && !fire V r c

theorem fire_mem (V : Finset Cell) (r c : ℕ) (h : fire V r c=true) : (r,c)∈V := by
  cases r <;> cases c <;> simp_all [fire]

def shots (V : Finset Cell) := (V.filter (fun p => fire V p.1 p.2)).image dEdge

theorem mem_shots (V : Finset Cell) (e : Edge) :
    e ∈ shots V ↔ fire V e.1.1 e.1.2=true ∧ e=dEdge e.1 := by
  constructor
  · intro h; obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
    exact ⟨(Finset.mem_filter.mp hp).2,rfl⟩
  · rintro ⟨h,eq⟩
    exact Finset.mem_image.mpr ⟨e.1,Finset.mem_filter.mpr ⟨fire_mem V _ _ h,h⟩,eq.symm⟩

def closed (V : Finset Cell) : Prop :=
  ∀ p ∈ V, fire V p.1 p.2=true → (p.1+1,p.2+1)∈V
instance (V : Finset Cell) : Decidable (closed V) := by unfold closed; infer_instance

theorem diag_closed {V : Finset Cell} : Physical V (shots V) ↔ closed V := by
  constructor
  · intro h p _ hp
    have f : dEdge p∈shots V := (mem_shots ..).mpr ⟨hp,rfl⟩
    exact (h.1 _ f).2.1
  · intro cls
    constructor
    · intro e he
      obtain ⟨hf,eq⟩ := (mem_shots ..).mp he
      have hv := fire_mem V _ _ hf
      exact ⟨hv, eq ▸ cls e.1 hv hf, eq ▸ Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
    · intro p hp
      obtain ⟨r,c⟩ := p
      have cand (e : Edge) (he : e∈shots V ∧ Touch e (r,c)) :
          (e=dEdge (r,c) ∧ fire V r c=true) ∨
            (∃ u v, r=u+1 ∧ c=v+1 ∧ e=dEdge (u,v) ∧ fire V u v=true) := by
        obtain ⟨hf,eq⟩ := (mem_shots ..).mp he.1
        rcases he.2 with out|inc
        · have x : e=dEdge (r,c) := eq.trans (congrArg dEdge out)
          exact Or.inl ⟨x,by rw [out] at hf; exact hf⟩
        · have coords : (e.1.1+1,e.1.2+1)=(r,c) := (congrArg Prod.snd eq).symm.trans inc
          obtain ⟨hr,hc⟩ := Prod.mk.inj coords
          exact Or.inr ⟨_,_,hr.symm,hc.symm,eq,hf⟩
      have exOut (hf : fire V r c=true) :
          ∃! e, e∈shots V ∧ Touch e (r,c) := by
        refine ⟨dEdge (r,c),⟨(mem_shots ..).mpr ⟨hf,rfl⟩,Or.inl rfl⟩,?_⟩
        intro e h
        rcases cand e h with ⟨eq,_⟩|⟨u,v,rfl,rfl,_,prior⟩
        · exact eq
        · simp [fire,prior] at hf
      cases r with
      | zero => exact exOut (by simpa [fire] using hp)
      | succ r =>
        cases c with
        | zero => exact exOut (by simpa [fire] using hp)
        | succ c =>
          by_cases prior : fire V r c=true
          · have off : fire V (r+1) (c+1)=false := by simp [fire,prior]
            refine ⟨dEdge (r,c),⟨(mem_shots ..).mpr ⟨prior,rfl⟩,Or.inr rfl⟩,?_⟩
            intro e h
            rcases cand e h with ⟨_,yes⟩|⟨u,v,hu,hv,eq,_⟩
            · simp [off] at yes
            · have ur : u=r := by omega
              have vr : v=c := by omega
              simpa only [ur,vr] using eq
          · exact exOut (by simp [fire,hp,prior])

theorem shots_uniq {V : Finset Cell} (c : closed V) :
    ∃! S : Matching, Physical V S ∧ straightSet S=∅ := by
  have st : straightSet (shots V)=∅ := by
    ext e
    simp only [Finset.not_mem_empty, iff_false]
    intro h
    obtain ⟨s,t⟩ := Finset.mem_filter.mp h
    have eq := ((mem_shots ..).mp s).2
    exact not_straight_d _ (eq ▸ t)
  exact ⟨shots V,⟨diag_closed.mpr c,st⟩,
    fun T h => straight_set_injective h.1 (diag_closed.mpr c) (h.2.trans st.symm)⟩

private theorem owner_eq {V : Finset Cell} {S : Matching} (h : Physical V S)
    {e f p} (h₁ : e∈S) (h₂ : f∈S) (t₁ : Touch e p) (t₂ : Touch f p) : e=f := by
  obtain ⟨x,y,_⟩ := h.1 e h₁
  have mem : p∈V := by rcases t₁ with rfl|rfl <;> assumption
  obtain ⟨_,_,un⟩ := h.2 p mem
  exact (un e ⟨h₁,t₁⟩).trans (un f ⟨h₂,t₂⟩).symm

/-- Necessity: any purely diagonal physical solution agrees with the
deterministic forward scan, including gaps and top/left boundaries. -/
theorem any_diag_eq_shots {V : Finset Cell} {S : Matching} (ph : Physical V S)
    (allD : ∀ e ∈ S, e=dEdge e.1) : S=shots V := by
  have rule (r c : ℕ) (hv : (r,c)∈V) :
      dEdge (r,c)∈S ↔ ¬∃ u v, (u+1,v+1)=(r,c) ∧ dEdge (u,v)∈S := by
    constructor
    · rintro hx ⟨u,v,coords,he⟩
      have eq := owner_eq ph hx he (Or.inl rfl) (Or.inr coords)
      have er := congrArg (fun e : Edge => e.1.1) eq
      have x := congrArg Prod.fst coords
      dsimp [dEdge] at er x
      omega
    · intro no
      obtain ⟨e,⟨he,it⟩,_⟩ := ph.2 _ hv
      have dep := allD e he
      rcases it with ep|ep
      · have fwd : e=dEdge (r,c) := dep.trans (congrArg dEdge ep)
        rwa [←fwd]
      · have coords : (e.1.1+1,e.1.2+1)=(r,c) := (congrArg Prod.snd dep).symm.trans ep
        exact False.elim (no ⟨_,_,coords,dep ▸ he⟩)
  have model (r c : ℕ) : dEdge (r,c)∈S ↔ fire V r c=true := by
    induction r generalizing c with
    | zero =>
      by_cases hv : (0,c)∈V
      · rw [rule 0 c hv]
        simp [fire,hv]
      · simp [fire,hv]
        intro he; exact hv (ph.1 _ he).1
    | succ r ih =>
      cases c with
      | zero =>
        by_cases hv : (r+1,0)∈V
        · rw [rule _ _ hv]; simp [fire,hv]
        · simp [fire,hv]; intro he; exact hv (ph.1 _ he).1
      | succ c =>
        by_cases hv : (r+1,c+1)∈V
        · rw [rule _ _ hv]
          simp [fire,hv,ih]
        · simp [fire,hv]; intro he; exact hv (ph.1 _ he).1
  ext e
  rw [mem_shots]
  constructor
  · intro he
    have eq := allD _ he
    exact ⟨(model ..).mp (eq ▸ he),eq⟩
  · rintro ⟨h,eq⟩
    exact eq.symm ▸ (model ..).mpr h

theorem diagonal_solution_iff (V : Finset Cell) :
    (∃ S : Matching, Physical V S ∧ ∀ e∈S, e=dEdge e.1) ↔ closed V := by
  constructor
  · rintro ⟨S,ph,diag⟩
    exact diag_closed.mp ((any_diag_eq_shots ph diag) ▸ ph)
  · intro h
    exact ⟨shots V,diag_closed.mpr h,fun e he => ((mem_shots ..).mp he).2⟩

#print axioms any_diag_eq_shots
#print axioms diagonal_solution_iff
#print axioms diag_closed
#print axioms shots_uniq
end RectangleResidual
