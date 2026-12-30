import Minimum

/-! The first half of the global enumeration bijection: straight edges
determine *any* matching, and optimal ones have a single specified
straight edge at exactly the odd cuts. The injectivity statement works for
arbitrary finite subsets of the grid, even without optimality. -/
namespace RectangleEnumeration
open RectangleExact RectangleMatchings RectangleBridge RectangleMinimum

def isStraight (e : Edge) : Prop := e.1.1=e.2.1 ∨ e.1.2=e.2.2
instance (e : Edge) : Decidable (isStraight e) := by unfold isStraight; infer_instance
def straightSet (S : Matching) := S.filter isStraight

def dEdge (p : RectangleExact.Cell) : Edge := (p,(p.1+1,p.2+1))

theorem not_straight_d (p : RectangleExact.Cell) : ¬isStraight (dEdge p) := by
  simp [dEdge,isStraight]

private theorem diagonal_of_not_straight {e : Edge} (h : Fwd e.1 e.2) (hn : ¬isStraight e) :
    e=dEdge e.1 := by
  obtain ⟨⟨r,c⟩,⟨s,t⟩⟩ := e
  simp only [Fwd,isStraight] at h hn
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact False.elim (hn (Or.inl h₁))
  · exact False.elim (hn (Or.inr h₂))
  · subst s; subst t; rfl

private theorem common_owner {V : Finset RectangleExact.Cell} {S : Matching}
    (h : Physical V S) {e f p} (em : e∈S) (fm : f∈S)
    (it : Touch e p) (jt : Touch f p) : e=f := by
  obtain ⟨a,b,_⟩ := h.1 _ em
  have inp : p ∈ V := by rcases it with rfl|rfl <;> assumption
  obtain ⟨_,_,u⟩ := h.2 p inp
  exact (u _ ⟨em,it⟩).trans (u _ ⟨fm,jt⟩).symm

private theorem transfers_str {S T : Matching} (x : straightSet S=straightSet T)
    {e : Edge} (st : isStraight e) : e∈S ↔ e∈T := by
  have h : e∈straightSet S ↔ e∈straightSet T := by rw [x]
  simpa [straightSet,st] using h

theorem straight_set_injective {V : Finset RectangleExact.Cell} {S T : Matching}
    (hS : Physical V S) (hT : Physical V T) (same : straightSet S=straightSet T) : S=T := by
  have both (r : ℕ) (c : ℕ) : dEdge (r,c)∈S ↔ dEdge (r,c)∈T := by
    induction r using Nat.strong_induction_on generalizing c with
    | h r ih =>
      have one (A B : Matching) (a : Physical V A) (b : Physical V B)
          (ss : straightSet A=straightSet B)
          (lower : ∀ u<r, ∀ v, dEdge (u,v)∈B → dEdge (u,v)∈A)
          (thisE : dEdge (r,c)∈A) : dEdge (r,c)∈B := by
        have inn : (r,c)∈V := (a.1 _ thisE).1
        obtain ⟨e,⟨em,et⟩,_⟩ := b.2 (r,c) inn
        by_cases st : isStraight e
        · have am := (transfers_str ss st).mpr em
          have eq := common_owner a am thisE et (Or.inl rfl)
          exact False.elim (not_straight_d _ (eq ▸ st))
        · have fw := (b.1 e em).2.2
          have de := diagonal_of_not_straight fw st
          obtain ⟨⟨u,v⟩,⟨w,z⟩⟩ := e
          change ((u,v),(w,z))=dEdge (u,v) at de
          rw [de] at em et
          rcases et with (he|he)
          · change (u,v)=(r,c) at he; rwa [← he]
          · change (u+1,v+1)=(r,c) at he
            have ur := congrArg Prod.fst he
            have ul : u<r := by dsimp at ur; omega
            have am := lower u ul v em
            have eq := common_owner a am thisE (Or.inr he) (Or.inl rfl)
            have neq := congrArg (fun (x : Edge)=>x.1.1) eq
            simp [dEdge] at neq
            omega
      exact ⟨one S T hS hT same (fun u hu v => (ih u hu v).mpr),
        one T S hT hS same.symm (fun u hu v => (ih u hu v).mp)⟩
  ext e
  by_cases hs : isStraight e
  · exact transfers_str same hs
  by_cases fw : Fwd e.1 e.2
  · have de := diagonal_of_not_straight fw hs
    have z := both e.1.1 e.1.2
    simpa only [← de] using z
  · exact ⟨fun he=>False.elim (fw (hS.1 e he).2.2), fun he=>False.elim (fw (hT.1 e he).2.2)⟩

/-- Under a minimizing score, independently at each interface the physical
crossing number is exactly 0 or 1 as determined by its prefix size. -/
theorem exact_interface_count {a b} {S : Matching} (h : Physical (board a b) S)
    (tight : cost S=forcedCuts a b (allCuts a b)) (k : ℤ) (hk : k∈allCuts a b) :
    S.toList.countP (cross k)=(cells a b).countP (leftOf k)%2 := by
  have hp := toList_perfect h
  have bound : ∀ k ∈ allCuts a b, S.toList.countP (cross k)≤1 :=
    (reaches_parity_bound_iff hp).mp ((straight_cost S).trans tight)
  have hx := bound k hk
  have pp := genuine_cut_parity hp k
  omega

#print axioms straight_set_injective
#print axioms exact_interface_count
end RectangleEnumeration
