import Attainment

namespace RectanglePacked
open RectangleAttainment RectangleWires RectangleExact RectangleLayers

theorem val_inj {a b} : Function.Injective (@val a b) := by
  intro x y h
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

theorem val_mem {a b} (x : Point a b) : val x∈board a b :=
  Finset.mem_product.mpr ⟨Finset.mem_range.mpr x.1.isLt,Finset.mem_range.mpr x.2.isLt⟩

def tagged (p q : RectangleExact.Cell) : Edge := if Fwd p q then (p,q) else (q,p)

theorem tagged_symm {p q : RectangleExact.Cell} (h : RectangleMatchings.Allowed (p,q)) :
    tagged p q=tagged q p := by
  rcases h with h|h
  · have h' : Fwd p q := h
    simp [tagged,h',fwd_asymm h']
  · have h' : Fwd q p := h
    simp [tagged,h',fwd_asymm h']

def packed {a b} (f : Point a b → Point a b) : Matching :=
  Finset.univ.image (fun p => tagged (val p) (val (f p)))

/-- A fixed-point-free grid-adjacent involution produces a genuine unoriented
matching. Opposite darts represent one edge. -/
theorem packed_physical {a b} (f : Point a b → Point a b)
    (inv : Function.Involutive f)
    (ok : ∀ p, RectangleMatchings.Allowed (val p,val (f p))) :
    Physical (board a b) (packed f) := by
  constructor
  · intro e he
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp he
    unfold tagged; split
    next h => exact ⟨val_mem _,val_mem _,h⟩
    next no =>
      have h := ok x
      exact ⟨val_mem _,val_mem _, h.resolve_left no⟩
  · intro p hp
    obtain ⟨hr,hc⟩ := Finset.mem_product.mp hp
    let x : Point a b := (⟨p.1,Finset.mem_range.mp hr⟩,⟨p.2,Finset.mem_range.mp hc⟩)
    have vx : val x=p := rfl
    refine ⟨tagged (val x) (val (f x)),⟨Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩,?_⟩,?_⟩
    · unfold tagged Touch; split <;> simp [vx]
    · rintro e ⟨he,ht⟩
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp he
      have cases' : val y=p ∨ val (f y)=p := by unfold Touch tagged at ht; split at ht <;> tauto
      obtain eq|eq := cases'
      · have e := val_inj (eq.trans vx.symm); rw [e]
      · have e := val_inj (eq.trans vx.symm)
        have e' : f x=y := e ▸ inv y
        rw [e,e']
        exact tagged_symm (e ▸ ok y)

def official {a b} (ha : 0<a) (hab : a≤b) (even : (a*b)%2=0) :=
  packed (physicalMate ha hab even)

theorem official_physical {a b} (ha : 0<a) (hab : a≤b) (even : (a*b)%2=0) :
    Physical (board a b) (official ha hab even) :=
  packed_physical _ (fun p=>(physicalMate_law ha hab even p).1)
    (fun p=>(physicalMate_law ha hab even p).2.2)

private theorem up_cuts {p q : RectangleExact.Cell} (h : RectangleMatchings.Allowed (p,q))
    (k : ℤ) (hc : RectangleMatchings.cross k (p,q)=true)
    (le : RectangleMatchings.level p ≤ RectangleMatchings.level q) :
    RectangleMatchings.level p=k ∧ RectangleMatchings.level q=k+1 := by
  obtain ⟨r,c⟩ := p; obtain ⟨s,t⟩ := q
  change (c:ℤ)-(r:ℤ)≤(t:ℤ)-(s:ℤ) at le
  change (c:ℤ)-(r:ℤ)=k ∧ (t:ℤ)-(s:ℤ)=k+1
  simp only [RectangleMatchings.Allowed,RectangleMatchings.Forward] at h
  simp only [RectangleMatchings.cross,RectangleMatchings.leftOf,RectangleMatchings.level,
    bne_iff_ne] at hc
  rcases h with (⟨_,_⟩|⟨_,_⟩|⟨_,_⟩)|(⟨_,_⟩|⟨_,_⟩|⟨_,_⟩) <;>
    by_cases h₁ : (c:ℤ)-(r:ℤ)≤k <;> by_cases h₂ : (t:ℤ)-(s:ℤ)≤k <;> simp_all <;> omega

private theorem tag_cross {p q : RectangleExact.Cell} {k : ℤ} :
    RectangleMatchings.cross k (tagged p q) = RectangleMatchings.cross k (p,q) := by
  unfold tagged
  split
  · rfl
  · simp [RectangleMatchings.cross,bne_comm]

theorem low_witness {a b} (ha : 0<a) (hab : a≤b) (even : (a*b)%2=0) {e : Edge} (he : e∈official ha hab even)
    (k : ℤ) (cut : RectangleMatchings.cross k e=true) :
    ∃ x : Point a b,
      e=tagged (val x) (val (physicalMate ha hab even x)) ∧
      lev x=k ∧ lev (physicalMate ha hab even x)=k+1 := by
  let f := physicalMate ha hab even
  obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp he
  have ok := (physicalMate_law ha hab even p).2.2
  have cr : RectangleMatchings.cross k (val p,val (f p))=true := by rwa [← tag_cross]
  by_cases le : lev p≤lev (f p)
  · exact ⟨p,rfl,up_cuts ok k cr le⟩
  · have cx : RectangleMatchings.cross k (val (f p),val p)=true := by
      simpa [RectangleMatchings.cross,bne_comm] using cr
    have val' := up_cuts (Or.symm ok) k cx (le_of_not_ge le)
    have inv : f (f p)=p := (physicalMate_law ha hab even p).1
    refine ⟨f p,?_,val'.1,?_⟩
    · change tagged (val p) (val (f p))=tagged (val (f p)) (val (f (f p)))
      rw [inv]; exact tagged_symm ok
    · change lev (f (f p))=k+1; rw [inv]; exact val'.2

#print axioms official_physical
#print axioms low_witness
end RectanglePacked
