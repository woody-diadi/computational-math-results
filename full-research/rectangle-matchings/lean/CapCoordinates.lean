import CapParity
import Mathlib.Data.Fintype.EquivFin
import Enumeration

namespace RectangleCapCoordinates
open RectangleExact RectangleMatchings RectangleCapGeometry RectangleCapParity RectangleEnumeration

def low (e : Edge) := if level e.1<level e.2 then e.1 else e.2
def high (e : Edge) := if level e.1<level e.2 then e.2 else e.1

theorem ends_or (e : Edge) : (e=(low e,high e) ∨ e=(high e,low e)) := by
  by_cases h : level e.1<level e.2 <;> simp [low,high,h]

theorem low_min (e : Edge) : level (low e)=min (level e.1) (level e.2) := by
  by_cases h : level e.1<level e.2 <;> simp [low,h] <;> omega
theorem high_max (e : Edge) : level (high e)=max (level e.1) (level e.2) := by
  by_cases h : level e.1<level e.2 <;> simp [high,h] <;> omega

theorem near {e : Edge} (fw : Fwd e.1 e.2) (s : isStraight e) :
    level (high e)=level (low e)+1 := by
  obtain ⟨⟨r,c⟩,⟨x,y⟩⟩:=e
  rw [high_max,low_min]
  simp only [Fwd,isStraight,level] at *
  omega

theorem crossed {e : Edge} (fw : Fwd e.1 e.2) (z : ℤ) :
  cross z e=true ↔ isStraight e ∧ level (low e)=z := by
  constructor
  · intro he
    have h:=crossing_is_unique (Or.inl fw) z he
    exact ⟨of_decide_eq_true h.1,(low_min e).trans h.2.symm⟩
  · rintro ⟨s,eq⟩
    have n:=near fw s
    rw [low_min] at eq
    rw [low_min,high_max] at n
    unfold cross leftOf
    by_cases hl : level e.1≤z <;> by_cases hr : level e.2≤z <;> simp [hl,hr] <;> omega

theorem both_mem {m n} {e : Edge} (a : e.1∈cap m n) (b : e.2∈cap m n) :
    low e∈cap m n ∧ high e∈cap m n := by
  by_cases le : level e.1<level e.2 <;> simp [low,high,le,a,b]

def cutNo {m n : ℕ} {S : Matching} (ph : Physical (cap m n) S) (e : ↑(straightSet S)) : Fin (n+2) :=
 ⟨(level (low e.val)+1).toNat, by
    have ⟨es,st⟩:=Finset.mem_filter.mp e.property
    obtain ⟨l,r,fw⟩:=ph.1 e.val es
    have h:=both_mem l r
    have dn:=near fw st
    have b:=bounds h.2
    change -1≤level (high e.val) ∧ level (high e.val)≤(n:ℤ)+1 at b
    omega⟩

theorem cutNo_val {m n : ℕ} {S : Matching} (ph : Physical (cap m n) S) (e : ↑(straightSet S)) :
    ((cutNo ph e).val:ℤ)=level (low e.val)+1 := by
  have ⟨es,_⟩:=Finset.mem_filter.mp e.property
  obtain ⟨l,r,_⟩:=ph.1 e.val es
  have p:=(bounds (both_mem l r).1).1
  change -1≤level (low e.val) at p
  unfold cutNo; simp only; omega

theorem onto {m n : ℕ} (pos : 0<m) {S : Matching} (ph : Physical (cap m n) S) :
    Function.Surjective (cutNo ph) := by
  intro j
  obtain ⟨e,he,hc⟩:=compulsory pos ph j
  obtain ⟨st,lowj⟩:=(crossed (ph.1 _ he).2.2 _).mp hc
  let t : ↑(straightSet S):=⟨e,Finset.mem_filter.mpr ⟨he,st⟩⟩
  refine ⟨t,Fin.ext ?_⟩
  have eq:=cutNo_val ph t
  change ((cutNo ph t).val:ℤ)=level (low e)+1 at eq
  omega

theorem cost_bound {m n : ℕ} (pos : 0<m) {S : Matching} (ph : Physical (cap m n) S) :
    n+2≤cost S := by
  have b:=Fintype.card_le_of_surjective (cutNo ph) (onto pos ph)
  simpa [cost,straightSet,isStraight] using b

theorem per_cut {m n : ℕ} (pos : 0<m) {S : Matching} (ph : Physical (cap m n) S)
    (costeq : cost S=n+2) :
    Function.Bijective (cutNo ph) := by
  have sz : Fintype.card ↑(straightSet S)=Fintype.card (Fin (n+2)) := by
    simpa [straightSet,cost,isStraight] using costeq
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨onto pos ph,sz⟩

#print axioms cost_bound
#print axioms per_cut
end RectangleCapCoordinates
