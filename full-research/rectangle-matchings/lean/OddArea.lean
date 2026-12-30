import AllBoards
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace RectangleOddArea
open RectangleExact
private def ends (e : Edge) : Finset Cell := {e.1,e.2}

theorem area_twice {V : Finset Cell} {S : Matching} (h : Physical V S) :
    V.card = 2*S.card := by
  classical
  have cover : S.biUnion ends = V := by
    ext p
    constructor
    · intro hp
      obtain ⟨e,he,hm⟩:=Finset.mem_biUnion.mp hp
      have mem:=h.1 _ he
      rcases (show p=e.1 ∨ p=e.2 by simpa [ends] using hm) with rfl|rfl
      · exact mem.1
      · exact mem.2.1
    · intro hp
      obtain ⟨e,⟨ed,ht⟩,_⟩:=h.2 p hp
      exact Finset.mem_biUnion.mpr ⟨e,ed,by simpa [ends,Touch,eq_comm] using ht⟩
  have disj : ((↑S : Set Edge)).PairwiseDisjoint ends := by
    intro e he f hf ne
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have et : Touch e p := by simpa [Touch,ends,eq_comm] using hp
    have ft : Touch f p := by simpa [Touch,ends,eq_comm] using hq
    have v : p∈V := cover ▸ Finset.mem_biUnion.mpr ⟨e,he,hp⟩
    obtain ⟨_,_,un⟩:=h.2 p v
    exact ne ((un e ⟨he,et⟩).trans (un f ⟨hf,ft⟩).symm)
  have sz (e : Edge) (he : e∈S) : (ends e).card=2 := by
    have fw:=(h.1 _ he).2.2
    have ne : e.1≠e.2 := by intro e'; rw [e'] at fw; exact fwd_asymm fw fw
    simp [ends,ne]
  calc
    V.card = (S.biUnion ends).card := congrArg Finset.card cover.symm
    _=∑e∈S,(ends e).card := Finset.card_biUnion disj
    _=∑_e∈S,2 := Finset.sum_congr rfl sz
    _=2*S.card := by simp [Nat.mul_comm]

theorem odd_by_odd_no_matching {a b : ℕ} (ha : a%2=1) (hb : b%2=1) {S : Matching} :
    ¬Physical (board a b) S := by
  intro h
  have H:=area_twice h
  simp [board] at H
  have ar : a*b%2=1 := by rw [Nat.mul_mod,ha,hb]
  omega

#print axioms odd_by_odd_no_matching
end RectangleOddArea
