import Bridge
import Mathlib.Data.Fintype.Card

namespace RectangleAnyParity
open RectangleExact RectangleMatchings RectangleBridge
private theorem count_card (S : Matching) (p : RectangleExact.Cell) :
    S.toList.countP (fun e=>decide (Touch e p))=(S.filter (Touch · p)).card := by
  rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup (S.nodup_toList.filter _)]
  congr 1
  ext e
  simp

theorem ends_perm {V : Finset RectangleExact.Cell} {S : Matching} (h : Physical V S) :
    (ends S.toList).Perm V.toList := by
  have hv (e : RectangleExact.Edge) (he : e∈S.toList) : Fwd e.1 e.2 :=
    (h.1 _ (Finset.mem_toList.mp he)).2.2
  have en (e : RectangleExact.Edge) (he : e∈S.toList) : e.1≠e.2 := by
    intro eq
    have x := hv e he
    exact fwd_asymm x (by simpa [eq] using x)
  apply List.perm_iff_count.mpr
  intro p
  rw [touch_count en p,count_card]
  by_cases hp : p∈V
  · obtain ⟨e,⟨he,ht⟩,hu⟩ := h.2 p hp
    have eq : S.filter (Touch · p)={e} := by
      ext f; simp only [Finset.mem_filter,Finset.mem_singleton]
      exact ⟨hu f, fun z=>z.symm ▸ ⟨he,ht⟩⟩
    rw [eq,Finset.card_singleton]
    exact (List.count_eq_one_of_mem V.nodup_toList (Finset.mem_toList.mpr hp)).symm
  · have none : S.filter (Touch · p)=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro e he
      obtain ⟨hm,ht⟩ := Finset.mem_filter.mp he
      obtain ⟨ha,hb,_⟩ := h.1 e hm
      rcases ht with rfl|rfl <;> contradiction
    rw [none,Finset.card_empty]
    exact ((List.count_eq_of_nodup (a:=p) V.nodup_toList).trans (if_neg (fun hm=>hp (Finset.mem_toList.mp hm)))).symm

theorem filter_card {T : Type*} [DecidableEq T] (V : Finset T) (P : T→Bool) :
    V.toList.countP P=(V.filter (fun v=>P v=true)).card := by
  rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup (V.nodup_toList.filter _)]
  congr 1
  ext e
  simp

theorem cut_parity {V : Finset RectangleExact.Cell} {S : Matching} (ph : Physical V S) (j : ℤ) :
  ((V.filter (fun v=>leftOf j v=true)).card)%2=((S.filter (fun e=>cross j e=true)).card)%2 := by
  rw [←filter_card,←filter_card]
  have p:=List.Perm.countP_eq (leftOf j) (ends_perm ph)
  have c:=cut_decomposition (leftOf j) S.toList
  unfold cross
  omega

#print axioms cut_parity
end RectangleAnyParity
