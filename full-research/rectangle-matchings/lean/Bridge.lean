import AllBoards
import Rectangle
import Layers
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.Finset.Sort

/-! Relate the two physical input representations: unordered, forward-only
sets (suitable for counting) and order/orientation-independent endpoint lists
(suitable for cut identities). Neither encoding is an axiom. -/
namespace RectangleBridge
open RectangleExact RectangleMatchings

theorem touch_count {es : List RectangleExact.Edge}
    (good : ∀ e∈es,e.1≠e.2) (p : RectangleExact.Cell) :
    @List.count RectangleExact.Cell instBEqOfDecidableEq p (ends es)=es.countP (fun e=>decide (Touch e p)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have ne := good e (.head _)
    have tail := ih (fun f hf => good f (.tail _ hf))
    obtain ⟨x,y⟩ := e
    change x≠y at ne
    by_cases hx : x=p <;> by_cases hy : y=p <;>
      simp_all [ends,Touch,List.count_cons,List.countP_cons,beq_iff_eq]

private theorem count_card (S : Matching) (p : RectangleExact.Cell) :
    S.toList.countP (fun e=>decide (Touch e p))=(S.filter (Touch · p)).card := by
  rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup (S.nodup_toList.filter _)]
  congr 1
  ext e
  simp

private theorem rd_nodup (a b : ℕ) : (cells a b).Nodup :=
  List.Nodup.product (List.nodup_range (n:=a)) (List.nodup_range (n:=b))

theorem toList_perfect {a b} {S : Matching} (h : Physical (board a b) S) :
    Perfect a b S.toList := by
  have hv (e : RectangleExact.Edge) (he : e∈S.toList) : Fwd e.1 e.2 :=
    (h.1 _ (Finset.mem_toList.mp he)).2.2
  have en (e : RectangleExact.Edge) (he : e∈S.toList) : e.1≠e.2 := by
    intro eq
    have x := hv e he
    exact fwd_asymm x (by simpa [eq] using x)
  constructor
  · apply List.perm_iff_count.mpr
    intro p
    rw [touch_count en p,count_card]
    have boardList : p∈cells a b ↔ p∈board a b := by obtain ⟨r,c⟩ := p; simp [cells,board]
    by_cases hp : p∈board a b
    · obtain ⟨e,⟨he,ht⟩,hu⟩ := h.2 p hp
      have eq : S.filter (Touch · p)={e} := by
        ext f; simp only [Finset.mem_filter,Finset.mem_singleton]
        exact ⟨hu f, fun z=>z.symm ▸ ⟨he,ht⟩⟩
      rw [eq,Finset.card_singleton]
      exact (List.count_eq_one_of_mem (rd_nodup ..) (boardList.mpr hp)).symm
    · have none : S.filter (Touch · p)=∅ := by
        apply Finset.eq_empty_iff_forall_not_mem.mpr
        intro e he
        obtain ⟨hm,ht⟩ := Finset.mem_filter.mp he
        obtain ⟨ha,hb,_⟩ := h.1 e hm
        rcases ht with rfl|rfl <;> contradiction
      rw [none,Finset.card_empty]
      exact ((List.count_eq_of_nodup (a:=p) (rd_nodup a b)).trans (if_neg (fun hm=>hp (boardList.mp hm)))).symm
  · intro e he
    exact Or.inl (hv e he)

theorem straight_cost (S : Matching) : S.toList.countP straight = cost S := by
  unfold cost
  rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup (S.nodup_toList.filter _)]
  congr 1
  ext e
  simp [straight]

#print axioms toList_perfect
#print axioms straight_cost
end RectangleBridge
