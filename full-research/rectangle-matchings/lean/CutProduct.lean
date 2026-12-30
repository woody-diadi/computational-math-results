import Product

/-! Every even-prefix cut, simultaneously, separates the optimal configuration
space of the labelled rectangle into independent pieces. -/
namespace RectangleCutProduct
open RectangleExact RectangleProduct RectangleEnumeration RectanglePacked RectangleMinimum
open RectangleBridge RectangleMatchings

theorem all_cost_lower {a b} {S : Matching} (ph : Physical (board a b) S) :
    forcedCuts a b (allCuts a b)≤cost S := by
  have z := parity_defect_identity (toList_perfect ph)
  rw [straight_cost] at z
  omega

theorem genuine_optimum {a b} (ha : 0<a) (hab : a≤b) (even : (a*b)%2=0) :
  official ha hab even ∈ winners (board a b) := by
  apply win_iff.mpr
  exact ⟨official_physical ha hab even, fun _ h => official_cost ha hab even ▸ all_cost_lower h⟩

theorem winner_cost {a b} (ha : 0<a) (hab : a≤b) (even : (a*b)%2=0)
    {S : Matching} (hw : S∈winners (board a b)) : cost S=forcedCuts a b (allCuts a b) := by
  obtain ⟨h,lo⟩ := win_iff.mp hw
  have u := lo _ (official_physical ha hab even)
  rw [official_cost] at u
  exact Nat.le_antisymm u (all_cost_lower h)

theorem even_cut_never_crossed {a b} (ha : 0<a) (hab : a≤b) (even : (a*b)%2=0)
    (k : ℤ) (hk : k∈allCuts a b) (prefixEven : (cells a b).countP (leftOf k)%2=0)
    {S : Matching} (hw : S∈winners (board a b)) : noCross S (leftOf k) := by
  have hc := exact_interface_count (win_iff.mp hw).1 (winner_cost ha hab even hw) k hk
  rw [prefixEven] at hc
  intro e he
  by_contra ne
  have xx : cross k e=true := by simpa [cross] using ne
  have pos : 0<S.toList.countP (cross k) :=
    List.countP_pos_iff.mpr ⟨e,Finset.mem_toList.mpr he,xx⟩
  omega

def evenCuts (a b : ℕ) :=
  (allCuts a b).filter (fun k => decide ((cells a b).countP (leftOf k)%2=0))

/-- Count of *actual labelled minimizers* factors across all even interfaces,
not just a prediction for the proposed hole model. -/
theorem full_factorization {a b} (ha : 0<a) (hab : a≤b) (even : (a*b)%2=0) :
    Fintype.card (Witness (board a b) (forcedCuts a b (allCuts a b))) =
      pieceProduct ((evenCuts a b).map leftOf) (board a b) := by
  have wf : winners (board a b)=fibre (board a b) (forcedCuts a b (allCuts a b)) := by
    ext M
    constructor
    · intro hw
      exact Finset.mem_filter.mpr ⟨(mem_solutions ..).mpr (win_iff.mp hw).1,winner_cost ha hab even hw⟩
    · intro hm
      obtain ⟨s,m⟩ := Finset.mem_filter.mp hm
      exact win_iff.mpr ⟨(mem_solutions ..).mp s,fun T ht => m ▸ all_cost_lower ht⟩
  rw [← exact_count,←wf]
  apply count_pieces _ (genuine_optimum ha hab even)
  intro f hf M hm
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hf
  obtain ⟨inK,par⟩ := List.mem_filter.mp hk
  exact even_cut_never_crossed ha hab even k inK (of_decide_eq_true par) hm

#print axioms full_factorization
end RectangleCutProduct
