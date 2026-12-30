import Packed
import Bridge

namespace RectangleMinimum
open RectangleAttainment RectanglePacked RectangleBridge RectangleWires RectangleExact
open RectangleMatchings RectangleLayers RectangleCutCounts

private theorem ordinal_value {a b} (p : Point a b) :
    ((ordinal p : ℕ):ℤ)=lev p + (a:ℤ)-1 := by
  obtain ⟨⟨r,hr⟩,⟨c,hc⟩⟩ := p
  change (((c:ℤ)-(r:ℤ)+(a:ℤ)-1).toNat : ℤ) = (c:ℤ)-(r:ℤ)+(a:ℤ)-1
  omega

private theorem leaving_index {a b} (ha : 0<a) (hab : a≤b) (even : (a*b)%2=0) (p : Point a b)
    (h : lev (physicalMate ha hab even p)=lev p+1) :
    ((physicalSlots ha hab even p).val).2=leave (gridChain a b ha hab even) (ordinal p) := by
  let C := gridChain a b ha hab even
  let e := physicalSlots ha hab even
  let f := physicalMate ha hab even
  let v := e p
  let w : Slots C := ⟨mate C v.val,(mate_involution _ _ v.property).1⟩
  have eq : e (f p)=w := e.apply_symm_apply w
  have hOrd : ordinal (f p)=ordinal p+1 := by
    have x := ordinal_value p; have y := ordinal_value (f p)
    change lev (f p)=lev p+1 at h
    omega
  have forward : (mate C (v.val.1,v.val.2)).1=v.val.1+1 := by
    change w.val.1=v.val.1+1
    rw [← eq]
    exact hOrd
  exact ((forward_cross_iff C _ _).mp forward).2

theorem crossing_edge_unique {a b} (ha : 0<a) (hab : a≤b) (even : (a*b)%2=0)
    (k : ℤ) (e f : Edge) (he : e∈official ha hab even) (hf : f∈official ha hab even)
    (ce : cross k e=true) (cf : cross k f=true) : e=f := by
  obtain ⟨x,ex,lx,ux⟩ := low_witness ha hab even he _ ce
  obtain ⟨y,fy,ly,uy⟩ := low_witness ha hab even hf _ cf
  have o : ordinal x=ordinal y := by unfold ordinal; rw [lx,ly]
  have ix := leaving_index ha hab even x (by rw [ux,lx])
  have iy := leaving_index ha hab even y (by rw [uy,ly])
  have xy : x=y := by
    apply (physicalSlots ha hab even).injective
    apply Subtype.ext; apply Prod.ext
    · exact o
    · rw [ix,iy,o]
  rw [ex,fy,xy]

private theorem bool_count (S : Matching) (g : Edge→Bool) :
    S.toList.countP g=(S.filter (fun e=>g e=true)).card := by
  rw [List.countP_eq_length_filter,← List.toFinset_card_of_nodup (S.nodup_toList.filter _)]
  congr 1
  ext e
  simp

/-- An admissible global physical matching attaining *all* odd interfaces
simultaneously. This is stronger than a certificate for one example. -/
theorem official_cost {a b} (ha : 0<a) (hab : a≤b) (even : (a*b)%2=0) :
    cost (official ha hab even) = forcedCuts a b (allCuts a b) := by
  let S := official ha hab even
  have ok := toList_perfect (official_physical ha hab even)
  rw [← straight_cost]
  apply (reaches_parity_bound_iff ok).mpr
  intro k _
  rw [bool_count]
  apply Finset.card_le_one.mpr
  intro e he f hf
  obtain ⟨em,ec⟩ := Finset.mem_filter.mp he
  obtain ⟨fm,fc⟩ := Finset.mem_filter.mp hf
  exact crossing_edge_unique ha hab even k e f em fm ec fc

/-- Actual minimum and attainment for both parity subfamilies of even shorter side. -/
theorem even_short_exact_minimum (m b : ℕ) (hm : 0<m) (hb : 2*m≤b) :
    let s := if m%2=0 then 2*m else b
    (∃ S, Physical (board (2*m) b) S ∧ cost S=s) ∧
    (∀ T, Physical (board (2*m) b) T → s≤cost T) := by
  have ha : 0<2*m := by omega
  have area : ((2*m)*b)%2=0 := by rw [Nat.mul_assoc]; omega
  refine ⟨⟨official ha hb area, official_physical ha hb area,?_⟩,?_⟩
  · rw [official_cost,even_short_forced m b hm hb]
  · intro T h
    rw [← straight_cost]
    exact even_short_grid_lower hm hb (toList_perfect h)

/-- Every even-area rectangle with odd shorter side has this exact minimum. -/
theorem odd_short_exact_minimum (m s : ℕ) (hs : 0<s) :
    (∃ S, Physical (board (2*m+1) (2*m+2*s)) S ∧ cost S=2*m+s+m%2) ∧
    (∀ T, Physical (board (2*m+1) (2*m+2*s)) T → 2*m+s+m%2≤cost T) := by
  have ha : 0<2*m+1 := by omega
  have hab : 2*m+1≤2*m+2*s := by omega
  have area : ((2*m+1)*(2*m+2*s))%2=0 := by
    have e : (2*m+1)*(2*m+2*s)=2*((2*m+1)*(m+s)) := by
      rw [← Nat.mul_add]; ac_rfl
    rw [e]; omega
  refine ⟨⟨official ha hab area,official_physical ha hab area,?_⟩,?_⟩
  · rw [official_cost,odd_short_forced m s hs]
  · intro T h
    rw [← straight_cost]
    exact odd_short_grid_lower hs (toList_perfect h)

#print axioms official_cost
#print axioms even_short_exact_minimum
#print axioms odd_short_exact_minimum
end RectangleMinimum
