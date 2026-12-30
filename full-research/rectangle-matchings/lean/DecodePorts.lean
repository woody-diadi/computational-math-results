import Observed
import PortClosure
namespace RectangleDecodePorts
open RectangleExact RectangleEnumeration RectangleCapGeometry RectangleCapCoordinates RectangleAssembly
open RectangleTransfer RectangleRows RectangleIndependent RectanglePorts RectangleLinewise
open RectangleObserved RectangleResidual RectanglePortEdges

private theorem touchLow (e : Edge) : Touch e (low e) := by
  by_cases z : RectangleMatchings.level e.1<RectangleMatchings.level e.2 <;> simp [Touch,low,z]
private theorem touchHigh (e : Edge) : Touch e (high e) := by
  by_cases z : RectangleMatchings.level e.1<RectangleMatchings.level e.2 <;> simp [Touch,high,z]
private theorem same_touch {V A} (h : legal V A) {e f : Edge} (he : e∈A) (hf : f∈A)
    {x} (te : Touch e x) (tf : Touch f x) : f=e := by
  apply h.2 e he f hf
  rcases te with l|r
  · exact .inl (l.symm ▸ tf)
  · exact .inr (r.symm ▸ tf)

private theorem closed_at {V : Finset Cell} (h : closed V) (d : ℤ) : closed (slice V d) := by
  by_cases hd : d∈V.image RectangleLinewise.level
  · exact (closed_slices V).mp h d hd
  · have none : slice V d=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro x hx
      obtain ⟨v,eq⟩:=Finset.mem_filter.mp hx
      exact hd (Finset.mem_image.mpr ⟨x,v,eq⟩)
    simp [none,closed]

theorem from_observed {m n} (o : Table m n) (good : completable (cap m n) (image o)) :
    ok (raw o) := by
  constructor
  · intro v
    have h:=closed_at good.2 (v.val:ℤ)
    rw [RectanglePortClosure.slice_free,middle_slice m n v,free_double
      (x:=high (o.e v.castSucc)) (y:=low (o.e v.succ)) (fun z hz=>RectangleObserved.occupied_middle o v
      (by have a:=level_row hz; exact a.trans (by simp)))] at h
    rw [center_high,center_low] at h
    have ne : (raw o v).1≠(raw o v).2 := by
      intro eq
      have same : high (o.e v.castSucc)=low (o.e v.succ) := by
        rw [center_high,center_low,eq]
      have te:=touchHigh (o.e v.castSucc)
      rw [same] at te
      have e':=same_touch good.1 (e:=o.e v.castSucc) (f:=o.e v.succ)
         (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩)
         (Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩) te (touchLow _)
      have idx:=e_inj o e'
      have inequ:=congrArg Fin.val idx
      simp at inequ
    have yes:=(D_physical (raw o v).1 (raw o v).2 ne 0 v.val).mpr h
    by_contra bad
    simp [D,bad] at yes
  · intro v
    let j:=v.castSucc.succ
    have h:=o.fwd j
    have alt : Fwd (low (o.e j)) (high (o.e j)) ∨ Fwd (high (o.e j)) (low (o.e j)) := by
      by_cases z : RectangleMatchings.level (o.e j).1<RectangleMatchings.level (o.e j).2
      · exact .inl (by simpa [low,high,z] using h)
      · exact .inr (by simpa [low,high,z] using h)
    change Fwd (low (o.e v.castSucc.succ)) (high (o.e v.succ.castSucc)) ∨
      Fwd (high (o.e v.succ.castSucc)) (low (o.e v.castSucc.succ)) at alt
    rw [center_low,center_high] at alt
    simp only [coord,Fin.val_succ,Fin.coe_castSucc,zero_add,Fwd] at alt
    unfold link
    omega

theorem left_hole {m n} (o : Table m n) (good : completable (cap m n) (image o)) :
    low (o.e 0)=lo (raw o) 0 := by
  let x:=low (o.e 0)
  have inc:=(both_mem (o.a 0) (o.b 0)).1
  have ph : RectangleLinewise.level x=(-1) := by simpa [x] using o.lowEq 0
  have pos : 0<m := by have:=(raw o 0).1.isLt; omega
  have mx : x∈slice (cap m n) (-1) := Finset.mem_filter.mpr ⟨inc,ph⟩
  rw [left_slice m n pos] at mx
  obtain ⟨u,hu,ex⟩:=mem_row.mp mx
  have h:=closed_at good.2 (-1)
  rw [RectanglePortClosure.slice_free,left_slice m n pos,free_single (x:=x) (fun z hz=>
    RectangleObserved.occupied_left o (by have er:=level_row hz; exact er.trans (by norm_num))),ex,row_hole _ _ _ _ hu] at h
  have alt:=(o.fwd 0)
  have allowed : Fwd x (high (o.e 0)) ∨ Fwd (high (o.e 0)) x := by
    by_cases z : RectangleMatchings.level (o.e 0).1<RectangleMatchings.level (o.e 0).2 <;>
     simp [x,low,high,z,alt]
  change Fwd x (high (o.e (0:Fin (n+1)).castSucc)) ∨ Fwd (high (o.e (0:Fin (n+1)).castSucc)) x at allowed
  rw [ex,center_high] at allowed
  change x=lo (raw o) 0
  rw [ex,lo_zero]
  apply congrArg (coord 1 0)
  simp only [coord,Fwd,zero_add,Fin.val_zero] at allowed
  unfold endIdx
  omega

theorem right_hole {m n} (o : Table m n) (good : completable (cap m n) (image o)) :
    high (o.e (Fin.last (n+1)))=hi (raw o) (Fin.last (n+1)) := by
  let q:=Fin.last (n+1)
  let x:=high (o.e q)
  have inc:=(both_mem (o.a q) (o.b q)).2
  have ph : RectangleLinewise.level x=(n:ℤ)+1 := by simpa [x,q] using o.highEq q
  have pos : 0<m := by have:=(raw o 0).1.isLt; omega
  have mx : x∈slice (cap m n) ((n:ℤ)+1) := Finset.mem_filter.mpr ⟨inc,ph⟩
  rw [right_slice m n pos] at mx
  obtain ⟨u,hu,ex⟩:=mem_row.mp mx
  have h:=closed_at good.2 ((n:ℤ)+1)
  rw [RectanglePortClosure.slice_free,right_slice m n pos,free_single (x:=x) (fun z hz=>
    RectangleObserved.occupied_right o (by have er:=level_row hz; exact er.trans (by push_cast; omega))),ex,row_hole _ _ _ _ hu] at h
  have alt:=o.fwd q
  have allowed : Fwd (low (o.e q)) x ∨ Fwd x (low (o.e q)) := by
    by_cases z : RectangleMatchings.level (o.e q).1<RectangleMatchings.level (o.e q).2 <;>
     simp [x,low,high,z,alt]
  change Fwd (low (o.e (Fin.last n).succ)) x ∨ Fwd x (low (o.e (Fin.last n).succ)) at allowed
  rw [ex,center_low] at allowed
  change x=hi (raw o) _
  rw [ex,hi_last]
  apply congrArg (coord 0 (n+1))
  simp only [coord,Fwd,zero_add,Fin.val_last] at allowed
  unfold endIdx
  omega

theorem exact_chart {m n} (o : Table m n) (good : completable (cap m n) (image o)) :
    edges (raw o)=image o := by
  have l (v : Fin (n+2)) : low (o.e v)=lo (raw o) v := by
    refine Fin.cases (left_hole o good) (fun r=>?_) v
    rw [lo_succ]; exact center_low o r
  have r (v : Fin (n+2)) : high (o.e v)=hi (raw o) v := by
    refine Fin.lastCases (right_hole o good) (fun j=>?_) v
    rw [hi_cast]; exact center_high o j
  unfold edges image
  apply Finset.image_congr
  intro v _
  unfold one
  rw [←l,←r]
  exact (raw_connect (o.fwd v) (ends_or _)).symm

#print axioms exact_chart
end RectangleDecodePorts
