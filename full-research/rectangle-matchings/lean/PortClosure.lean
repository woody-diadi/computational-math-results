import PortEdges

namespace RectanglePortClosure
open RectangleTransfer RectangleExact RectangleRows RectangleIndependent RectangleCapGeometry RectanglePorts
open RectangleAssembly RectangleEnumeration RectangleLinewise RectanglePortEdges RectangleResidual

theorem legal_edges {m n} {p : Raw m n} (hp : ok p) : legal (cap m n) (edges p) := by
  constructor
  · intro e he
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp he
    have ad:=physical_link hp i
    have fw:=connect_valid ad
    have l:=lo_mem p i
    have r:=hi_mem p i
    have dd : level (lo p i)≠level (hi p i) := by rw [lo_level,hi_level]; omega
    have st {a b : Cell} (g : Fwd a b) (diff : level a ≠ level b) : isStraight (a,b) := by
      unfold Fwd at g; unfold isStraight
      rcases g with h|h|h
      · exact Or.inl h.1
      · exact Or.inr h.2
      · exfalso; apply diff; dsimp [level,RectangleMatchings.level]; omega
    change connect _ _∈pool _ ∧ isStraight (connect _ _)
    rcases connect_or (lo p i) (hi p i) with e|e <;> rw [e] at fw ⊢
    · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨l,r⟩,fw⟩,st fw dd⟩
    · exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨r,l⟩,fw⟩,st fw (Ne.symm dd)⟩
  · intro e he f hf hits
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp he
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hf
    have ai:=connect_or (lo p i) (hi p i)
    change Touch (connect _ _) (connect _ _).1 ∨ Touch (connect _ _) (connect _ _).2 at hits
    simp only [connect_touch] at hits
    apply congrArg (one p)
    rcases ai with a|a <;> rw [a] at hits <;> rcases hits with (u|u)|(u|u)
    all_goals first | exact lo_inj p u | exact hi_inj p u | exact False.elim (opposite_ne hp _ _ u) | exact False.elim (opposite_ne hp _ _ u.symm)

theorem occupied_left {m n} (p : Raw m n) {x : Cell} (atX : level x=(-1)) :
    occupied (edges p) x ↔ x=lo p 0 := by
  rw [occupied_iff]
  constructor
  · rintro ⟨q,h|h⟩
    · have z:=congrArg level h; rw [lo_level,atX] at z
      have q0 : q=0 := Fin.ext (by change q.val=0; omega); exact h.symm.trans (congrArg (lo p) q0)
    · have z:=congrArg level h; rw [hi_level,atX] at z; omega
  · intro e; exact ⟨0,.inl e.symm⟩
theorem occupied_right {m n} (p : Raw m n) {x : Cell} (atX : level x=(n:ℤ)+1) :
    occupied (edges p) x ↔ x=hi p (Fin.last (n+1)) := by
  rw [occupied_iff]
  constructor
  · rintro ⟨q,h|h⟩
    · have z:=congrArg level h; rw [lo_level,atX] at z; have:=q.isLt; omega
    · have z:=congrArg level h; rw [hi_level,atX] at z
      have q0 : q=Fin.last (n+1) := Fin.ext (by simp only [Fin.val_last]; omega)
      exact h.symm.trans (congrArg (hi p) q0)
  · intro e; exact ⟨_,.inr e.symm⟩
theorem occupied_middle {m n} (p : Raw m n) (v : Fin (n+1)) {x : Cell} (atX : level x=(v.val:ℤ)) :
    occupied (edges p) x ↔ x=hi p v.castSucc ∨ x=lo p v.succ := by
  rw [occupied_iff]
  constructor
  · rintro ⟨q,h|h⟩
    · have z:=congrArg level h; rw [lo_level,atX] at z
      have q0 : q=v.succ := Fin.ext (by simp only [Fin.val_succ]; omega)
      exact .inr (h.symm.trans (congrArg (lo p) q0))
    · have z:=congrArg level h; rw [hi_level,atX] at z
      have q0 : q=v.castSucc := Fin.ext (by simp only [Fin.coe_castSucc]; omega)
      exact .inl (h.symm.trans (congrArg (hi p) q0))
  · rintro (e|e)
    · exact ⟨_,.inr e.symm⟩
    · exact ⟨_,.inl e.symm⟩

theorem slice_free (V : Finset Cell) (A : Matching) (d : ℤ) :
    slice (free V A) d=free (slice V d) A := by ext v; simp [slice,free,and_right_comm]

theorem closed_edges {m n} {p : Raw m n} (hp : ok p) : closed (free (cap m n) (edges p)) := by
  have pos : 0<m := by have:=(p 0).1.isLt; omega
  rw [closed_slices]
  intro d hd
  obtain ⟨x,mem,rfl⟩:=Finset.mem_image.mp hd
  have bd:=bounds (Finset.mem_filter.mp mem).1
  rw [slice_free]
  by_cases l : level x= -1
  · rw [l,left_slice m n pos]
    rw [free_single (x:=lo p 0) (fun v h=>occupied_left p (by
      have a:=level_row h; change level v=_; exact a.trans (by norm_num)))]
    rw [lo_zero]
    have last : 2*m-1=2*(m-1)+1 := by omega
    rw [last,odd_row_hole _ _ _ _ (by have:=(p 0).1.isLt; dsimp [endIdx]; omega)]
    dsimp [endIdx]; omega
  by_cases r : level x=(n:ℤ)+1
  · rw [r,right_slice m n pos]
    rw [free_single (x:=hi p (Fin.last (n+1))) (fun v h=>occupied_right p (by
      have a:=level_row h; exact a.trans (by push_cast; omega)))]
    rw [hi_last]
    have last : 2*m-1=2*(m-1)+1 := by omega
    rw [last,odd_row_hole _ _ _ _ (by have:=(p (Fin.last n)).2.isLt; dsimp [endIdx]; omega)]
    dsimp [endIdx]; omega
  let v : Fin (n+1) := ⟨(level x).toNat,by omega⟩
  have vh : (v.val:ℤ)=level x := by dsimp [v]; omega
  rw [←vh,middle_slice m n v]
  rw [free_double (x:=hi p v.castSucc) (y:=lo p v.succ) (fun z hz=>occupied_middle p v (by
    have a:=level_row hz; exact a.trans (by simp)))]
  simp only [hi_cast,lo_succ]
  have o:=hp.1 v
  have diff : (p v).1≠(p v).2 := by
    intro eq; have same := congrArg Fin.val eq; unfold order at o; omega
  apply (D_physical (p v).1 (p v).2 diff 0 v.val).mp
  simp [D,o]

theorem complete_edges {m n} {p : Raw m n} (hp : ok p) :
    completable (cap m n) (edges p) := ⟨legal_edges hp,closed_edges hp⟩

#print axioms complete_edges
end RectanglePortClosure
