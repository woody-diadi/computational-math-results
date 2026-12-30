import CapCoordinates
import Independent
import Ports
namespace RectangleObserved
open RectangleExact RectangleEnumeration RectangleCapGeometry RectangleCapCoordinates RectangleAssembly
open RectangleTransfer RectangleRows RectangleIndependent RectanglePorts RectangleLinewise

/-- One physical, forward-oriented tile across each consecutive interface;
this structure stores observed edges, not port decisions or matrix weights. -/
structure Table (m n : ℕ) where
  e : Fin (n+2)→Edge
  a : ∀t,(e t).1∈cap m n
  b : ∀t,(e t).2∈cap m n
  fwd : ∀t,Fwd (e t).1 (e t).2
  lowEq : ∀t,RectangleMatchings.level (low (e t))=(t.val:ℤ)-1
  highEq : ∀t,RectangleMatchings.level (high (e t))=(t.val:ℤ)

def image {m n} (o : Table m n) := Finset.univ.image o.e
noncomputable def fromMatching {m n} (pos : 0<m) {M : Matching} (ph : Physical (cap m n) M)
    (eq : cost M=n+2) : Table m n := by
  let E:=Equiv.ofBijective (cutNo ph) (per_cut pos ph eq)
  let tile : Fin (n+2)→↑(straightSet M):=E.symm
  have num (t : Fin (n+2)) : cutNo ph (tile t)=t := E.apply_symm_apply t
  have ld (t) : RectangleMatchings.level (low (tile t).val)=(t.val:ℤ)-1 := by
    have v:=cutNo_val ph (tile t)
    rw [num] at v
    omega
  exact { e := fun i=>(tile i).val,
          a := fun i => (ph.1 _ (Finset.mem_filter.mp (tile i).property).1).1,
          b := fun i => (ph.1 _ (Finset.mem_filter.mp (tile i).property).1).2.1,
          fwd := fun i => (ph.1 _ (Finset.mem_filter.mp (tile i).property).1).2.2,
          lowEq := ld,
          highEq := fun i=>by
            have h:=Finset.mem_filter.mp (tile i).property
            have adj:=near (ph.1 _ h.1).2.2 h.2
            rw [adj,ld]; omega }

theorem from_image {m n} (pos : 0<m) {M : Matching} (ph : Physical (cap m n) M)
    (eq : cost M=n+2) : image (fromMatching pos ph eq)=straightSet M := by
  let E:=Equiv.ofBijective (cutNo ph) (per_cut pos ph eq)
  change (Finset.univ.image (fun t=>(E.symm t).val))=_
  ext x
  constructor
  · intro hx
    obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp hx
    exact (E.symm v).property
  · intro hx
    let v : ↑(straightSet M):=⟨x,hx⟩
    refine Finset.mem_image.mpr ⟨E v,Finset.mem_univ _,?_⟩
    rw [E.symm_apply_apply]

theorem e_inj {m n} (o : Table m n) : Function.Injective o.e := by
  intro i j eq
  have l:=congrArg (fun e=>RectangleMatchings.level (low e)) eq
  change RectangleMatchings.level (low (o.e i))=RectangleMatchings.level (low (o.e j)) at l
  rw [o.lowEq,o.lowEq] at l; apply Fin.ext; omega

theorem occupied_table {m n} (o : Table m n) (x : Cell) :
    occupied (image o) x ↔ ∃i,low (o.e i)=x ∨ high (o.e i)=x := by
  have hit (e : Edge) : Touch e x ↔ low e=x ∨ high e=x := by
    by_cases z : RectangleMatchings.level e.1<RectangleMatchings.level e.2 <;> simp [Touch,low,high,z,or_comm]
  simp [occupied,image,hit]

theorem occupied_left {m n} (o : Table m n) {x : Cell} (l : RectangleMatchings.level x= -1) :
   occupied (image o) x ↔ x=low (o.e 0) := by
  rw [occupied_table]
  constructor
  · rintro ⟨q,h|h⟩
    · have z:=congrArg RectangleMatchings.level h; rw [o.lowEq,l] at z
      have eq : q=0:=Fin.ext (by change q.val=0; omega)
      exact h.symm.trans (congrArg (fun y=>low (o.e y)) eq)
    · have z:=congrArg RectangleMatchings.level h; rw [o.highEq,l] at z; omega
  · intro eq; exact ⟨_,.inl eq.symm⟩
theorem occupied_right {m n} (o : Table m n) {x : Cell} (l : RectangleMatchings.level x=(n:ℤ)+1) :
   occupied (image o) x ↔ x=high (o.e (Fin.last (n+1))) := by
  rw [occupied_table]
  constructor
  · rintro ⟨q,h|h⟩
    · have z:=congrArg RectangleMatchings.level h; rw [o.lowEq,l] at z; have:=q.isLt; omega
    · have z:=congrArg RectangleMatchings.level h; rw [o.highEq,l] at z
      have eq : q=Fin.last (n+1):=Fin.ext (by simp only [Fin.val_last]; omega)
      exact h.symm.trans (congrArg (fun y=>high (o.e y)) eq)
  · intro eq; exact ⟨_,.inr eq.symm⟩
theorem occupied_middle {m n} (o : Table m n) (v : Fin (n+1)) {x : Cell} (l : RectangleMatchings.level x=(v.val:ℤ)) :
   occupied (image o) x ↔ x=high (o.e v.castSucc) ∨ x=low (o.e v.succ) := by
  rw [occupied_table]
  constructor
  · rintro ⟨q,h|h⟩
    · have z:=congrArg RectangleMatchings.level h; rw [o.lowEq,l] at z
      have eq : q=v.succ:=Fin.ext (by simp only [Fin.val_succ]; omega)
      exact .inr (h.symm.trans (congrArg (fun y=>low (o.e y)) eq))
    · have z:=congrArg RectangleMatchings.level h; rw [o.highEq,l] at z
      have eq : q=v.castSucc:=Fin.ext (by simp only [Fin.coe_castSucc]; omega)
      exact .inl (h.symm.trans (congrArg (fun y=>high (o.e y)) eq))
  · rintro (eq|eq)
    · exact ⟨_,.inr eq.symm⟩
    · exact ⟨_,.inl eq.symm⟩

def raw {m n} (o : Table m n) : Raw m n := fun v=>
  (⟨(high (o.e v.castSucc)).1, (RectangleZones.bm ..).mp (Finset.mem_filter.mp
     (both_mem (o.a _) (o.b _)).2).1 |>.1⟩,
   ⟨(low (o.e v.succ)).1,(RectangleZones.bm ..).mp (Finset.mem_filter.mp
     (both_mem (o.a _) (o.b _)).1).1 |>.1⟩)

theorem geom {v : Cell} {j : ℕ} (h : RectangleMatchings.level v=(j:ℤ)) : v=coord 0 j v.1 := by
  obtain ⟨r,c⟩:=v
  dsimp [RectangleMatchings.level] at h
  simp only [coord,zero_add,Prod.mk.injEq,true_and]
  omega

theorem center_high {m n} (o : Table m n) (v : Fin (n+1)) :
  high (o.e v.castSucc)=coord 0 v.val ((raw o v).1.val) := geom (o.highEq _)
theorem center_low {m n} (o : Table m n) (v : Fin (n+1)) :
  low (o.e v.succ)=coord 0 v.val ((raw o v).2.val) := by
  apply geom
  rw [o.lowEq]; simp

#print axioms from_image
end RectangleObserved
