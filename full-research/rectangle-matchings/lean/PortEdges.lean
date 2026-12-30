import Ports
import CapGeometry
import Independent

namespace RectanglePortEdges
open RectangleTransfer RectangleExact RectangleRows RectangleIndependent RectangleCapGeometry RectanglePorts
open RectangleAssembly RectangleEnumeration RectangleLinewise

def endIdx (i : ℕ) := 2*(i/2)
def lo {m n} (p : Raw m n) : Fin (n+2) → Cell :=
 Fin.cons (coord 1 0 (endIdx (p 0).1.val)) (fun q=>coord 0 q.val (p q).2.val)
def hi {m n} (p : Raw m n) : Fin (n+2) → Cell :=
 Fin.lastCases (coord 0 (n+1) (endIdx (p (Fin.last n)).2.val)) (fun q=>coord 0 q.val (p q).1.val)

@[simp] theorem lo_zero {m n} (p : Raw m n) :
    lo p 0=coord 1 0 (endIdx (p 0).1.val) := rfl
@[simp] theorem lo_succ {m n} (p : Raw m n) (q : Fin (n+1)) :
    lo p q.succ=coord 0 q.val (p q).2.val := by simp [lo]
@[simp] theorem hi_last {m n} (p : Raw m n) :
    hi p (Fin.last (n+1))=coord 0 (n+1) (endIdx (p (Fin.last n)).2.val) := by simp [hi]
@[simp] theorem hi_cast {m n} (p : Raw m n) (q : Fin (n+1)) :
    hi p q.castSucc=coord 0 q.val (p q).1.val := by simp [hi]

theorem lo_level {m n} (p : Raw m n) (v : Fin (n+2)) : level (lo p v)=(v.val:ℤ)-1 := by
  refine Fin.cases ?_ (fun q=>?_) v
  · simp [coord,level,RectangleMatchings.level]
  · simp only [lo_succ,coord,level,RectangleMatchings.level,Fin.val_succ,zero_add]
    push_cast; omega
theorem hi_level {m n} (p : Raw m n) (v : Fin (n+2)) : level (hi p v)=(v.val:ℤ) := by
  refine Fin.lastCases ?_ (fun q=>?_) v
  · simp [coord,level,RectangleMatchings.level]
  · simp [coord,level,RectangleMatchings.level]

theorem lo_mem {m n} (p : Raw m n) (v : Fin (n+2)) : lo p v∈cap m n := by
  refine Fin.cases ?_ (fun q=>?_) v
  · rw [lo_zero]; apply left_mem; have h:=(p 0).1.isLt; dsimp [endIdx]; omega
  · rw [lo_succ]; exact mid_mem q (p q).2.isLt
theorem hi_mem {m n} (p : Raw m n) (v : Fin (n+2)) : hi p v∈cap m n := by
  refine Fin.lastCases ?_ (fun q=>?_) v
  · rw [hi_last]; apply right_mem; have h:=(p (Fin.last n)).2.isLt; dsimp [endIdx]; omega
  · rw [hi_cast]; exact mid_mem q (p q).1.isLt

theorem physical_link {m n} {p : Raw m n} (okp : ok p) (v : Fin (n+2)) :
    Fwd (lo p v) (hi p v) ∨ Fwd (hi p v) (lo p v) := by
  refine Fin.cases ?_ (fun q=>?_) v
  · change Fwd (lo p 0) (hi p (0:Fin (n+1)).castSucc) ∨ Fwd (hi p (0:Fin (n+1)).castSucc) (lo p 0)
    simp only [lo_zero,hi_cast,coord,Fin.val_zero,zero_add, Fwd, endIdx]
    omega
  · refine Fin.lastCases ?_ (fun u=>?_) q
    · change Fwd (lo p (Fin.last n).succ) (hi p (Fin.last (n+1))) ∨
        Fwd (hi p (Fin.last (n+1))) (lo p (Fin.last n).succ)
      simp only [lo_succ,hi_last,coord,Fin.val_last,zero_add,Fwd,endIdx]
      omega
    · change Fwd (lo p u.castSucc.succ) (hi p u.succ.castSucc) ∨
        Fwd (hi p u.succ.castSucc) (lo p u.castSucc.succ)
      have b:=okp.2 u
      simp only [lo_succ,hi_cast,coord,Fin.coe_castSucc,Fin.val_succ,zero_add,Fwd]
      unfold link at b
      omega

theorem opposite_ne {m n} {p : Raw m n} (hp : ok p) (i j : Fin (n+2)) :
    lo p i ≠ hi p j := by
  intro eq
  have levels:=congrArg level eq
  rw [lo_level,hi_level] at levels
  have a : j.val<n+1 := by have := i.isLt; omega
  let r : Fin (n+1):=⟨j.val,a⟩
  have er : r.castSucc=j := Fin.ext rfl
  have ei : r.succ=i := Fin.ext (by dsimp [r]; omega)
  rw [←er,←ei,lo_succ,hi_cast] at eq
  have row:=congrArg Prod.fst eq
  simp only [coord,zero_add] at row
  have ord:=hp.1 r
  unfold order at ord
  omega

def one {m n} (p : Raw m n) (i : Fin (n+2)) := connect (lo p i) (hi p i)
def edges {m n} (p : Raw m n) : Matching := Finset.univ.image (one p)
theorem lo_inj {m n} (p : Raw m n) : Function.Injective (lo p) := by
  intro i j e; have h:=congrArg level e; rw [lo_level,lo_level] at h; apply Fin.ext; omega
theorem hi_inj {m n} (p : Raw m n) : Function.Injective (hi p) := by
  intro i j e; have h:=congrArg level e; rw [hi_level,hi_level] at h; apply Fin.ext; omega

theorem one_inj {m n} (p : Raw m n) : Function.Injective (one p) := by
  intro i j e
  have ix {v : Fin (n+2)} : min (level (one p v).1) (level (one p v).2)=(v.val:ℤ)-1 := by
    obtain z|z:=connect_or (lo p v) (hi p v) <;>
       change min (level (connect _ _).1) (level (connect _ _).2)=_ <;>
       rw [z] <;> simp [lo_level,hi_level]
  have t:=congrArg (fun E : Edge=>min (level E.1) (level E.2)) e
  change min (level (one p i).1) _=min (level (one p j).1) _ at t
  rw [ix,ix] at t; apply Fin.ext; omega

theorem edges_card {m n} (p : Raw m n) : (edges p).card=n+2 := by
  rw [edges,Finset.card_image_of_injective _ (one_inj p)]; simp

theorem occupied_iff {m n} (p : Raw m n) (x : Cell) :
    occupied (edges p) x ↔ ∃ v, lo p v=x ∨ hi p v=x := by
  constructor
  · rintro ⟨e,mem,h⟩
    obtain ⟨v,_,rfl⟩:=Finset.mem_image.mp mem
    exact ⟨v,(connect_touch ..).mp h⟩
  · rintro ⟨v,h⟩
    exact ⟨one p v,Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩,(connect_touch ..).mpr h⟩

#print axioms edges_card
end RectanglePortEdges
