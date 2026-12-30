import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Rectangle

/-! The abstract diagonal paths are identified with the actual labelled grid
and their straight moves; path order is not postulated. -/
namespace RectangleLayers

abbrev Point (a b : ℕ) := Fin a × Fin b
def val {a b : ℕ} (p : Point a b) : RectangleMatchings.Cell := (p.1.val,p.2.val)
def lev {a b : ℕ} (p : Point a b) : ℤ := (p.2.val : ℤ) - (p.1.val : ℤ)
abbrev Layer (a b : ℕ) (d : ℤ) := {p : Point a b // lev p=d}

def lo (d : ℤ) : ℕ := (-d).toNat
def hi (a b : ℕ) (d : ℤ) : ℕ := min a ((b:ℤ)-d).toNat
def len (a b : ℕ) (d : ℤ) := hi a b d - lo d

private theorem bounds {a b d} (p : Layer a b d) :
    lo d ≤ p.val.1.val ∧ p.val.1.val < hi a b d := by
  obtain ⟨⟨⟨r,hr⟩,⟨c,hc⟩⟩,hd⟩ := p
  change (c:ℤ)-(r:ℤ)=d at hd
  change (-d).toNat ≤ r ∧ r < min a ((b:ℤ)-d).toNat
  omega

def pointAt (a b : ℕ) (d : ℤ) (i : Fin (len a b d)) : Layer a b d := by
  let r := lo d + i.val
  have hx := i.isLt
  dsimp [len,hi,lo] at hx
  have hr : r<a := by dsimp [r,lo]; omega
  have hcol : 0 ≤ (r:ℤ)+d ∧ ((r:ℤ)+d).toNat < b := by dsimp [r,lo]; omega
  refine ⟨(⟨r,hr⟩,⟨((r:ℤ)+d).toNat,hcol.2⟩),?_⟩
  dsimp [lev]
  omega

def layerEquiv (a b : ℕ) (d : ℤ) : Layer a b d ≃ Fin (len a b d) where
  toFun p := ⟨p.val.1.val - lo d,by have := bounds p; unfold len; omega⟩
  invFun := pointAt a b d
  left_inv p := by
    obtain ⟨⟨⟨r,hr⟩,⟨c,hc⟩⟩,hd⟩ := p
    change (c:ℤ)-(r:ℤ)=d at hd
    apply Subtype.ext; apply Prod.ext <;> apply Fin.ext <;> dsimp [pointAt,lo] <;> omega
  right_inv i := by apply Fin.ext; dsimp [pointAt]; omega

theorem layer_size (a b : ℕ) (d : ℤ) : Fintype.card (Layer a b d) = len a b d := by
  rw [Fintype.card_congr (layerEquiv a b d),Fintype.card_fin]

/-- In increasing c-r order, the exact 1,..,a−1,a,..,a,a−1,..,1 shape. -/
theorem shape {a b q : ℕ} (ha : 0<a) (hab : a≤b) :
    Fintype.card (Layer a b ((q:ℤ)-(a:ℤ)+1)) =
      (if q<a-1 then q+1 else if q<b then a else a+b-1-q) := by
  rw [layer_size]
  unfold len hi lo
  split <;> (try split) <;> omega

/-- Within one layer precisely the consecutive positions are joined. -/
theorem same_layer_step {a b d} (x y : Layer a b d) :
    RectangleMatchings.Allowed (val x.val,val y.val) ↔
    ((layerEquiv a b d x).val+1=(layerEquiv a b d y).val ∨
     (layerEquiv a b d y).val+1=(layerEquiv a b d x).val) := by
  obtain ⟨⟨⟨r,hr⟩,⟨c,hc⟩⟩,hx⟩ := x
  obtain ⟨⟨⟨s,hs⟩,⟨t,ht⟩⟩,hy⟩ := y
  change (c:ℤ)-(r:ℤ)=d at hx
  change (t:ℤ)-(s:ℤ)=d at hy
  dsimp [RectangleMatchings.Allowed,RectangleMatchings.Forward,val,layerEquiv,lo]
  omega

/-- Between successive layers the only moves are right or up. This yields the
two candidate neighbor indices, shifted by the independently determined lo's. -/
theorem next_layer_step {a b d} (x : Layer a b d) (y : Layer a b (d+1)) :
    RectangleMatchings.Allowed (val x.val,val y.val) ↔
    (y.val.1.val=x.val.1.val ∨ y.val.1.val+1=x.val.1.val) := by
  obtain ⟨⟨⟨r,hr⟩,⟨c,hc⟩⟩,hx⟩ := x
  obtain ⟨⟨⟨s,hs⟩,⟨t,ht⟩⟩,hy⟩ := y
  change (c:ℤ)-(r:ℤ)=d at hx
  change (t:ℤ)-(s:ℤ)=d+1 at hy
  dsimp [RectangleMatchings.Allowed,RectangleMatchings.Forward,val]
  omega

theorem negative_step {a b d} (hd : d<0) (x : Layer a b d) (y : Layer a b (d+1)) :
    RectangleMatchings.Allowed (val x.val,val y.val) ↔
    ((layerEquiv a b (d+1) y).val = (layerEquiv a b d x).val ∨
     (layerEquiv a b (d+1) y).val = (layerEquiv a b d x).val+1) := by
  rw [next_layer_step]
  have h := (bounds x).1; have k := (bounds y).1
  dsimp [layerEquiv,lo] at *
  omega

theorem nonneg_step {a b d} (hd : 0≤d) (x : Layer a b d) (y : Layer a b (d+1)) :
    RectangleMatchings.Allowed (val x.val,val y.val) ↔
    ((layerEquiv a b (d+1) y).val = (layerEquiv a b d x).val ∨
     (layerEquiv a b (d+1) y).val+1 = (layerEquiv a b d x).val) := by
  rw [next_layer_step]; dsimp [layerEquiv,lo]; omega

private theorem grid_nodup (a b : ℕ) : (RectangleMatchings.cells a b).Nodup := by
  exact List.Nodup.product (List.nodup_range (n:=a)) (List.nodup_range (n:=b))

def levelList (a b : ℕ) (d : ℤ) : List RectangleMatchings.Cell :=
 (RectangleMatchings.cells a b).filter (fun p => decide (RectangleMatchings.level p=d))

private theorem levelList_mem (a b : ℕ) (d : ℤ) (p : RectangleMatchings.Cell) :
    p ∈ levelList a b d ↔ p.1<a ∧ p.2<b ∧ RectangleMatchings.level p=d := by
  obtain ⟨r,c⟩ := p
  simp [levelList,RectangleMatchings.cells,and_assoc]

def listEquiv (a b : ℕ) (d : ℤ) : ↥(levelList a b d).toFinset ≃ Layer a b d where
  toFun x :=
    let h := (levelList_mem ..).mp (List.mem_toFinset.mp x.property)
    ⟨(⟨x.val.1,h.1⟩,⟨x.val.2,h.2.1⟩),h.2.2⟩
  invFun x := ⟨val x.val,List.mem_toFinset.mpr <| (levelList_mem ..).mpr
    ⟨x.val.1.isLt,x.val.2.isLt,x.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Kernel link between the actual list of cells used for the global parity
argument and the geometric layer length used by the local proofs. -/
theorem physical_layer_count (a b : ℕ) (d : ℤ) :
    (RectangleMatchings.cells a b).countP (fun p => decide (RectangleMatchings.level p=d))
       = len a b d := by
  rw [List.countP_eq_length_filter]
  change (levelList a b d).length=_
  have nd : (levelList a b d).Nodup := (grid_nodup a b).filter _
  rw [← List.toFinset_card_of_nodup nd, ← Fintype.card_coe,
      Fintype.card_congr (listEquiv a b d), layer_size]

theorem prefix_step (a b : ℕ) (d : ℤ) :
    (RectangleMatchings.cells a b).countP (RectangleMatchings.leftOf (d+1)) =
    (RectangleMatchings.cells a b).countP (RectangleMatchings.leftOf d) + len a b (d+1) := by
  rw [← physical_layer_count]
  have go (xs : List RectangleMatchings.Cell) :
      xs.countP (RectangleMatchings.leftOf (d+1)) =
      xs.countP (RectangleMatchings.leftOf d) + xs.countP (fun p => decide (RectangleMatchings.level p=d+1)) := by
    induction xs with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.countP_cons,RectangleMatchings.leftOf,decide_eq_true_eq] at *
      split <;> split <;> split <;> omega
  exact go _

#print axioms physical_layer_count
#print axioms prefix_step
#print axioms shape
#print axioms same_layer_step
#print axioms negative_step
#print axioms nonneg_step
end RectangleLayers
