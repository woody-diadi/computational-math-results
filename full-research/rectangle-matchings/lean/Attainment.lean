import CutCounts
import Wires
import AllBoards

/-! Global gluing on the labelled rectangular grid. -/
namespace RectangleAttainment
open RectangleWires RectangleLayers RectangleCutCounts

def layerD (a q : ℕ) : ℤ := (q:ℤ)-(a:ℤ)+1

def gridChain (a b : ℕ) (ha : 0<a) (hab : a≤b) (even : (a*b)%2=0) : Chain where
  n := a+b-1
  sz := fun q => len a b (layerD a q)
  turn := a-1
  flag := fun q => pref a b q % 2
  f01 _ := by omega
  first := by rw [left_triangle ha hab (q:=0) (by omega)]; rfl
  last := by
    have e : pref a b (a+b-1)=a*b := by simpa [tri] using right_triangle ha hab (q:=0) (by omega)
    rw [e]; exact even
  positive q hq := by
    have h := shape (q:=q) ha hab
    rw [layer_size] at h
    change 0<len a b ((q:ℤ)-(a:ℤ)+1)
    rw [h]; split <;> (try split) <;> omega
  parity q _ := by
    have h := prefix_step a b ((q:ℤ)-(a:ℤ))
    have eq : ((q+1:ℕ):ℤ)-(a:ℤ)=(q:ℤ)-(a:ℤ)+1 := by omega
    change (pref a b q%2+len a b ((q:ℤ)-(a:ℤ)+1))%2=pref a b (q+1)%2
    unfold pref; rw [eq,h]; omega

def ordinal {a b} (p : Point a b) := (lev p+(a:ℤ)-1).toNat

private theorem ord_bounds {a b} (p : Point a b) : ordinal p<a+b-1 := by
  obtain ⟨⟨r,hr⟩,⟨c,hc⟩⟩ := p
  change ((c:ℤ)-(r:ℤ)+(a:ℤ)-1).toNat<a+b-1
  omega

private theorem ord_lev {a b} (p : Point a b) : layerD a (ordinal p) = lev p := by
  obtain ⟨⟨r,hr⟩,⟨c,hc⟩⟩ := p
  change (((c:ℤ)-(r:ℤ)+(a:ℤ)-1).toNat:ℤ)-(a:ℤ)+1=(c:ℤ)-(r:ℤ)
  omega

abbrev Slots (C : Chain) := {x : ℕ×ℕ // valid C x}

def physicalSlots {a b} (ha : 0<a) (hab : a≤b) (even : (a*b)%2=0) :
    Point a b ≃ Slots (gridChain a b ha hab even) where
  toFun p :=
    let q := ordinal p
    let x : Layer a b (layerD a q) := ⟨p,(ord_lev p).symm⟩
    let f := layerEquiv a b (layerD a q) x
    ⟨(q,f.val),ord_bounds p,f.isLt⟩
  invFun v := (pointAt a b (layerD a v.val.1) ⟨v.val.2,v.property.2⟩).val
  left_inv p := by
    let x : Layer a b (layerD a (ordinal p)) := ⟨p,(ord_lev p).symm⟩
    exact congrArg Subtype.val ((layerEquiv a b _).symm_apply_apply x)
  right_inv v := by
    obtain ⟨⟨q,u⟩,hv⟩ := v
    let y := pointAt a b (layerD a q) ⟨u,hv.2⟩
    have hd : lev y.val=layerD a q := y.property
    have ord : ordinal y.val=q := by unfold ordinal; rw [hd]; unfold layerD; omega
    apply Subtype.ext
    change (ordinal y.val,y.val.1.val-lo (layerD a (ordinal y.val)))=(q,u)
    rw [ord]; have hi : y.val.1.val=lo (layerD a q)+u := rfl
    rw [hi]; simp

private theorem layerD_succ (a q : ℕ) : layerD a (q+1)=layerD a q+1 := by
  unfold layerD; omega

theorem slot_neighbor_physical {a b} (ha : 0<a) (hab : a≤b) (even : (a*b)%2=0)
    (x y : Slots (gridChain a b ha hab even))
    (h : neighbor (gridChain a b ha hab even) x.val y.val) :
    RectangleMatchings.Allowed (val ((physicalSlots ha hab even).symm x),
                                val ((physicalSlots ha hab even).symm y)) := by
  obtain ⟨⟨q,i⟩,hxi⟩ := x; obtain ⟨⟨r,j⟩,hyj⟩ := y
  let px := pointAt a b (layerD a q) ⟨i,hxi.2⟩
  let py := pointAt a b (layerD a r) ⟨j,hyj.2⟩
  change RectangleMatchings.Allowed (val px.val,val py.val)
  have forward (s t : ℕ) (ii kk : ℕ) (v1 : ii<len a b (layerD a s)) (v2 : kk<len a b (layerD a t))
      (consec : t=s+1) (hs : step (gridChain a b ha hab even) s ii kk) :
      RectangleMatchings.Allowed (val (pointAt a b (layerD a s) ⟨ii,v1⟩).val,
                                   val (pointAt a b (layerD a t) ⟨kk,v2⟩).val) := by
    subst t
    have eq := layerD_succ a s
    revert v2; rw [eq]; intro v2
    let X := pointAt a b (layerD a s) ⟨ii,v1⟩
    let Y := pointAt a b (layerD a s+1) ⟨kk,v2⟩
    have ix : (layerEquiv a b _ X).val=ii := by dsimp [X,pointAt,layerEquiv]; omega
    have iy : (layerEquiv a b _ Y).val=kk := by dsimp [Y,pointAt,layerEquiv]; omega
    by_cases small : s<a-1
    · have neg : layerD a s<0 := by unfold layerD; omega
      apply (negative_step neg X Y).mpr; rw [ix,iy]; simpa [step,gridChain,small] using hs
    · have pos : 0≤layerD a s := by unfold layerD; omega
      apply (nonneg_step pos X Y).mpr; rw [ix,iy]; simpa [step,gridChain,small] using hs
  rcases h with ⟨qr,adj⟩|⟨rnext,adj⟩|⟨qnext,adj⟩
  · change q=r at qr; subst r
    apply (same_layer_step px py).mpr
    have ix : (layerEquiv a b _ px).val=i := by dsimp [px,pointAt,layerEquiv]; omega
    have iy : (layerEquiv a b _ py).val=j := by dsimp [py,pointAt,layerEquiv]; omega
    simpa [ix,iy] using adj
  · exact forward q r i j hxi.2 hyj.2 rnext adj
  · exact Or.symm (forward r q j i hyj.2 hxi.2 qnext adj)

def physicalMate {a b} (ha : 0<a) (hab : a≤b) (even : (a*b)%2=0) (p : Point a b) : Point a b :=
  let C := gridChain a b ha hab even
  let e := physicalSlots ha hab even
  let v := e p
  e.symm ⟨mate C v.val,(mate_involution C _ v.property).1⟩

theorem physicalMate_law {a b} (ha : 0<a) (hab : a≤b) (even : (a*b)%2=0) (p : Point a b) :
    let f := physicalMate ha hab even
    f (f p)=p ∧ f p≠p ∧ RectangleMatchings.Allowed (val p,val (f p)) := by
  let C := gridChain a b ha hab even
  let e := physicalSlots ha hab even
  let v := e p
  let w : Slots C := ⟨mate C v.val,(mate_involution _ _ v.property).1⟩
  have hw : e (physicalMate ha hab even p)=w := e.apply_symm_apply w
  have ew : w.val=mate C v.val := rfl
  dsimp only
  refine ⟨?_,?_,?_⟩
  · apply e.injective
    unfold physicalMate
    change e (e.symm _) = v
    rw [e.apply_symm_apply]; apply Subtype.ext
    change mate C (e (physicalMate ha hab even p)).val=v.val
    rw [hw,ew]; exact (mate_involution _ _ v.property).2.1
  · intro h
    have he := congrArg e h
    rw [hw] at he
    exact (mate_involution _ _ v.property).2.2 (congrArg Subtype.val he)
  · have n := mate_neighbor C _ v.property
    have a := slot_neighbor_physical ha hab even v w n
    simpa [v,e,w,physicalMate] using a

#print axioms physicalMate_law
end RectangleAttainment
