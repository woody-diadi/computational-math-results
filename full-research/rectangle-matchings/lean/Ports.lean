import Transfer
import Mathlib.Data.Fin.Tuple.Basic

namespace RectanglePorts
open RectangleTransfer
abbrev Raw (m n : ℕ) := Fin (n+1) → Ix m × Ix m
def ok {m n} (p : Raw m n) : Prop :=
  (∀r,order (p r).1 (p r).2) ∧ ∀r : Fin n,link (p r.castSucc).2 (p r.succ).1
instance {m n} (p : Raw m n) : Decidable (ok p) := by unfold ok; infer_instance

abbrev Frame (m n : ℕ) := {p : Raw m n // ok p}
abbrev HeadAt (m n : ℕ) (i : Ix m) := {p : Raw m n // ok p ∧ (p 0).1=i}

private theorem repL {m} {x y z : Ix m} (h : order x y) (e : x=z) : order z y := e ▸ h
private theorem repR {m} {x y z : Ix m} (h : link x y) (e : y=z) : link x z := e ▸ h

private def zeroE (m : ℕ) (i : Ix m) : HeadAt m 0 i ≃ {j : Ix m // order i j} where
  toFun p := ⟨(p.val 0).2,repL (p.property.1.1 0) p.property.2⟩
  invFun j := ⟨(fun _=>(i,j.val)),⟨(fun _=>j.property),Fin.elim0⟩,rfl⟩
  left_inv p := by
    apply Subtype.ext
    funext r
    have h : r=0 := Fin.ext (by have:=r.isLt; omega)
    subst r
    exact Prod.ext p.property.2.symm rfl
  right_inv _ := rfl

private theorem tail_ok {m n} {p : Raw m (n+1)} (hp : ok p) :
    ok (n:=n) (fun r=>p r.succ) := by
  constructor
  · intro r; exact hp.1 _
  · intro r; exact hp.2 r.succ

private theorem cons_ok {m n} (x y : Ix m) {p : Raw m n} (o : order x y)
    (l : link y (p 0).1) (hp : ok p) : ok (Fin.cons (x,y) p) := by
  constructor
  · intro r
    refine Fin.cases ?_ (fun j=>?_) r
    · simpa using o
    · simpa using hp.1 j
  · intro r
    refine Fin.cases ?_ (fun j=>?_) r
    · simpa using l
    · exact hp.2 j

private abbrev Split (m n) (i : Ix m) :=
    (j : {v : Ix m // order i v}) × (l : {v : Ix m // link j.val v}) × HeadAt m n l.val

private def succE (m n : ℕ) (i : Ix m) : HeadAt m (n+1) i ≃ Split m n i where
  toFun p :=
    ⟨⟨(p.val 0).2,repL (p.property.1.1 0) p.property.2⟩,
     ⟨(p.val (0 : Fin (n+1)).succ).1,p.property.1.2 0⟩,
     ⟨fun r=>p.val r.succ,tail_ok p.property.1,rfl⟩⟩
  invFun p :=
    ⟨Fin.cons (i,p.1.val) p.2.2.val,
      cons_ok _ _ p.1.property (repR p.2.1.property p.2.2.property.2.symm) p.2.2.property.1, rfl⟩
  left_inv p := by
    apply Subtype.ext
    funext r
    refine Fin.cases ?_ (fun j=>?_) r
    · exact Prod.ext p.property.2.symm rfl
    · rfl
  right_inv p := by
    rcases p with ⟨j,l,⟨q,oq,hq⟩⟩
    rcases l with ⟨z,oz⟩
    simp only at hq
    subst z
    rfl

private theorem head_count (m n : ℕ) (i : Ix m) :
    Fintype.card (HeadAt m n i)=Fintype.card (Runs m n i) := by
  induction n generalizing i with
  | zero => exact Fintype.card_congr (zeroE m i)
  | succ n ih =>
    rw [Fintype.card_congr (succE m n i)]
    change Fintype.card ((_ : {v // order i v}) × (_ : {v // link _ v}) × HeadAt m n _)=
      Fintype.card ((_ : {v // order i v}) × (_ : {v // link _ v}) × Runs m n _)
    simp only [Fintype.card_sigma]
    simp_rw [ih]

private def splitHead (m n : ℕ) : Frame m n ≃ (i : Ix m) × HeadAt m n i where
  toFun p := ⟨(p.val 0).1,p.val,p.property,rfl⟩
  invFun p := ⟨p.2.val,p.2.property.1⟩
  left_inv _ := rfl
  right_inv p := by
    rcases p with ⟨i,⟨q,h,hi⟩⟩; subst i; rfl

theorem frame_count (m n : ℕ) :
  Fintype.card (Frame m n)=∑i,∑j,(D m*(C m*D m)^n) i j := by
  rw [Fintype.card_congr (splitHead m n),Fintype.card_sigma]
  simp only [head_count,runs_matrix]

#print axioms frame_count
end RectanglePorts
