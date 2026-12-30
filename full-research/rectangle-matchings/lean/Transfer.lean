import Two
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.BigOperators

/-! Counts finite sequences of genuine compatible plateau ports of *arbitrary*
length, using D and C from the manuscript. The statement is about port
sequences; it does not assume an unproved whole-board counting formula. -/
namespace RectangleTransfer
open RectangleRows RectangleTwo RectangleResidual
abbrev Ix (m : ℕ) := Fin (2*m)
def order {m} (i j : Ix m) : Prop :=
  (i.val<j.val ∧ i.val%2=0 ∧ j.val%2=1) ∨ (j.val<i.val ∧ j.val%2=0 ∧ i.val%2=1)
instance {m} (i j : Ix m) : Decidable (order i j) := by unfold order; infer_instance
def link {m} (j k : Ix m) : Prop := k.val=j.val ∨ k.val+1=j.val
instance {m} (j k : Ix m) : Decidable (link j k) := by unfold link; infer_instance

def D (m : ℕ) : Matrix (Ix m) (Ix m) ℕ := fun i j=> if order i j then 1 else 0
def C (m : ℕ) : Matrix (Ix m) (Ix m) ℕ := fun j k=> if link j k then 1 else 0

theorem D_physical {m} (i j : Ix m) (diff : i≠j) (r c : ℕ) :
    D m i j=1 ↔ closed (((row r c (2*m)).erase (coord r c i.val)).erase (coord r c j.val)) := by
  have ne : i.val≠j.val := fun h=>diff (Fin.ext h)
  by_cases lt : i.val<j.val
  · rw [even_row_holes r c m lt j.isLt]; simp only [D]
    by_cases o : order i j <;> simp [o] <;> unfold order at * <;> omega
  · have rev : j.val<i.val := by omega
    have swap (P : Finset RectangleExact.Cell) (v w) : (P.erase v).erase w=(P.erase w).erase v := by
      ext p; simp only [Finset.mem_erase,and_left_comm]
    rw [swap,even_row_holes r c m rev i.isLt]; simp only [D]
    by_cases o : order i j <;> simp [o] <;> unfold order at * <;> omega

/-- A connecting edge is either horizontal (same row) or vertical (up a row);
a reversed edge is not a second way to realize the same link. -/
theorem C_physical {m} (j k : Ix m) (r c : ℕ) :
    C m j k=1 ↔ RectangleMatchings.Allowed (coord r c j.val,coord r (c+1) k.val) := by
  simp only [C,RectangleMatchings.Allowed,RectangleMatchings.Forward,coord]
  by_cases h : link j k <;> simp [h] <;> unfold link at h <;> omega

def Runs (m : ℕ) : ℕ → Ix m→ Type
 | 0,i => {j : Ix m // order i j}
 | n+1,i => (j : {v : Ix m // order i v}) ×
   (k : {v : Ix m // link j.val v}) × Runs m n k.val

instance runsFinite (m n : ℕ) (i : Ix m) : Fintype (Runs m n i) := by
  induction n generalizing i with
  | zero => unfold Runs; infer_instance
  | succ n ih => unfold Runs; letI (k : Ix m) := ih k; infer_instance

private theorem subsum {ι} [Fintype ι] (Q : ι→Prop) [DecidablePred Q] (f : ι→ℕ) :
    (∑ z : {v : ι // Q v},f z.val) = ∑ z, (if Q z then 1 else 0)*f z := by
  classical
  have h := Finset.sum_subtype (F:=inferInstanceAs (Fintype {v // Q v})) (p:=Q) (Finset.univ.filter Q) (by simp) f
  rw [←h, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases q : Q x <;> simp [q]

private theorem row_mul {m} (P Q : Matrix (Ix m) (Ix m) ℕ) (i : Ix m) :
   ∑j,(P*Q) i j = ∑k,P i k*∑j,Q k j := by
  simp only [Matrix.mul_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem runs_matrix (m n : ℕ) (i : Ix m) :
    Fintype.card (Runs m n i) = ∑j, ((D m)*(C m*D m)^n) i j := by
  induction n generalizing i with
  | zero =>
    rw [pow_zero,Matrix.mul_one]
    change Fintype.card {j // order i j}=_
    have h := subsum (order i) (fun _=>1)
    simpa [D] using h
  | succ n ih =>
    change Fintype.card ((_ : {v // order i v}) × (_ : {v // link _ v}) × Runs m n _) = _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_sigma]
    simp_rw [ih]
    have id (j : Ix m) :
       (∑ l : {v // link j v}, ∑ z, (D m*(C m*D m)^n) l.val z) =
       ∑ l,C m j l * (∑ z, (D m*(C m*D m)^n) l z) := by
      exact subsum (link j) (fun l=>∑ z, (D m*(C m*D m)^n) l z)
    simp_rw [id]
    rw [subsum (order i) (fun j=>∑l,C m j l*∑z,(D m*(C m*D m)^n) l z)]
    have eq : D m*(C m*D m)^(n+1)=D m*(C m*(D m*(C m*D m)^n)) := by
      rw [pow_succ',Matrix.mul_assoc (C m) (D m)]
    rw [eq,row_mul]
    change (∑j,D m i j*(∑l,C m j l*∑z,(D m*(C m*D m)^n) l z))=_
    simp only [row_mul (C m)]

#print axioms D_physical
#print axioms C_physical
#print axioms runs_matrix
end RectangleTransfer
