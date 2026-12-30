import Transfer
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace RectangleScalar
abbrev PS := PowerSeries ℚ
noncomputable section
def t : PS := PowerSeries.X
def u : PS := 1 - t^2
def S (n : ℕ) : PS := ∑ j ∈ Finset.range n, u^j
def B (m : ℕ) : PS := 1 - t*(1+t)*S m

theorem S_zero : S 0 = 0 := by simp [S]
theorem S_succ (n : ℕ) : S (n+1) = S n + u^n := by simp [S,Finset.sum_range_succ]
theorem geom (n : ℕ) : t^2 * S n = 1-u^n := by
  induction n with
  | zero => simp [S_zero]
  | succ n ih =>
    rw [S_succ,mul_add,ih,pow_succ]
    unfold u
    ring

theorem B_polynomial (m : ℕ) : t * B m = (1+t)*(1-t^2)^m-1 := by
  unfold B
  calc
    t*(1-t*(1+t)*S m) = t-(1+t)*(t^2*S m) := by ring
    _ = _ := by rw [geom]; unfold u; ring

theorem B_constant (m : ℕ) : PowerSeries.constantCoeff ℚ (B m)=1 := by
  simp [B,t]

def Ev (m i : ℕ) : PS := (1+t)*(S m-S i)
def Od (i : ℕ) : PS := S (i+1)
def v (m i : ℕ) : PS := if i%2=0 then Ev m (i/2) else Od (i/2)
theorem v_even (m i : ℕ) : v m (2*i)=Ev m i := by
  unfold v; rw [show (2*i)%2=0 by omega,if_pos rfl,show (2*i)/2=i by omega]
theorem v_odd (m i : ℕ) : v m (2*i+1)=Od i := by
  unfold v; rw [if_neg (by omega),show (2*i+1)/2=i by omega]
theorem Cev (m i : ℕ) :
    B m+t*(Ev m i+S i)=u^i := by
  unfold B Ev
  calc
    _ = 1-t^2*S i := by ring
    _ = _ := by rw [geom]; ring
theorem Cod (m i : ℕ) :
    B m+t*(Ev m i+Od i)=(1+t)*u^i := by
  unfold Od
  rw [S_succ]
  calc
    _ = (B m+t*(Ev m i+S i))+t*u^i := by ring
    _ = _ := by rw [Cev]; ring

-- Split any finite natural range into consecutive even/odd pairs.
theorem sum_pairs {R : Type*} [AddCommMonoid R] (f : ℕ→R) (m : ℕ) :
    (∑ j ∈ Finset.range (2*m), f j) =
    ∑ j ∈ Finset.range m, (f (2*j)+f (2*j+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2*(m+1)=(2*m+1)+1 by omega,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]
    rw [add_assoc]

def Dact (m i : ℕ) (f : ℕ→PS) : PS :=
    ∑ j ∈ Finset.range (2*m), if ((i < j ∧ i%2=0 ∧ j%2=1) ∨
      (j < i ∧ j%2=0 ∧ i%2=1)) then f j else 0

def Cact (m i : ℕ) (f : ℕ→PS) : PS :=
    ∑ j ∈ Finset.range (2*m), if j=i ∨ j+1=i then f j else 0

theorem Cact_eq (m i : ℕ) (hi : i < 2*m) (f : ℕ→PS) :
    Cact m i f=f i+(if i=0 then 0 else f (i-1)) := by
  unfold Cact
  have h (j : ℕ) : (if j=i ∨ j+1=i then f j else 0) =
      (if j=i then f j else 0)+(if j+1=i then f j else 0) := by
    by_cases h₁ : j=i <;> by_cases h₂ : j+1=i <;> simp [h₁,h₂] at *
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [hb]
    · simp [hi]
  · by_cases h0 : i=0
    · subst i; simp
    · rw [if_neg h0,Finset.sum_eq_single (i-1)]
      · rw [if_pos (by omega)]
      · intro b _ hb; rw [if_neg (by omega)]
      · intro hmem; exfalso; apply hmem; simp; omega

theorem Dact_even (m i : ℕ) (f : ℕ→PS) :
    Dact m (2*i) f = ∑ j ∈ Finset.range m, if i ≤ j then f (2*j+1) else 0 := by
  unfold Dact
  rw [sum_pairs]
  apply Finset.sum_congr rfl
  intro j _
  have a : ¬ ((2*i < 2*j ∧ (2*i)%2=0 ∧ (2*j)%2=1) ∨
      (2*j < 2*i ∧ (2*j)%2=0 ∧ (2*i)%2=1)) := by omega
  have b : ((2*i < 2*j+1 ∧ (2*i)%2=0 ∧ (2*j+1)%2=1) ∨
      (2*j+1 < 2*i ∧ (2*j+1)%2=0 ∧ (2*i)%2=1)) ↔ i ≤ j := by omega
  simp only [a,b,if_false,zero_add]

theorem Dact_odd (m i : ℕ) (f : ℕ→PS) :
    Dact m (2*i+1) f= ∑ j ∈ Finset.range m, if j ≤ i then f (2*j) else 0 := by
  unfold Dact; rw [sum_pairs]
  apply Finset.sum_congr rfl
  intro j _
  have a : ((2*i+1 < 2*j ∧ (2*i+1)%2=0 ∧ (2*j)%2=1) ∨
      (2*j < 2*i+1 ∧ (2*j)%2=0 ∧ (2*i+1)%2=1)) ↔ j ≤ i := by omega
  have b : ¬ ((2*i+1 < 2*j+1 ∧ (2*i+1)%2=0 ∧ (2*j+1)%2=1) ∨
      (2*j+1 < 2*i+1 ∧ (2*j+1)%2=0 ∧ (2*i+1)%2=1)) := by omega
  simp only [a,b,if_false,add_zero]

theorem Cact_v_even (m i : ℕ) (hi : i < m):
    Cact m (2*i) (v m) = Ev m i+S i := by
  rw [Cact_eq _ _ (by omega),v_even]
  by_cases h:i=0
  · subst i; simp [S_zero]
  · have he : 2*i-1=2*(i-1)+1 := by omega
    rw [if_neg (by omega),he,v_odd,Od,show i-1+1=i by omega]

theorem Cact_v_odd (m i : ℕ) (hi : i < m):
    Cact m (2*i+1) (v m) = Od i+Ev m i := by
  rw [Cact_eq _ _ (by omega),v_odd,if_neg (by omega),show 2*i+1-1=2*i by omega,v_even]

theorem range_prefix {R : Type*} [AddCommMonoid R] (f : ℕ→R) {a m : ℕ} (h:a ≤ m):
    (∑ j ∈ Finset.range m, if j < a then f j else 0) = ∑ j ∈ Finset.range a,f j := by
  rw [←Finset.sum_filter]
  congr 1
  ext j; simp; omega

theorem range_suffix {R : Type*} [AddCommGroup R] (f : ℕ→R) {a m : ℕ} (h:a ≤ m):
    (∑ j ∈ Finset.range m, if a ≤ j then f j else 0) =
      (∑ j ∈ Finset.range m,f j) - ∑ j ∈ Finset.range a,f j := by
  rw [←Finset.sum_filter]
  have eq : (Finset.range m).filter (fun j=>a ≤ j)=Finset.Ico a m := by
    ext j; simp; omega
  rw [eq,Finset.sum_Ico_eq_sub f h]

theorem v_sol_even (m i : ℕ) (hi:i < m):
    v m (2*i)=Dact m (2*i) (fun j=>B m+t*Cact m j (v m)) := by
  rw [v_even,Dact_even]
  have term : ∀ j ∈ Finset.range m,
    (if i ≤ j then B m+t*Cact m (2*j+1) (v m) else 0) =
    (if i ≤ j then (1+t)*u^j else 0) := by
    intro j hj
    rw [Cact_v_odd _ _ (Finset.mem_range.mp hj),add_comm (Od j),Cod]
  rw [Finset.sum_congr rfl term,range_suffix _ hi.le]
  unfold Ev S
  simp only [←Finset.mul_sum]
  ring

theorem v_sol_odd (m i : ℕ) (hi:i < m):
    v m (2*i+1)=Dact m (2*i+1) (fun j=>B m+t*Cact m j (v m)) := by
  rw [v_odd,Dact_odd]
  have term : ∀ j ∈ Finset.range m,
    (if j ≤ i then B m+t*Cact m (2*j) (v m) else 0) =
    (if j < i+1 then u^j else 0) := by
    intro j hj
    rw [Cact_v_even _ _ (Finset.mem_range.mp hj),Cev]
    by_cases hjl : j ≤ i
    · simp [hjl,show j < i+1 by omega]
    · simp [hjl,show ¬ j < i+1 by omega]
  rw [Finset.sum_congr rfl term,range_prefix _ (by omega : i+1 ≤ m)]
  rfl

theorem v_sol (m i : ℕ) (hi:i < 2*m):
    v m i=Dact m i (fun j=>B m+t*Cact m j (v m)) := by
  by_cases h : i%2=0
  · have q : i=2*(i/2) := by omega
    conv_lhs => rw [q]
    conv_rhs => rw [q]
    exact v_sol_even m (i/2) (by omega)
  · have q : i=2*(i/2)+1 := by omega
    conv_lhs => rw [q]
    conv_rhs => rw [q]
    exact v_sol_odd m (i/2) (by omega)

end
end RectangleScalar
open scoped BigOperators
open RectangleTransfer
namespace RectangleScalar
noncomputable section

def d (m : ℕ) : Matrix (Ix m) (Ix m) PS :=
  fun i j => PowerSeries.C ℚ (D m i j : ℚ)
def c (m : ℕ) : Matrix (Ix m) (Ix m) PS :=
  fun i j => PowerSeries.C ℚ (C m i j : ℚ)

theorem d_apply (m:ℕ) (f:ℕ→PS) (i:Ix m) :
    (d m).mulVec (fun j=>f j.val) i = Dact m i.val f := by
  unfold Matrix.mulVec d Dact dotProduct
  simp only [D,order]
  simp_rw [apply_ite (Nat.cast : ℕ→ℚ),Nat.cast_zero,Nat.cast_one, apply_ite (PowerSeries.C ℚ), map_zero, map_one, ite_mul,one_mul,zero_mul]
  exact Fin.sum_univ_eq_sum_range (fun j=> if ((i.val < j ∧ i.val%2=0 ∧ j%2=1) ∨ (j < i.val ∧ j%2=0 ∧ i.val%2=1)) then f j else 0) (2*m)

theorem c_apply (m:ℕ) (f:ℕ→PS) (i:Ix m) :
    (c m).mulVec (fun j=>f j.val) i = Cact m i.val f := by
  unfold Matrix.mulVec c Cact dotProduct
  simp only [C,link]
  simp_rw [apply_ite (Nat.cast : ℕ→ℚ),Nat.cast_zero,Nat.cast_one, apply_ite (PowerSeries.C ℚ), map_zero, map_one, ite_mul,one_mul,zero_mul]
  exact Fin.sum_univ_eq_sum_range (fun j=> if j=i.val ∨ j+1=i.val then f j else 0) (2*m)

def V (m : ℕ) (i : Ix m) : PS := (B m)⁻¹ * v m i.val

theorem V_eq (m : ℕ) (i : Ix m):
    V m i = (d m).mulVec (fun j=>1+t*(c m).mulVec (V m) j) i := by
  have base : v m i.val = (d m).mulVec (fun j=>B m+t*(c m).mulVec (fun l=>v m l.val) j) i := by
    simp_rw [c_apply]
    rw [d_apply m (fun j=>B m+t*Cact m j (v m)) i]
    exact v_sol m i.val i.isLt
  have bb : (B m)⁻¹ * B m = 1 := PowerSeries.inv_mul_cancel _ (by rw [B_constant]; exact one_ne_zero)
  unfold V
  rw [base]
  unfold Matrix.mulVec dotProduct
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (B m)⁻¹*(d m i j*(B m+t*(∑ x,c m j x*v m x.val))) =
    d m i j*(1+t*(∑ x,c m j x*((B m)⁻¹*v m x.val)))
  have hh : (B m)⁻¹ * (∑ x, c m j x*v m x.val) =
      ∑ x, c m j x*((B m)⁻¹*v m x.val) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    ring
  rw [←hh]
  calc
    _ = d m i j*((B m)⁻¹*B m+t*((B m)⁻¹*(∑ x,c m j x*v m x.val))) := by ring
    _ = _ := by rw [bb]

theorem sum_S (m : ℕ) : t^2 * (∑ j ∈ Finset.range m,S j) = (m:PS)-S m := by
  rw [Finset.mul_sum]
  simp_rw [geom]
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_one]
  rfl

theorem sum_v (m : ℕ) :
    t^2 * (∑ j ∈ Finset.range (2*m),v m j)=1-(1+(m:PS)*t)*B m := by
  rw [sum_pairs]
  simp_rw [v_even,v_odd,Ev,Od,S_succ]
  have h (j : ℕ) : (1+t)*(S m-S j)+(S j+u^j) = (1+t)*S m-t*S j+u^j := by ring
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum]
  change t^2*((m:PS)*((1+t)*S m)-t*(∑ j ∈ Finset.range m,S j)+S m)=_
  calc
    _ = t^2*((m:PS)*((1+t)*S m)+S m)-t*(t^2*(∑ j ∈ Finset.range m,S j)) := by ring
    _ = _ := by rw [sum_S]; unfold B; ring

-- Entry of row-summed original transfer matrix.
def row (m k : ℕ) (i : Ix m) : ℕ := ∑ j, (D m*(C m*D m)^k) i j

theorem row_zero (m : ℕ) (i : Ix m) : row m 0 i = ∑ j,D m i j := by simp [row]
theorem row_mul (m : ℕ) (P Q : Matrix (Ix m) (Ix m) ℕ) (i : Ix m) :
    ∑ j,(P*Q) i j = ∑ j,P i j*∑ x,Q j x := by
  simp only [Matrix.mul_apply,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem row_succ (m k:ℕ) (i:Ix m) :
    row m (k+1) i = ∑ j, D m i j * ∑ x,C m j x*row m k x := by
  unfold row
  have eq : D m*(C m*D m)^(k+1)=D m*(C m*(D m*(C m*D m)^k)) := by
    rw [pow_succ',Matrix.mul_assoc (C m) (D m)]
  rw [eq,row_mul]
  simp only [row_mul m (C m)]


theorem V_coeff (m k : ℕ) (i : Ix m) :
    PowerSeries.coeff ℚ k (V m i) = (row m k i : ℚ) := by
  induction k generalizing i with
  | zero =>
    rw [V_eq,row_zero]
    unfold Matrix.mulVec dotProduct d
    simp only [map_sum,PowerSeries.coeff_C_mul,LinearMap.map_add,t,
      PowerSeries.coeff_zero_X_mul,PowerSeries.coeff_zero_one,add_zero,mul_one,Nat.cast_sum]
  | succ k ih =>
    rw [V_eq,row_succ]
    unfold Matrix.mulVec dotProduct d c
    simp only [map_sum,PowerSeries.coeff_C_mul,LinearMap.map_add,t,
      PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_one,Nat.succ_ne_zero,if_false,zero_add,ih,Nat.cast_sum,Nat.cast_mul]

def A (m k : ℕ) : ℕ := ∑ i, row m k i

theorem generating_series (m : ℕ) :
    PowerSeries.mk (fun k => (A m k:ℚ)) = ∑ i : Ix m, V m i := by
  apply PowerSeries.ext
  intro n
  simp only [PowerSeries.coeff_mk,map_sum,V_coeff,A,Nat.cast_sum]

theorem scalar_mother (m : ℕ) :
    t^2 * PowerSeries.mk (fun k => (A m k:ℚ)) = (B m)⁻¹ -1-(m:PS)*t := by
  rw [generating_series]
  unfold V
  rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range (v m) (2*m)]
  have bb : (B m)⁻¹ * B m = 1 := PowerSeries.inv_mul_cancel _ (by rw [B_constant]; exact one_ne_zero)
  calc
    _ = (B m)⁻¹*(t^2*(∑ j ∈ Finset.range (2*m),v m j)) := by ring
    _ = _ := by
      rw [sum_v]
      calc
        _ = (B m)⁻¹-(1+(m:PS)*t)*((B m)⁻¹*B m) := by ring
        _ = _ := by rw [bb]; ring

theorem scalar_coefficient (m k : ℕ) :
    PowerSeries.coeff ℚ (k+2) (B m)⁻¹ = (A m k:ℚ) := by
  have h := congrArg (PowerSeries.coeff ℚ (k+2)) (scalar_mother m)
  simp only [t] at h
  rw [mul_comm (PowerSeries.X ^ 2),PowerSeries.coeff_mul_X_pow,PowerSeries.coeff_mk] at h
  rw [map_sub,map_sub] at h
  have hzero1 : PowerSeries.coeff ℚ (k+2) (1:PS)=0 := by
    simp [PowerSeries.coeff_one]
  have hzero2 : PowerSeries.coeff ℚ (k+2) ((m:PS)*PowerSeries.X)=0 := by
    rw [show k+2=(k+1)+1 by omega,PowerSeries.coeff_succ_mul_X]
    rw [show (m:PS)=PowerSeries.C ℚ (m:ℚ) by simp]
    exact PowerSeries.coeff_succ_C
  rw [hzero1,hzero2,sub_zero,sub_zero] at h
  exact h.symm

/-- The coefficient counts the actual admissible plateau port sequences,
    not a separately posited generating recurrence. -/
theorem scalar_ports (m k : ℕ) :
    PowerSeries.coeff ℚ (k+2) (B m)⁻¹ =
      ((∑ i : Ix m, Fintype.card (Runs m k i) : ℕ):ℚ) := by
  rw [scalar_coefficient]
  unfold A row
  simp_rw [runs_matrix]
end
end RectangleScalar

/-! Kernel axiom inventory for every named declaration in this module. -/
#print axioms RectangleScalar.PS
#print axioms RectangleScalar.t
#print axioms RectangleScalar.u
#print axioms RectangleScalar.S
#print axioms RectangleScalar.B
#print axioms RectangleScalar.S_zero
#print axioms RectangleScalar.S_succ
#print axioms RectangleScalar.geom
#print axioms RectangleScalar.B_polynomial
#print axioms RectangleScalar.B_constant
#print axioms RectangleScalar.Ev
#print axioms RectangleScalar.Od
#print axioms RectangleScalar.v
#print axioms RectangleScalar.v_even
#print axioms RectangleScalar.v_odd
#print axioms RectangleScalar.Cev
#print axioms RectangleScalar.Cod
#print axioms RectangleScalar.sum_pairs
#print axioms RectangleScalar.Dact
#print axioms RectangleScalar.Cact
#print axioms RectangleScalar.Cact_eq
#print axioms RectangleScalar.Dact_even
#print axioms RectangleScalar.Dact_odd
#print axioms RectangleScalar.Cact_v_even
#print axioms RectangleScalar.Cact_v_odd
#print axioms RectangleScalar.range_prefix
#print axioms RectangleScalar.range_suffix
#print axioms RectangleScalar.v_sol_even
#print axioms RectangleScalar.v_sol_odd
#print axioms RectangleScalar.v_sol
#print axioms RectangleScalar.d
#print axioms RectangleScalar.c
#print axioms RectangleScalar.d_apply
#print axioms RectangleScalar.c_apply
#print axioms RectangleScalar.V
#print axioms RectangleScalar.V_eq
#print axioms RectangleScalar.sum_S
#print axioms RectangleScalar.sum_v
#print axioms RectangleScalar.row
#print axioms RectangleScalar.row_zero
#print axioms RectangleScalar.row_mul
#print axioms RectangleScalar.row_succ
#print axioms RectangleScalar.V_coeff
#print axioms RectangleScalar.A
#print axioms RectangleScalar.generating_series
#print axioms RectangleScalar.scalar_mother
#print axioms RectangleScalar.scalar_coefficient
#print axioms RectangleScalar.scalar_ports
