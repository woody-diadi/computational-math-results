import Revival.Position

noncomputable section
open Matrix Complex Finset
open scoped ComplexConjugate
namespace Revival

def relative (m : ℕ) (a u : ℂ) : Prop :=
  ∃ T : ℕ, 0<T ∧ ∀ w : ℂ, w^m=1 → (symbol a u w 1)^T=1

private lemma scale_power {g : ℂ} {M : Mat} {d T : ℕ} (hg : g^d=1) :
    (g • M)^(T*d)=M^(T*d) := by
  rw [smul_pow,Nat.mul_comm,pow_mul g,hg,one_pow,one_smul]

private lemma square_symbol {z : ℂ} (hz : z≠0) (a u : ℂ) :
    symbol a u (z^2) 1 = z • block a u z := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [symbol,block,Matrix.smul_apply,smul_eq_mul,hz,mul_assoc,pow_two]

lemma relative_iff_double {m : ℕ} (hm : 0<m) (a u : ℂ) :
    relative m a u ↔ Periodic (2*m) a u := by
  constructor
  · rintro ⟨T,hT,h⟩
    refine ⟨T*(2*m),Nat.mul_pos hT (by omega),?_⟩
    intro z hz
    have hne := tors_ne_zero (show Tors z from ⟨2*m,by omega,hz⟩)
    rw [← scale_power (M:=block a u z) (T:=T) hz,← square_symbol hne, pow_mul,
      h _ (by rw [← pow_mul]; exact hz),one_pow]
  · rintro ⟨T,hT,h⟩
    refine ⟨T*(2*m),Nat.mul_pos hT (by omega),?_⟩
    intro w hw
    obtain ⟨z,rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0<2)
    have hz : z^(2*m)=1 := by rwa [pow_mul]
    have hne := tors_ne_zero (show Tors z from ⟨2*m,by omega,hz⟩)
    rw [square_symbol hne,scale_power hz,pow_mul,h z hz,one_pow]

section
variable {n : ℕ} [NeZero n]

private lemma char_order (p : ZMod n) : IsPrimitiveRoot (ZMod.stdAddChar p) (addOrderOf p) := by
  constructor
  · rw [← AddChar.map_nsmul_eq_pow,addOrderOf_nsmul_eq_zero,AddChar.map_zero_eq_one]
  · intro l hl
    apply addOrderOf_dvd_of_nsmul_eq_zero
    apply ZMod.injective_stdAddChar
    simpa only [AddChar.map_nsmul_eq_pow,AddChar.map_zero_eq_one] using hl

private lemma char_prod (p k : ZMod n) :
    ZMod.stdAddChar (p*k)=(ZMod.stdAddChar p)^k.val := by
  rw [← AddChar.map_nsmul_eq_pow,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_comm]

private lemma offset_symbol (a u : ℂ) (p q k : ZMod n) :
    symbol a u (ZMod.stdAddChar (p*k)) (ZMod.stdAddChar (q*k)) =
      ZMod.stdAddChar (q*k) • symbol a u (ZMod.stdAddChar ((p-q)*k)) 1 := by
  have sum : ZMod.stdAddChar (q*k) * ZMod.stdAddChar ((p-q)*k) = ZMod.stdAddChar (p*k) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [symbol,Matrix.smul_apply,smul_eq_mul,← mul_assoc,sum]

/-- The walk for arbitrary jumps is controlled by the order of their
difference. Common translations have finite order and do not affect existence
of a return. -/
theorem offsets_reduction (a u : ℂ) (p q : ZMod n) :
    PositionPeriodic a u p q ↔ Periodic (2*addOrderOf (p-q)) a u := by
  let m := addOrderOf (p-q)
  have mp : 0<m := addOrderOf_pos _
  letI : NeZero m := ⟨mp.ne'⟩
  rw [← relative_iff_double mp,position_criterion]
  have prim := char_order (p-q)
  constructor
  · rintro ⟨T,hT,h⟩
    refine ⟨T*n,Nat.mul_pos hT (NeZero.pos n),?_⟩
    intro w hw
    obtain ⟨i,_,hi⟩ := prim.eq_pow_of_pow_eq_one hw
    let k : ZMod n := i
    have hit : ZMod.stdAddChar ((p-q)*k)=w := by
      change ZMod.stdAddChar ((p-q)*(i:ZMod n))=w
      rw [mul_comm,← nsmul_eq_mul,AddChar.map_nsmul_eq_pow,hi]
    have per := h k
    rw [offset_symbol,hit] at per
    rw [← scale_power (M:=symbol a u w 1) (T:=T) (char_power (q*k)),pow_mul,per,one_pow]
  · rintro ⟨T,hT,h⟩
    refine ⟨T*n,Nat.mul_pos hT (NeZero.pos n),?_⟩
    intro k
    have hit : (ZMod.stdAddChar ((p-q)*k))^m=1 := by
      rw [char_prod,pow_right_comm,prim.pow_eq_one,one_pow]
    rw [offset_symbol,scale_power (char_power (q*k)),pow_mul,h _ hit,one_pow]

theorem offsets_iff (p q : ZMod n) :
    (∃ a u : ℂ, coinOK a u ∧ mixing a ∧ PositionPeriodic a u p q) ↔
      addOrderOf (p-q) ≤ 5 := by
  have mp : 0<addOrderOf (p-q) := addOrderOf_pos _
  simp_rw [offsets_reduction]
  change Admits (2*addOrderOf (p-q)) ↔ _
  rw [cycle_length_iff _ (by omega)]
  omega

end
end Revival
