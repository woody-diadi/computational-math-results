import Revival.Classification
import Mathlib.Analysis.Fourier.ZMod

noncomputable section
open Finset Matrix Complex
open scoped ComplexConjugate
namespace Revival

abbrev State (n : ℕ) := Fin 2 → ZMod n → ℂ

/-- Two channel offsets in the incoming-amplitude convention. -/
def step {n : ℕ} (a u : ℂ) (p q : ZMod n) (F : State n) : State n :=
  ![fun x => a*F 0 (x+p)+u*F 1 (x+p),
    fun x => -(conj u)*F 0 (x+q)+conj a*F 1 (x+q)]

def evolve {n : ℕ} (a u : ℂ) (p q : ZMod n) : ℕ → State n → State n
  | 0, F => F
  | k+1, F => step a u p q (evolve a u p q k F)

def PositionPeriodic {n : ℕ} (a u : ℂ) (p q : ZMod n) : Prop :=
  ∃ T : ℕ, 0<T ∧ ∀ F : State n, evolve a u p q T F=F

def symbol (a u x y : ℂ) : Mat := !![x*a,x*u; -y*conj u,y*conj a]

section
variable {n : ℕ} [NeZero n]

def fourier (F : State n) (k : ZMod n) (i : Fin 2) := ZMod.dft (F i) k

lemma shift_dft (d k : ZMod n) (f : ZMod n → ℂ) :
    ZMod.dft (fun x => f (x+d)) k = ZMod.stdAddChar (d*k)*ZMod.dft f k := by
  rw [ZMod.dft_apply,ZMod.dft_apply,Finset.mul_sum]
  simp only [smul_eq_mul]
  calc
    _ = ∑ x : ZMod n, ZMod.stdAddChar (d*k)*(ZMod.stdAddChar (-((x+d)*k))*f (x+d)) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← mul_assoc,← AddChar.map_add_eq_mul,show d*k + -((x+d)*k) = -(x*k) by ring]
    _ = _ := Equiv.sum_comp (Equiv.addRight d) (fun y => ZMod.stdAddChar (d*k)*(ZMod.stdAddChar (-(y*k))*f y))

private lemma mix_dft (c b : ℂ) (f g : ZMod n → ℂ) (k : ZMod n) :
    ZMod.dft (fun x => c*f x+b*g x) k=c*ZMod.dft f k+b*ZMod.dft g k := by
  change ZMod.dft ((fun x => c*f x)+(fun x => b*g x)) k=_
  rw [map_add,ZMod.dft_const_mul,ZMod.dft_const_mul]; rfl

lemma fourier_step (a u : ℂ) (p q : ZMod n) (F : State n) (k : ZMod n) :
    fourier (step a u p q F) k =
      symbol a u (ZMod.stdAddChar (p*k)) (ZMod.stdAddChar (q*k)) *ᵥ fourier F k := by
  funext i
  fin_cases i
  · change ZMod.dft (fun x => (fun y => a*F 0 y+u*F 1 y) (x+p)) k=_
    rw [shift_dft p k (fun y => a*F 0 y+u*F 1 y),mix_dft]
    simp [symbol,Matrix.mulVec, dotProduct, Fin.sum_univ_two,fourier]; ring
  · change ZMod.dft (fun x => (fun y => -(conj u)*F 0 y+conj a*F 1 y) (x+q)) k=_
    rw [shift_dft q k (fun y => -(conj u)*F 0 y+conj a*F 1 y),mix_dft]
    simp [symbol,Matrix.mulVec, dotProduct, Fin.sum_univ_two,fourier]; ring

theorem fourier_evolve (a u : ℂ) (p q : ZMod n) (F : State n) (k : ZMod n) (T : ℕ) :
    fourier (evolve a u p q T F) k =
      (symbol a u (ZMod.stdAddChar (p*k)) (ZMod.stdAddChar (q*k)))^T *ᵥ fourier F k := by
  induction T with
  | zero => simp [evolve]
  | succ t ih => rw [evolve,fourier_step,ih,Matrix.mulVec_mulVec,pow_succ']

theorem position_criterion (a u : ℂ) (p q : ZMod n) : PositionPeriodic a u p q ↔
    ∃ T : ℕ, 0<T ∧ ∀ k : ZMod n,
      (symbol a u (ZMod.stdAddChar (p*k)) (ZMod.stdAddChar (q*k)))^T=1 := by
  constructor
  · rintro ⟨T,hT,h⟩
    refine ⟨T,hT,?_⟩
    intro k
    apply Matrix.ext_of_mulVec_single
    intro j
    let F : State n := fun i => ZMod.dft.symm (fun _ : ZMod n => (Pi.single j (1:ℂ) : Fin 2 → ℂ) i)
    have hf : fourier F k=Pi.single j 1 := by funext i; simp [F,fourier]
    have eq := fourier_evolve a u p q F k T
    rw [h F,hf] at eq
    simpa only [Matrix.one_mulVec] using eq.symm
  · rintro ⟨T,hT,h⟩
    refine ⟨T,hT,?_⟩
    intro F; funext i; apply ZMod.dft.injective; funext k
    have eq := fourier_evolve a u p q F k T
    rw [h k,Matrix.one_mulVec] at eq
    exact congrFun eq i

lemma char_power (k : ZMod n) : (ZMod.stdAddChar k)^n=1 := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul,ZMod.natCast_self,zero_mul,AddChar.map_zero_eq_one]

lemma char_surj {z : ℂ} (hz : z^n=1) : ∃ k : ZMod n, ZMod.stdAddChar k=z := by
  have hp := Complex.isPrimitiveRoot_exp n (NeZero.ne n)
  obtain ⟨j,_,hj⟩ := hp.eq_pow_of_pow_eq_one hz
  refine ⟨j,?_⟩
  rw [← hj,ZMod.stdAddChar_apply, ZMod.toCircle_natCast,← Complex.exp_nat_mul]
  congr 1; ring

lemma char_neg (k : ZMod n) : ZMod.stdAddChar (-k)=(ZMod.stdAddChar k)⁻¹ := by
  have hz := tors_ne_zero (show Tors (ZMod.stdAddChar k) from ⟨n,NeZero.pos n,char_power k⟩)
  rw [← one_div]; apply (eq_div_iff hz).mpr; simp [← AddChar.map_add_eq_mul]

theorem position_standard_iff (a u : ℂ) :
    PositionPeriodic a u (1:ZMod n) (-1) ↔ Periodic n a u := by
  rw [position_criterion]
  simp only [one_mul,neg_one_mul,char_neg]
  change (∃ T : ℕ, 0<T ∧ ∀ k : ZMod n, (block a u (ZMod.stdAddChar k))^T=1) ↔ _
  constructor
  · rintro ⟨T,ht,h⟩
    exact ⟨T,ht,fun z hz => by obtain ⟨k,rfl⟩ := char_surj hz; exact h k⟩
  · rintro ⟨T,ht,h⟩; exact ⟨T,ht,fun k => h _ (char_power k)⟩

theorem position_cycle_iff (hn : 2≤n) :
    (∃ a u : ℂ, coinOK a u ∧ mixing a ∧ PositionPeriodic a u (1:ZMod n) (-1)) ↔
      n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=8 ∨ n=10 := by
  simpa only [position_standard_iff,Admits] using cycle_length_iff n hn

end
end Revival
