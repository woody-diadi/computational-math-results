import Revival.Spectrum
import Revival.Three

noncomputable section
open Finset Complex Matrix
open scoped ComplexConjugate
namespace Revival

def zeroFamily (x y z : ℂ) : Prop :=
  (x=0 ∧ TracePair y) ∨ (y=0 ∧ TracePair z) ∨ (z=0 ∧ TracePair x)

lemma sum_three_modes (a : ℂ) :
    mode a 3 0 + mode a 3 1 + mode a 3 2=0 := by
  let w := root 3
  have p := root_primitive 3 (by decide)
  have hw : w≠0 := p.isUnit (by decide) |>.ne_zero
  have hg := p.geom_sum_eq_zero (by decide)
  change (∑ j ∈ range 3, w^j)=0 at hg
  norm_num [sum_range_succ] at hg
  change wave a (conj a) w 0 + wave a (conj a) w 1 + wave a (conj a) w 2=0
  simp only [wave,pow_zero,inv_one,mul_one,pow_one]
  field_simp
  have hw3 : w^3=1 := p.pow_eq_one
  linear_combination (a*w^2+conj a)*hg + (a*w^2+conj a)*hw3

lemma quadratic_three_modes (a : ℂ) :
    (mode a 3 0)^2+(mode a 3 0)*(mode a 3 1)+(mode a 3 1)^2=3*(normSq a:ℂ) := by
  have p := (root_primitive 3 (by decide)).pow_of_coprime 2 (by decide)
  have h := moment (k:=1) p (by decide) a (conj a)
  norm_num [sum_range_succ,Nat.choose] at h
  change mode a 3 0 ^ 2 + mode a 3 1 ^ 2 + mode a 3 2 ^ 2 = 6 * (a * conj a) at h
  have hs := sum_three_modes a
  rw [← Complex.mul_conj]
  linear_combination h/2 + (mode a 3 0+mode a 3 1-mode a 3 2)*hs/2

private lemma traces_of_zero_family {x y z : ℂ} (hs : x+y+z=0) (h : zeroFamily x y z) :
    TracePair x ∧ TracePair y ∧ TracePair z := by
  rcases h with ⟨rfl,hy⟩|⟨rfl,hz⟩|⟨rfl,hx⟩
  · have he : z= -y := by linear_combination hs
    exact ⟨trace_zero,hy,he ▸ trace_neg hy⟩
  · have he : x= -z := by linear_combination hs
    exact ⟨he ▸ trace_neg hz,trace_zero,hz⟩
  · have he : y= -x := by linear_combination hs
    exact ⟨hx,he ▸ trace_neg hx,trace_zero⟩

private lemma golden_polynomial {t s v : ℂ} (he : t^3-s*t-v=0)
    (hq : s=2) (hv : v=1 ∨ v= -1) : t^2=1 ∨ t^4-3*t^2+1=0 := by
  subst s
  have h : (t^2-1)*(t^4-3*t^2+1)=0 := by
    rcases hv with rfl|rfl
    · linear_combination (t^3-2*t+1)*he
    · linear_combination (t^3-2*t-1)*he
  exact (mul_eq_zero.mp h).imp_left sub_eq_zero.mp

/-- For a three-cycle the infinite one-angle family and the isolated golden
triple exhaust all mixing coins. The six-cycle has exactly the same coins. -/
theorem three_iff {a u : ℂ} (hc : coinOK a u) (hm : mixing a) :
    let x := mode a 3 0
    let y := mode a 3 1
    let z := mode a 3 2
    Periodic 3 a u ↔ zeroFamily x y z ∨
      (normSq a=2/3 ∧ (x*y*z=1 ∨ x*y*z= -1)) := by
  classical
  let x := mode a 3 0
  let y := mode a 3 1
  let z := mode a 3 2
  change Periodic 3 a u ↔ zeroFamily x y z ∨ (normSq a=2/3 ∧ (x*y*z=1 ∨ x*y*z= -1))
  have hsum : x+y+z=0 := sum_three_modes a
  have hval : x^2+x*y+y^2=3*(normSq a:ℂ) := quadratic_three_modes a
  constructor
  · intro hp
    have all := (modes_iff (by decide : 0<3) hc hm).mp hp
    have s : Samples 3 a (conj a) (root 3) :=
      ⟨(root_primitive 3 (by decide)).pow_of_coprime 2 (by decide),all⟩
    obtain ⟨K,hfin,ha,hb,hw,sk⟩ := number_field_model s (by decide)
    letI : FiniteDimensional ℚ K := hfin
    letI : NumberField K := {}
    let val (j : ℕ) := wave (⟨a,ha⟩:K) (⟨conj a,hb⟩:K) (⟨root 3,hw⟩:K) j
    have h := three_trace_field (sk.traces 0 (by decide)) (sk.traces 1 (by decide))
      (sk.traces 2 (by decide)) (show val 0+val 1+val 2=0 from Subtype.ext hsum)
    rcases h with h|h|⟨hq,hp⟩
    · have hz : x*y*z=0 := congrArg Subtype.val h
      rcases mul_eq_zero.mp hz with hh|hh
      · rcases mul_eq_zero.mp hh with hh|hh
        · exact Or.inl (Or.inl ⟨hh,all 1 (by decide)⟩)
        · exact Or.inl (Or.inr (Or.inl ⟨hh,all 2 (by decide)⟩))
      · exact Or.inl (Or.inr (Or.inr ⟨hh,all 0 (by decide)⟩))
    · have e : x^2+x*y+y^2=3 := congrArg Subtype.val h
      rw [hval] at e
      have eq : 3*normSq a=(3:ℝ) := by exact_mod_cast e
      have := hm.2; linarith
    · have e : x^2+x*y+y^2=2 := congrArg Subtype.val hq
      rw [hval] at e
      have eq : 3*normSq a=(2:ℝ) := by exact_mod_cast e
      right; refine ⟨by linarith,?_⟩
      exact hp.imp (fun h => congrArg Subtype.val h) (fun h => congrArg Subtype.val h)
  · intro h; apply (modes_iff (by decide) hc hm).mpr
    rcases h with h|⟨hq,hv⟩
    · obtain ⟨hx,hy,hz⟩ := traces_of_zero_family hsum h
      intro i hi; interval_cases i <;> assumption
    · have heq : x^2+x*y+y^2=2 := by rw [hval,hq]; norm_num
      have poly (t : ℂ) (ht : t=x ∨ t=y ∨ t=z) : t^2=1 ∨ t^4-3*t^2+1=0 := by
        apply golden_polynomial (s:=x^2+x*y+y^2) (v:=x*y*z) _ heq hv
        rcases ht with rfl|rfl|rfl
        · linear_combination -(x*y)*hsum
        · linear_combination -(x*y)*hsum
        · linear_combination (z^2-z*(x+y))*hsum
      intro i hi
      let w := (root 3)^i
      have wn : w≠0 := pow_ne_zero _ ((root_primitive 3 (by decide)).isUnit (by decide)).ne_zero
      let M := block a u w
      have hd : M.det=1 := block_det hc wn
      have tr : M.trace=mode a 3 i := block_trace ..
      have hp := poly (mode a 3 i) (by interval_cases i <;> simp [x,y,z])
      rw [← tr] at hp ⊢
      rcases hp with he|he
      · exact matrix_torsion_trace hd (by decide : 0<6) (tors6 hd he)
      · exact matrix_torsion_trace hd (by decide : 0<10) (tors10 hd he)

lemma block_neg (a u z : ℂ) : block a u (-z) = -block a u z := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [block]

theorem double_odd_iff {n : ℕ} (ho : Odd n) (a u : ℂ) :
    Periodic (2*n) a u ↔ Periodic n a u := by
  constructor
  · rintro ⟨T,hT,h⟩
    exact ⟨T,hT,fun z hz => h _ (by rw [Nat.mul_comm,pow_mul,hz,one_pow])⟩
  · rintro ⟨T,hT,h⟩
    refine ⟨2*T,by omega,?_⟩
    intro z hz
    rw [Nat.mul_comm 2 n,pow_mul] at hz
    rcases sq_eq_one_iff.mp hz with he|he
    · exact power_multiple (h z he) (by exact dvd_mul_left _ _)
    · have hn : (-z)^n=1 := by rw [ho.neg_pow,he,neg_neg]
      have hm := h (-z) hn
      rw [block_neg] at hm
      rw [pow_mul,← neg_sq (block a u z),← pow_mul,Nat.mul_comm,pow_mul,hm,one_pow]

private lemma trace_at {n : ℕ} (hc : coinOK a u) (hp : Periodic n a u)
    {w : ℂ} (hw : w^n=1) (hn : 0<n) : TracePair (a*w+conj a*w⁻¹) := by
  obtain ⟨t,ht,h⟩ := hp
  rw [← block_trace a u w]
  exact matrix_torsion_trace (block_det hc (tors_ne_zero ⟨n,hn,hw⟩)) ht (h _ hw)

theorem two_iff {a u : ℂ} (hc : coinOK a u) (hm : mixing a) :
    Periodic 2 a u ↔ TracePair (a+conj a) := by
  constructor
  · intro hp; simpa using trace_at hc hp (w:=1) (by norm_num) (by decide)
  · intro h; apply (modes_iff (by decide) hc hm).mpr
    intro i hi
    have hr : root 2= -1 := (root_primitive 2 (by decide)).eq_neg_one_of_two_right
    interval_cases i
    · simpa [mode,wave] using h
    · simpa [mode,wave,hr,add_comm] using trace_neg h

theorem four_iff {a u : ℂ} (hc : coinOK a u) (hm : mixing a) :
    Periodic 4 a u ↔ TracePair (a+conj a) ∧ TracePair (a*I+conj a*I⁻¹) := by
  have i4 : I^4=1 := by rw [show 4=2*2 by decide,pow_mul,Complex.I_sq]; norm_num
  constructor
  · intro hp; exact ⟨by simpa using trace_at hc hp (w:=1) (by norm_num) (by decide),
      trace_at hc hp i4 (by decide)⟩
  · rintro ⟨h₀,h₁⟩; apply (modes_iff (by decide) hc hm).mpr
    intro j _
    let w := (root 4)^j
    have hw : w^4=1 := by dsimp [w]; rw [pow_right_comm,(root_primitive 4 (by decide)).pow_eq_one,one_pow]
    change TracePair (a*w+conj a*w⁻¹)
    have eq : (w-1)*(w+1)*(w-I)*(w+I)=0 := by
      calc
        _ = (w^2-1)*(w^2-I^2) := by ring
        _ = 0 := by rw [Complex.I_sq]; linear_combination hw
    rcases mul_eq_zero.mp eq with h|h
    · rcases mul_eq_zero.mp h with h|h
      · rcases mul_eq_zero.mp h with h|h
        · rw [sub_eq_zero.mp h]; simpa using h₀
        · rw [show w= -1 by linear_combination h]; simpa [add_comm] using trace_neg h₀
      · rw [sub_eq_zero.mp h]; exact h₁
    · rw [show w= -I by linear_combination h]
      simpa [neg_add_rev, add_comm] using trace_neg h₁

end Revival
