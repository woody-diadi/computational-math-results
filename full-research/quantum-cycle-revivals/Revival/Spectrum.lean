import Revival.Classification
import Revival.Phase

noncomputable section
open Finset Complex Matrix
open scoped ComplexConjugate
namespace Revival

def root (n : ℕ) : ℂ := exp (2*Real.pi*I/(n:ℂ))
lemma root_primitive (n : ℕ) (hn : 0<n) : IsPrimitiveRoot (root n) n :=
  Complex.isPrimitiveRoot_exp n hn.ne'
def mode (a : ℂ) (n j : ℕ) := wave a (conj a) (root n) j

lemma trace_neg {v : ℂ} (h : TracePair v) : TracePair (-v) := by
  obtain ⟨u,⟨t,ht,he⟩,rfl⟩ := h
  refine ⟨-u,⟨2*t,by omega,?_⟩,?_⟩
  · rw [pow_mul,neg_sq,← pow_mul,Nat.mul_comm,pow_mul,he,one_pow]
  · rw [inv_neg]; ring

lemma trace_zero : TracePair (0:ℂ) := by
  refine ⟨I,⟨4,by decide,?_⟩,?_⟩
  · rw [show 4=2*2 by decide,pow_mul,Complex.I_sq]; norm_num
  · rw [Complex.inv_I]; ring

private lemma sine_value (u : ℂ) (hu : u≠0) :
    ∀ j : ℕ, sine (u+u⁻¹) j*(u-u⁻¹)=u^j-(u^j)⁻¹
  | 0 => by simp [sine]
  | 1 => by simp [sine]
  | k+2 => by
    rw [sine,sub_mul,mul_assoc,sine_value u hu (k+1),sine_value u hu k]
    have id (v : ℂ) (hv : v≠0) : (u+u⁻¹)*(v*u-(v*u)⁻¹)-(v-v⁻¹)=
        v*u*u-(v*u*u)⁻¹ := by field_simp [hu,hv]; ring
    simpa only [pow_succ] using id (u^k) (pow_ne_zero k hu)

lemma finite_of_trace {M : Mat} (hd : M.det=1) (small : ‖M.trace‖<2)
    (h : TracePair M.trace) : ∃ t : ℕ, 0<t ∧ M^t=1 := by
  obtain ⟨u,⟨t,ht,he⟩,hu⟩ := h
  have un := tors_ne_zero (show Tors u from ⟨t,ht,he⟩)
  have ne : u-u⁻¹≠0 := by
    intro e
    have q : u^2=1 := by
      have eq := sub_eq_zero.mp e
      field_simp at eq
      linear_combination eq
    rcases sq_eq_one_iff.mp q with rfl|rfl <;> norm_num [hu] at small
  cases t with
  | zero => omega
  | succ k =>
    have id := sine_value u un (k+1)
    rw [he,inv_one,sub_self,← hu] at id
    exact ⟨_,by omega,period_from_sine M hd k ((mul_eq_zero.mp id).resolve_right ne)⟩

lemma trace_short {a u z : ℂ} (hm : mixing a) (hz : ‖z‖=1) :
    ‖(block a u z).trace‖<2 := by
  have ha := hm.2
  rw [Complex.normSq_eq_norm_sq] at ha
  have hn : ‖a‖<1 := by nlinarith [norm_nonneg a,sq_nonneg (‖a‖-1)]
  rw [block_trace]
  calc
    _ ≤ ‖a*z‖+‖conj a*z⁻¹‖ := norm_add_le .. 
    _ < _ := by simp [hz]; linarith

theorem modes_iff {n : ℕ} (hn : 0<n) {a u : ℂ} (hc : coinOK a u) (hm : mixing a) :
    Periodic n a u ↔ ∀ j<n, TracePair (mode a n j) := by
  letI : NeZero n := ⟨hn.ne'⟩
  let z := root n
  have p := root_primitive n hn
  have hp (j : ℕ) : (z^j)^n=1 := by rw [pow_right_comm]; simp [z,p.pow_eq_one]
  have nz j := tors_ne_zero (show Tors (z^j) from ⟨n,hn,hp j⟩)
  have tr (j : ℕ) : (block a u (z^j)).trace=mode a n j := block_trace ..
  constructor
  · rintro ⟨t,ht,h⟩ j _
    rw [← tr]
    exact matrix_torsion_trace (block_det hc (nz _)) ht (h _ (hp j))
  · intro h
    have each (j : Fin n) : ∃ t : ℕ, 0<t ∧ (block a u (z^(j:ℕ)))^t=1 :=
      finite_of_trace (block_det hc (nz _)) (trace_short hm (Complex.norm_eq_one_of_pow_eq_one (hp j) hn.ne'))
        ((tr j).symm ▸ h j j.isLt)
    let t (j : Fin n) := (each j).choose
    refine ⟨∏ j, t j,Finset.prod_pos (fun j _ => (each j).choose_spec.1),?_⟩
    intro w hw
    obtain ⟨j,hj,hj'⟩ := p.eq_pow_of_pow_eq_one hw
    rw [← hj']
    exact power_multiple (each ⟨j,hj⟩).choose_spec.2 (Finset.dvd_prod_of_mem t (mem_univ (⟨j,hj⟩ : Fin n)))

lemma trace_modes_square {n : ℕ} (hn : 0<n) {a u : ℂ} (hc : coinOK a u) (hm : mixing a)
    {d v : ℂ} (hd : coinOK d v) (hp : Periodic n d v)
    (h : ∀ j<n, ∃ z : ℂ, z^n=1 ∧ (mode a n j)^2=(block d v z).trace^2) : Periodic n a u := by
  apply (modes_iff hn hc hm).mpr
  obtain ⟨T,hT,hp⟩ := hp
  intro j hj
  obtain ⟨z,hz,hs⟩ := h j hj
  have htr := matrix_torsion_trace (block_det hd (tors_ne_zero ⟨n,hn,hz⟩)) hT (hp z hz)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he|he
  · exact he ▸ htr
  · exact he ▸ trace_neg htr

lemma chord_rephase {a d w : ℂ} (hd : d≠0) (hw : w≠0)
    (hz : a*d+conj a*d⁻¹=0) :
    (a*w+conj a*w⁻¹)^2=(normSq a:ℂ)*chord ((w/d)^2) := by
  have eq : conj a = -a*d^2 := by field_simp [hd] at hz; linear_combination hz
  rw [← Complex.mul_conj,eq]; unfold chord; field_simp; ring

theorem phase_suff {n : ℕ} (hn : 0<n) {a u : ℂ} (hc : coinOK a u) (hm : mixing a)
    (hp : Periodic n (diagCoin (normSq a)) (offCoin (normSq a)))
    {d : ℂ} (hd : d^n=1) (hz : a*d+conj a*d⁻¹=0) : Periodic n a u := by
  have hd' := tors_ne_zero (show Tors d from ⟨n,hn,hd⟩)
  apply trace_modes_square hn hc hm (coin_build hm.1 hm.2).1 hp
  intro j _
  let w := (root n)^j
  have hw : w^n=1 := by dsimp [w]; rw [pow_right_comm,(root_primitive n hn).pow_eq_one,one_pow]
  have hne := tors_ne_zero (show Tors w from ⟨n,hn,hw⟩)
  refine ⟨w/d,by rw [div_pow,hw,hd,div_one],?_⟩
  rw [trace_square hm.1.le _ (div_ne_zero hne hd')]
  exact chord_rephase hd' hne hz

theorem high_phase_iff {n : ℕ} (hn : n=5 ∨ n=8 ∨ n=10) {a u : ℂ}
    (hc : coinOK a u) (hm : mixing a) :
    Periodic n a u ↔
      ((n=8 ∧ normSq a=1/2) ∨ (n≠8 ∧ 5*normSq a*(1-normSq a)=1)) ∧
      ∃ d : ℂ, d^n=1 ∧ a*d+conj a*d⁻¹=0 := by
  have npos : 0<n := by omega
  constructor
  · intro hp
    have cls := physical_bounds npos hc hm hp
    have p := root_primitive n npos
    have mk (m : ℕ) (pm : IsPrimitiveRoot ((root n)^2) m) (le : m≤n) (hm' : m=4 ∨ m=5) :
        ∃ d : ℂ, d^n=1 ∧ a*d+conj a*d⁻¹=0 := by
      have s : Samples m a (conj a) (root n) := ⟨pm,fun j hj => (modes_iff npos hc hm).mp hp j (by omega)⟩
      obtain ⟨j,hj,he⟩ := zero_sample s hm' (Complex.mul_conj a) hm.1 hm.2
      exact ⟨_,by rw [pow_right_comm,p.pow_eq_one,one_pow],he⟩
    rcases hn with rfl|rfl|rfl
    · exact ⟨Or.inr ⟨by decide,cls.2.2 (by decide)⟩,mk 5 (p.pow_of_coprime 2 (by decide)) (by decide) (Or.inr rfl)⟩
    · exact ⟨Or.inl ⟨rfl,cls.2.1 (by decide)⟩,mk 4 (p.pow (by decide) (by decide)) (by decide) (Or.inl rfl)⟩
    · exact ⟨Or.inr ⟨by decide,cls.2.2 (by decide)⟩,mk 5 (p.pow (by decide) (by decide)) (by decide) (Or.inr rfl)⟩
  · rintro ⟨bias,d,hd,hzero⟩
    apply phase_suff npos hc hm _ hd hzero
    rcases bias with ⟨rfl,hr⟩|⟨h8,hq⟩
    · rw [hr]; exact ⟨24,by decide,walk_eight⟩
    · have h10 := walk_ten hm.1 hm.2 hq
      rcases hn with rfl|rfl|rfl
      · exact ⟨60,by decide,fun z hz => h10 z (by rw [show 10=5*2 by decide,pow_mul,hz,one_pow])⟩
      · contradiction
      · exact ⟨60,by decide,h10⟩

end Revival
