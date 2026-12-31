import Revival.Descent
import Revival.Witnesses
import Mathlib.RingTheory.RootsOfUnity.Complex

noncomputable section
open Complex Matrix
open scoped ComplexConjugate
namespace Revival

def lineCount (n : ℕ) := if 2∣n then n/2 else n

theorem physical_bounds {n : ℕ} (hn : 0<n) {a u : ℂ} (hc : coinOK a u)
    (hm : mixing a) (hp : Periodic n a u) :
    lineCount n≤5 ∧ (lineCount n=4 → normSq a=1/2) ∧
      (lineCount n=5 → 5*normSq a*(1-normSq a)=1) := by
  let z : ℂ := exp (2*Real.pi*I/(n:ℂ))
  have p : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hw : IsPrimitiveRoot (z^2) (lineCount n) := by
    by_cases h : 2∣n
    · rw [lineCount,if_pos h]
      exact p.pow hn (by omega)
    · rw [lineCount,if_neg h]
      exact p.pow_of_coprime 2 (Nat.prime_two.coprime_iff_not_dvd.mpr h)
  obtain ⟨T,hT,hper⟩ := hp
  have hz := p.isUnit hn |>.ne_zero
  have sk : Samples (lineCount n) a (conj a) z := by
    refine ⟨hw,?_⟩
    intro j _
    have he : (z^j)^n=1 := by rw [pow_right_comm,p.pow_eq_one,one_pow]
    have tr := matrix_torsion_trace (block_det hc (pow_ne_zero j hz)) hT (hper _ he)
    simpa only [wave,block_trace] using tr
  exact sample_classification sk (Complex.mul_conj a) hm.1 hm.2

theorem cycle_length_iff (n : ℕ) (hn : 2≤n) :
    Admits n ↔ n=2 ∨ n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=8 ∨ n=10 := by
  constructor
  · rintro ⟨a,u,hc,hm,hp⟩
    have h := (physical_bounds (by omega : 0<n) hc hm hp).1
    unfold lineCount at h
    split_ifs at h <;> omega
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
    · exact admits_divisor eight_admits (by decide)
    · exact admits_divisor six_admits (by decide)
    · exact admits_divisor eight_admits (by decide)
    · exact admits_divisor ten_admits (by decide)
    · exact six_admits
    · exact eight_admits
    · exact ten_admits

def Projective (n : ℕ) (a u : ℂ) : Prop :=
  ∃ T : ℕ, 0<T ∧ ∃ g : ℂ, ∀ z : ℂ, z^n=1 → (block a u z)^T = g • (1:Mat)

theorem projective_iff {n : ℕ} {a u : ℂ} (h : coinOK a u) :
    Projective n a u ↔ Periodic n a u := by
  constructor
  · rintro ⟨T,hT,g,hg⟩
    have hd := congrArg Matrix.det (hg 1 (one_pow n))
    rw [Matrix.det_pow,block_det h one_ne_zero,one_pow,Matrix.det_smul,
      Matrix.det_one,mul_one] at hd
    change 1=g^2 at hd
    refine ⟨T*2,by omega,?_⟩
    intro z hz
    rw [pow_mul,hg _ hz,smul_pow,hd.symm,one_pow,one_smul]
  · rintro ⟨T,hT,hp⟩
    exact ⟨T,hT,1,fun z hz => by simpa using hp z hz⟩

/-- Restoring any global phase does not create extra projective revivals. -/
theorem phase_gauge_iff {n : ℕ} {a u g : ℂ} (hg : g≠0) :
    (∃ T : ℕ, 0<T ∧ ∃ c : ℂ, ∀ z : ℂ, z^n=1 →
      (g • block a u z)^T = c • (1:Mat)) ↔ Projective n a u := by
  constructor
  · rintro ⟨T,hT,c,hc⟩
    refine ⟨T,hT,(g^T)⁻¹*c,?_⟩
    intro z hz
    have eq := congrArg (fun M : Mat => (g^T)⁻¹ • M) (hc z hz)
    simpa [smul_pow,smul_smul,pow_ne_zero _ hg] using eq
  · rintro ⟨T,hT,c,hc⟩
    exact ⟨T,hT,g^T*c,fun z hz => by rw [smul_pow,hc z hz,smul_smul]⟩

end Revival
