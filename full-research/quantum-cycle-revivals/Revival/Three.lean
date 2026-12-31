import Revival.Descent

noncomputable section
open Finset Complex NumberField
namespace Revival

/-- A discriminant estimate for three bounded real roots with zero sum. -/
private lemma triple_envelope (x y z : ℝ) (hs : x+y+z=0)
    (hx : |x|≤2) (hy : |y|≤2) (hz : |z|≤2) :
    let s := x^2+x*y+y^2
    let d := 3-s
    let v := x*y*z
    |v*d| ≤ 5/4 ∧ (|v*d|=1 → 0<d ∧ d<2) := by
  let s := x^2+x*y+y^2
  let d := 3-s
  let v := x*y*z
  change |v*d| ≤ 5/4 ∧ (|v*d|=1 → 0<d ∧ d<2)
  obtain rfl : z= -(x+y) := by linarith
  obtain ⟨xlo,xhi⟩ := abs_le.mp hx
  obtain ⟨ylo,yhi⟩ := abs_le.mp hy
  obtain ⟨zlo,zhi⟩ := abs_le.mp hz
  have sd : s+d=3 := by dsimp [d]; ring
  have sn : 0≤s := by dsimp [s]; nlinarith [sq_nonneg (x+y),sq_nonneg x,sq_nonneg y]
  have cap : |v| ≤ 2*(d+1) := by
    rw [abs_le]
    dsimp [v,d,s]
    constructor
    · nlinarith [mul_nonneg (mul_nonneg (by linarith : 0≤2+x) (by linarith : 0≤2+y))
          (by linarith : 0≤2-(x+y))]
    · nlinarith [mul_nonneg (mul_nonneg (by linarith : 0≤2-x) (by linarith : 0≤2-y))
          (by linarith : 0≤2+(x+y))]
  have disc : 27*v^2 ≤ 4*s^3 := by
    dsimp [v,s]
    nlinarith only [sq_nonneg ((x-y)*(2*x+y)*(x+2*y))]
  have sqbound (hn : 0≤d) {B U : ℝ} (hB : d*s≤B) (hU : s≤U) :
      27*(v*d)^2 ≤ 4*B^2*U := by
    have p := mul_le_mul_of_nonneg_right disc (sq_nonneg d)
    have q := mul_le_mul (pow_le_pow_left₀ (mul_nonneg hn sn) hB 2) hU sn (sq_nonneg B)
    nlinarith only [p,q]
  by_cases hneg : d≤0
  · have small : |v*d| ≤ 1/2 := calc
      _ = |v| * (-d) := by rw [abs_mul,abs_of_nonpos hneg]
      _ ≤ (2*(d+1))*(-d) := mul_le_mul_of_nonneg_right cap (by linarith)
      _ ≤ 1/2 := by nlinarith [sq_nonneg (d+1/2)]
    exact ⟨by linarith,fun h => by linarith⟩
  have dp : 0<d := lt_of_not_ge hneg
  by_cases hbig : 2≤d
  · have ds : d*s≤2 := by nlinarith [mul_nonneg (by linarith : 0≤d-2) (by linarith : 0≤d-1)]
    have p := sqbound dp.le ds (by linarith : s≤1)
    have small : |v*d|<1 := by
      nlinarith only [p,sq_abs (v*d),sq_nonneg (|v*d|-1)]
    exact ⟨by linarith,fun h => by linarith⟩
  refine ⟨?_,fun _ => ⟨dp,lt_of_not_ge hbig⟩⟩
  by_cases hhalf : d≤1/2
  · have top : s≤3 := by linarith
    have p := pow_le_pow_left₀ sn top 3
    have va : |v|≤2 := by nlinarith only [disc,p,sq_abs v,sq_nonneg (|v|-2)]
    rw [abs_mul,abs_of_pos dp]
    exact (mul_le_mul va hhalf dp.le (by norm_num)).trans (by norm_num)
  by_cases hone : d≤1
  · have ds : d*s≤2 := by nlinarith [mul_nonneg (by linarith : 0≤1-d) (by linarith : 0≤2-d)]
    have hh : (1/2:ℝ)<d := lt_of_not_ge hhalf
    have su : s≤(5/2:ℝ) := calc
      s = 3-d := by dsimp [d]; ring
      _ ≤ 3-(1/2:ℝ) := sub_le_sub_left hh.le _
      _ = _ := by norm_num
    have p := sqbound dp.le ds su
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤5/4)).mp
    rw [sq_abs]; linarith only [p]
  · have ds : d*s≤9/4 := by
      rw [show s=3-d by linarith only [sd]]; nlinarith only [sq_nonneg (d-3/2)]
    have hh : 1<d := lt_of_not_ge hone
    have p := sqbound dp.le ds (by linarith only [sd,hh] : s≤2)
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤5/4)).mp
    rw [sq_abs]; linarith only [p]

/-- Classification of zero sums of three torsion traces. The alternatives
are a zero trace, the equilateral case, and the golden-ratio triple. -/
theorem three_trace_field {K : Type*} [Field K] [NumberField K] {x y z : K}
    (hx : TracePair x) (hy : TracePair y) (hz : TracePair z) (hs : x+y+z=0) :
    x*y*z=0 ∨ x^2+x*y+y^2=3 ∨
      (x^2+x*y+y^2=2 ∧ (x*y*z=1 ∨ x*y*z= -1)) := by
  let s := x^2+x*y+y^2
  let d := 3-s
  let v := x*y*z
  let g := v*d
  have trmap (f : K →+* ℂ) {v : K} (ht : TracePair v) : TracePair (f v) := by
    obtain ⟨u,⟨t,ht,hu⟩,rfl⟩ := ht
    exact ⟨f u,⟨t,ht,by simpa using congrArg f hu⟩,by simp⟩
  have emb (f : K →+* ℂ) : ∃ D V : ℝ, f d=(D:ℂ) ∧ f v=(V:ℂ) ∧
      |V*D|≤5/4 ∧ (|V*D|=1 → 0<D ∧ D<2) := by
    obtain ⟨ex,bx⟩ := real_trace (trmap f hx)
    obtain ⟨ey,byy⟩ := real_trace (trmap f hy)
    obtain ⟨ez,bz⟩ := real_trace (trmap f hz)
    have sm := congrArg f hs
    simp only [map_add,map_zero] at sm
    have sr := congrArg Complex.re sm
    simp only [Complex.add_re,Complex.zero_re] at sr
    have bound := triple_envelope _ _ _ sr bx byy bz
    refine ⟨3-((f x).re^2+(f x).re*(f y).re+(f y).re^2),(f x).re*(f y).re*(f z).re,?_,?_,bound⟩
    · simp [d,s,ex,ey]; exact map_natCast f 3
    · simp [v,ex,ey,ez]
  have ix := trace_integral hx
  have iy := trace_integral hy
  have iz := trace_integral hz
  have i3 : IsIntegral ℤ (3:K) := by
    simpa using (isIntegral_algebraMap (R:=ℤ) (A:=K) (x:=(3:ℤ)))
  have di : IsIntegral ℤ d := i3.sub (((ix.pow 2).add (ix.mul iy)).add (iy.pow 2))
  have gi : IsIntegral ℤ g := ((ix.mul iy).mul iz).mul di
  have cut : g*(g-1)*(g+1)=0 := by
    apply small_integer ((gi.mul (gi.sub isIntegral_one)).mul (gi.add isIntegral_one))
    intro f
    obtain ⟨D,V,hD,hV,hb,_⟩ := emb f
    have val : f (g*(g-1)*(g+1))=(((V*D)*(V*D-1)*(V*D+1):ℝ):ℂ) := by simp [g,hD,hV]
    rw [val,Complex.norm_real,Real.norm_eq_abs]; exact cubic_small _ hb
  by_cases gn : g=0
  · rcases mul_eq_zero.mp gn with h|h
    · exact Or.inl h
    · exact Or.inr (Or.inl (sub_eq_zero.mp h).symm)
  have sign : g=1 ∨ g= -1 := by
    rcases mul_eq_zero.mp cut with h|h
    · exact Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left gn))
    · exact Or.inr (by linear_combination h)
  have dz : d-1=0 := by
    apply small_integer (di.sub isIntegral_one)
    intro f
    obtain ⟨D,V,hD,hV,_,hb⟩ := emb f
    have eval : f g=((V*D:ℝ):ℂ) := by simp [g,hD,hV]
    have abs1 : |V*D|=1 := by
      have e : ‖f g‖=1 := by rcases sign with h|h <;> simp [h]
      simpa only [eval, Complex.norm_real, Real.norm_eq_abs] using e
    obtain ⟨lo,hi⟩ := hb abs1
    have eq : f (d-1)=((D-1:ℝ):ℂ) := by simp [hD]
    rw [eq,Complex.norm_real,Real.norm_eq_abs,abs_lt]; constructor <;> linarith
  have d1 := sub_eq_zero.mp dz
  right; right
  constructor
  · change s=2; change 3-s=1 at d1; linear_combination -d1
  · change v=1 ∨ v= -1
    simpa [g,d1] using sign

end Revival
