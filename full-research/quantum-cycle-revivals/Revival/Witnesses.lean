import Revival.Matrix

noncomputable section
open Finset Complex Matrix
open scoped ComplexConjugate
namespace Revival

def diagCoin (r : ℝ) : ℂ := I*(Real.sqrt r : ℝ)
def offCoin (r : ℝ) : ℂ := Real.sqrt (1-r)
def chord (w : ℂ) := 2-(w+w⁻¹)

lemma coin_bias {r : ℝ} (h : 0≤r) : normSq (diagCoin r)=r := by
  simp [diagCoin,Complex.normSq_mul,Complex.normSq_ofReal,← sq,Real.sq_sqrt h]

lemma coin_build {r : ℝ} (h : 0<r) (h' : r<1) :
    coinOK (diagCoin r) (offCoin r) ∧ mixing (diagCoin r) := by
  have ho : normSq (offCoin r)=1-r := by
    simp [offCoin,Complex.normSq_ofReal,← sq,Real.sq_sqrt (sub_nonneg.mpr h'.le)]
  exact ⟨by unfold coinOK; rw [coin_bias h.le,ho]; ring,
    by unfold mixing; rw [coin_bias h.le]; exact ⟨h,h'⟩⟩

lemma trace_square {r : ℝ} (h : 0≤r) (z : ℂ) (hz : z≠0) :
    (block (diagCoin r) (offCoin r) z).trace^2 = (r:ℂ)*chord (z^2) := by
  have hs : ((Real.sqrt r : ℝ):ℂ)^2=(r:ℂ) := by exact_mod_cast Real.sq_sqrt h
  rw [block_trace]
  simp only [diagCoin,map_mul,Complex.conj_I,Complex.conj_ofReal]
  calc
    _ = (I^2)*((Real.sqrt r:ℝ):ℂ)^2*(z-z⁻¹)^2 := by ring
    _ = _ := by rw [Complex.I_sq,hs]; unfold chord; field_simp; ring

private lemma geometric_zero (w : ℂ) (k : ℕ) (h : w^k=1) (hn : w≠1) :
    ∑ j ∈ range k, w^j=0 := by
  have e := geom_sum_mul w k
  rw [h,sub_self] at e
  exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hn)

lemma chord_three {w : ℂ} (h : w^3=1) : chord w=0 ∨ chord w=3 := by
  by_cases ho : w=1
  · norm_num [chord,ho]
  · right
    have hw : w≠0 := by rintro rfl; norm_num at h
    have hg := geometric_zero w 3 h ho
    norm_num [Finset.sum_range_succ] at hg
    unfold chord; field_simp; linear_combination -hg

lemma chord_four {w : ℂ} (h : w^4=1) : chord w=0 ∨ chord w=2 ∨ chord w=4 := by
  have hw : w≠0 := by rintro rfl; norm_num at h
  have e : (w-1)*(w+1)*(w^2+1)=0 := by linear_combination h
  rcases mul_eq_zero.mp e with e|e
  · rcases mul_eq_zero.mp e with e|e
    · rw [sub_eq_zero.mp e]; norm_num [chord]
    · have he : w= -1 := by linear_combination e
      rw [he]; norm_num [chord]
  · right; left
    unfold chord; field_simp; linear_combination e

lemma chord_five {w : ℂ} (h : w^5=1) : chord w=0 ∨ (chord w)^2-5*chord w+5=0 := by
  by_cases ho : w=1
  · norm_num [chord,ho]
  · right
    have hw : w≠0 := by rintro rfl; norm_num at h
    have hg := geometric_zero w 5 h ho
    norm_num [Finset.sum_range_succ] at hg
    unfold chord; field_simp; linear_combination hg + h

lemma power_multiple {M : Mat} {d n : ℕ} (h : M^d=1) (hd : d∣n) : M^n=1 := by
  obtain ⟨k,rfl⟩ := hd; rw [pow_mul,h,one_pow]

lemma tors4 {M : Mat} (hd : M.det=1) (h : M.trace^2=0) : M^4=1 := by
  apply period_from_sine M hd 1
  simp [sine,pow_eq_zero h]

lemma tors6 {M : Mat} (hd : M.det=1) (h : M.trace^2=1) : M^6=1 := by
  apply period_from_sine M hd 2
  simp [sine]; linear_combination h

lemma tors8 {M : Mat} (hd : M.det=1) (h : M.trace^2=2) : M^8=1 := by
  apply period_from_sine M hd 3
  simp [sine]; linear_combination M.trace*h

lemma tors10 {M : Mat} (hd : M.det=1) (h : M.trace^4-3*M.trace^2+1=0) : M^10=1 := by
  apply period_from_sine M hd 4
  simp [sine]; linear_combination h

theorem walk_six : ∀ z : ℂ, z^6=1 → (block (diagCoin (1/3)) (offCoin (1/3)) z)^12=1 := by
  intro z hz
  have hne := tors_ne_zero (show Tors z from ⟨6,by decide,hz⟩)
  have hd := block_det (coin_build (by norm_num : 0 < (1/3:ℝ)) (by norm_num)).1 hne
  have he := trace_square (by norm_num : 0 ≤ (1/3:ℝ)) z hne
  rcases chord_three (w:=z^2) (by rw [← pow_mul]; exact hz) with h|h
  · exact power_multiple (tors4 hd (by rw [he,h,mul_zero])) (by decide)
  · exact power_multiple (tors6 hd (by rw [he,h]; norm_num)) (by decide)

theorem walk_eight : ∀ z : ℂ, z^8=1 → (block (diagCoin (1/2)) (offCoin (1/2)) z)^24=1 := by
  intro z hz
  have hne := tors_ne_zero (show Tors z from ⟨8,by decide,hz⟩)
  have hd := block_det (coin_build (by norm_num : 0 < (1/2:ℝ)) (by norm_num)).1 hne
  have he := trace_square (by norm_num : 0 ≤ (1/2:ℝ)) z hne
  rcases chord_four (w:=z^2) (by rw [← pow_mul]; exact hz) with h|h|h
  · exact power_multiple (tors4 hd (by rw [he,h,mul_zero])) (by decide)
  · exact power_multiple (tors6 hd (by rw [he,h]; norm_num)) (by decide)
  · exact power_multiple (tors8 hd (by rw [he,h]; norm_num)) (by decide)

theorem walk_ten {r : ℝ} (hr : 0<r) (hu : r<1) (hq : 5*r*(1-r)=1) :
    ∀ z : ℂ, z^10=1 → (block (diagCoin r) (offCoin r) z)^60=1 := by
  intro z hz
  have hne := tors_ne_zero (show Tors z from ⟨10,by decide,hz⟩)
  have hd := block_det (coin_build hr hu).1 hne
  have he := trace_square hr.le z hne
  have hqr : 5*(r:ℂ)*(1-r)=1 := by exact_mod_cast hq
  rcases chord_five (w:=z^2) (by rw [← pow_mul]; exact hz) with h|h
  · exact power_multiple (tors4 hd (by rw [he,h,mul_zero])) (by decide)
  · let X := chord (z^2)
    change X^2-5*X+5=0 at h
    have hh : ((r:ℂ)*X-1)*((r:ℂ)*X-(5*r-1))=0 := by
      linear_combination (r:ℂ)^2*h + hqr
    rcases mul_eq_zero.mp hh with hl|hl
    · exact power_multiple (tors6 hd (he.trans (sub_eq_zero.mp hl))) (by decide)
    · apply power_multiple (tors10 hd ?_) (by decide)
      rw [show (block (diagCoin r) (offCoin r) z).trace^4 =
        ((block (diagCoin r) (offCoin r) z).trace^2)^2 by ring, he]
      change ((r:ℂ)*X)^2-3*((r:ℂ)*X)+1=0
      rw [sub_eq_zero.mp hl]
      linear_combination -5*hqr

lemma admits_divisor {d n : ℕ} (h : Admits n) (hd : d∣n) : Admits d := by
  obtain ⟨a,u,hok,hm,T,hT,hp⟩ := h
  refine ⟨a,u,hok,hm,T,hT,?_⟩
  intro z hz
  obtain ⟨k,rfl⟩ := hd
  exact hp z (by rw [pow_mul,hz,one_pow])

theorem six_admits : Admits 6 :=
  ⟨_,_,(coin_build (by norm_num : 0<(1/3:ℝ)) (by norm_num)).1,
    (coin_build (by norm_num : 0<(1/3:ℝ)) (by norm_num)).2,12,by decide,walk_six⟩

theorem eight_admits : Admits 8 :=
  ⟨_,_,(coin_build (by norm_num : 0<(1/2:ℝ)) (by norm_num)).1,
    (coin_build (by norm_num : 0<(1/2:ℝ)) (by norm_num)).2,24,by decide,walk_eight⟩

theorem ten_admits : Admits 10 := by
  let r : ℝ := (5-Real.sqrt 5)/10
  have hs := Real.sq_sqrt (by norm_num : 0 ≤ (5:ℝ))
  have hn := Real.sqrt_nonneg 5
  have hr : 0<r := by dsimp [r]; nlinarith
  have hu : r<1 := by dsimp [r]; linarith
  have hq : 5*r*(1-r)=1 := by dsimp [r]; nlinarith
  exact ⟨_,_,(coin_build hr hu).1,(coin_build hr hu).2,60,by decide,walk_ten hr hu hq⟩

end Revival
