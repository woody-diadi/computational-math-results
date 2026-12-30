import Layers

/-! Exact count of forced odd cut interfaces, calculated from the physical
grid, not a numerical fit. Heights and widths in the following bounds are
arbitrary under the stated parity and ordering assumptions. -/
namespace RectangleCutCounts
open RectangleMatchings RectangleLayers

def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => tri n+n+1

def pref (a b q : ℕ) : ℕ := (cells a b).countP (leftOf ((q:ℤ)-(a:ℤ)))

private theorem grid_mem {a b} {p : Cell} (h : p∈cells a b) : p.1<a ∧ p.2<b := by
  obtain ⟨r,c⟩ := p
  simpa [cells] using h

private theorem pref_zero (a b : ℕ) : pref a b 0=0 := by
  unfold pref
  apply List.countP_eq_zero.mpr
  intro p hp
  obtain ⟨ha,hb⟩ := grid_mem hp
  simp [leftOf,level]
  omega

private theorem pref_end (a b : ℕ) : pref a b (a+b-1)=a*b := by
  unfold pref
  rw [← cells_length]
  apply List.countP_eq_length.mpr
  intro p hp
  obtain ⟨ha',hb'⟩ := grid_mem hp
  simp only [leftOf,level,decide_eq_true_eq]
  omega

private theorem pref_succ {a b} (ha : 0<a) (hab : a≤b) (q : ℕ) :
    pref a b (q+1) = pref a b q +
    (if q<a-1 then q+1 else if q<b then a else a+b-1-q) := by
  have h := prefix_step a b ((q:ℤ)-(a:ℤ))
  have c := shape (q:=q) ha hab
  rw [layer_size] at c
  unfold pref
  have op : ((q+1:ℕ):ℤ)-(a:ℤ) = (q:ℤ)-(a:ℤ)+1 := by omega
  rw [op,h,c]

theorem left_triangle {a b q} (ha : 0<a) (hab : a≤b) (hq : q≤a-1) :
    pref a b q=tri q := by
  induction q with
  | zero => exact pref_zero _ _
  | succ q ih =>
    rw [pref_succ ha hab,if_pos (by omega),ih (by omega),tri]
    omega

theorem right_triangle {a b q} (ha : 0<a) (hab : a≤b) (hq : q≤a-1) :
    pref a b (a+b-1-q) + tri q=a*b := by
  induction q with
  | zero => simpa [tri] using pref_end a b
  | succ q ih =>
    have h₁ := ih (by omega)
    let k := a+b-1-(q+1)
    have step := pref_succ ha hab k
    have pres : k+1=a+b-1-q := by dsimp [k]; omega
    have high : ¬k<a-1 := by dsimp [k]; omega
    have high' : ¬k<b := by dsimp [k]; omega
    rw [if_neg high,if_neg high',pres] at step
    have e : a+b-1-k=q+1 := by dsimp [k]; omega
    rw [e] at step
    change pref a b k + tri (q+1) = a*b
    rw [tri]; omega

theorem middle {a b u} (ha : 0<a) (hab : a≤b) (hu : u≤b-a+1) :
    pref a b (a-1+u)=tri (a-1)+u*a := by
  induction u with
  | zero => simp [left_triangle ha hab (Nat.le_refl (a-1))]
  | succ u ih =>
    rw [show a-1+(u+1)=(a-1+u)+1 by omega,pref_succ ha hab]
    rw [if_neg (by omega),if_pos (by omega),ih (by omega),Nat.succ_mul]
    omega

def sumR (f : ℕ→ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => sumR f n + f n

private theorem sum_congr (f g : ℕ→ℕ) (n : ℕ) (h : ∀ i<n,f i=g i) :
    sumR f n=sumR g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumR,sumR,ih (by intro i hi; exact h i (by omega)),h n (by omega)]

private theorem sum_split (f : ℕ→ℕ) (m n : ℕ) :
    sumR f (m+n) = sumR f m+sumR (fun j => f (m+j)) n := by
  induction n with
  | zero => simp [sumR]
  | succ n ih =>
    rw [show m+(n+1)=(m+n)+1 by omega,sumR,ih,sumR]
    omega

private theorem rev_sum (f : ℕ→ℕ) (m : ℕ) :
    sumR (fun i=>f (m-1-i)) m=sumR f m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show m+1=1+m by omega,sum_split]
    change 0+f (1+m-1-0)+sumR (fun j=>f (1+m-1-(1+j))) m=sumR f (1+m)
    have same := sum_congr (fun j=>f (1+m-1-(1+j))) (fun j=>f (m-1-j)) m (by
      intro j _; apply congrArg f; omega)
    rw [same,ih,show 1+m=m+1 by omega,sumR]
    simp [Nat.add_comm]

private theorem sum_count (f : ℕ→Bool) (n : ℕ) :
    (List.range n).countP f = sumR (fun i=>if f i then 1 else 0) n := by
  induction n with
  | zero => simp [sumR]
  | succ n ih => simp [List.range_succ,List.countP_append,ih,sumR]

theorem forced_as_sum (a b : ℕ) :
    forcedCuts a b (allCuts a b)=sumR (fun i=>pref a b i%2) (a+b) := by
  unfold forcedCuts allCuts
  rw [List.countP_map,sum_count]
  apply sum_congr
  intro i _
  simp only [Function.comp_apply,decide_eq_true_eq,pref]
  split <;> omega

private theorem tri_even (m : ℕ) : tri (2*m)%2=m%2 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)=(2*m+1)+1 by omega,tri,tri]
    omega

private theorem tri_odd (m : ℕ) : tri (2*m+1)%2=(m+1)%2 := by
  rw [tri]
  have := tri_even m
  omega

private theorem left_even (m : ℕ) : sumR (fun q=>tri q%2) (2*m)=m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1)=(2*m+1)+1 by omega,sumR,sumR,ih,tri_even,tri_odd]
    omega

private theorem left_odd (m : ℕ) : sumR (fun q=>tri q%2) (2*m+1)=m+m%2 := by
  rw [sumR,left_even,tri_even]

private theorem sum_const (c n : ℕ) : sumR (fun _=>c) n=n*c := by
  induction n with
  | zero => simp [sumR]
  | succ n ih => rw [sumR,ih,Nat.succ_mul]

private theorem sum_toggle (e n : ℕ) : sumR (fun i=>(e+i+1)%2) (2*n)=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1)=(2*n+1)+1 by omega,sumR,sumR,ih]
    omega

private theorem split_count {a b} (ha : 0<a) (hab : a≤b) (area : (a*b)%2=0) :
    forcedCuts a b (allCuts a b) = 2*sumR (fun q=> tri q%2) a +
       sumR (fun j=>(tri (a-1)+(j+1)*a)%2) (b-a) := by
  let F := fun i => pref a b i % 2
  have lhs := sum_congr F (fun q=>tri q%2) a (by
    intro q h; dsimp [F]; rw [left_triangle ha hab (by omega)])
  have mid := sum_congr (fun j=>F (a+j)) (fun j=>(tri (a-1)+(j+1)*a)%2) (b-a) (by
    intro j hj
    have h := middle (u:=j+1) ha hab (by omega)
    rw [show a-1+(j+1)=a+j by omega] at h
    dsimp [F]; rw [h])
  have rhs := sum_congr (fun j=>F (b+j)) (fun j=>tri (a-1-j)%2) a (by
    intro j hj
    have h := right_triangle (q:=a-1-j) ha hab (by omega)
    rw [show a+b-1-(a-1-j)=b+j by omega] at h
    dsimp [F]; omega)
  rw [rev_sum (fun q=>tri q%2) a] at rhs
  have part := sum_split F a (b-a)
  rw [show a+(b-a)=b by omega, lhs, mid] at part
  have all := sum_split F b a
  rw [show b+a=a+b by omega,part,rhs] at all
  rw [forced_as_sum]
  change sumR F (a+b) = _
  omega

/-- Closed lower bound on every even-short-side rectangle, derived from actual
cells. Equality for all these boards requires the separate attainability proof. -/
theorem even_short_forced (m b : ℕ) (hm : 0<m) (hb : 2*m≤b) :
    forcedCuts (2*m) b (allCuts (2*m) b) = if m%2=0 then 2*m else b := by
  have area : (2*m*b)%2=0 := by rw [Nat.mul_assoc]; omega
  rw [split_count (by omega) hb area, left_even]
  have tm := tri_even m
  have prev : tri (2*m-1)%2=m%2 := by
    have h : tri (2*m) = tri (2*m-1)+(2*m-1)+1 := by
      have eq : 2*m-1+1=2*m := by omega
      exact (congrArg tri eq).symm
    omega
  have c := sum_congr (fun j=>(tri (2*m-1)+(j+1)*(2*m))%2) (fun _=>m%2) (b-2*m) (by
    intro j _
    have e : (j+1)*(2*m)=2*((j+1)*m) := by ac_rfl
    change (tri (2*m-1)+(j+1)*(2*m))%2=m%2
    rw [e]; omega)
  rw [c,sum_const]
  by_cases even : m%2=0
  · simp [even]
  · have odd : m%2=1 := by omega
    simp only [odd, one_ne_zero, if_false,Nat.mul_one]
    omega

/-- Every case with odd shorter side and even area is 2m+1 by 2m+2s,
s≥1. This proves the manuscript's exact numeric lower bound there. -/
theorem odd_short_forced (m s : ℕ) (hs : 0<s) :
    forcedCuts (2*m+1) (2*m+2*s) (allCuts (2*m+1) (2*m+2*s))=2*m+s+m%2 := by
  have area : ((2*m+1)*(2*m+2*s))%2=0 := by
    have e : (2*m+1)*(2*m+2*s)=2*((2*m+1)*(m+s)) := by
      rw [← Nat.mul_add]; ac_rfl
    rw [e]; omega
  rw [split_count (by omega) (by omega) area, left_odd]
  have d : 2*m+1-1=2*m := by omega
  rw [d]
  have c := sum_congr (fun j=>(tri (2*m)+(j+1)*(2*m+1))%2)
    (fun j=>(m+j+1)%2) (2*m+2*s-(2*m+1)) (by
      intro j _
      have e : (j+1)*(2*m)=2*((j+1)*m) := by ac_rfl
      change (tri (2*m)+(j+1)*(2*m+1))%2=(m+j+1)%2
      rw [Nat.mul_add,Nat.mul_one,e]
      have h := tri_even m
      omega)
  rw [c]
  cases s with
  | zero => omega
  | succ n =>
    rw [show 2*m+2*(n+1)-(2*m+1)=(2*n)+1 by omega,sumR,sum_toggle]
    omega

theorem even_short_grid_lower {m b ts} (hm : 0<m) (hb : 2*m≤b) (h : Perfect (2*m) b ts) :
    (if m%2=0 then 2*m else b) ≤ ts.countP straight := by
  have bound := parity_defect_identity h
  rw [even_short_forced m b hm hb] at bound
  omega

theorem odd_short_grid_lower {m s ts} (hs : 0<s) (h : Perfect (2*m+1) (2*m+2*s) ts) :
    2*m+s+m%2 ≤ ts.countP straight := by
  have bound := parity_defect_identity h
  rw [odd_short_forced m s hs] at bound
  omega

#print axioms even_short_grid_lower
#print axioms odd_short_grid_lower
#print axioms forced_as_sum
#print axioms left_triangle
#print axioms middle
#print axioms right_triangle
end RectangleCutCounts
