import Std

/-!
The integer orbit of a two-piece bijection, and its lift by reversible maps
on a fibre. An arithmetic progression is allowed to have step zero.
-/

namespace PiecewiseReturns

abbrev Point := Int × Int

def reflect (p : Point) : Point := if p.1 = 0 then (0, -p.2) else p
def shear (p : Point) : Point := (p.1 + p.2, p.2 + 1)
def step (p : Point) : Point := shear (reflect p)
def back (p : Point) : Point := reflect (p.1 - (p.2 - 1), p.2 - 1)

theorem reflect_twice (p : Point) : reflect (reflect p) = p := by
  obtain ⟨x, y⟩ := p
  by_cases h : x = 0
  · subst x
    simp [reflect]
  · simp [reflect, h]

theorem back_step (p : Point) : back (step p) = p := by
  simp [step, shear, back, reflect_twice, Int.add_sub_cancel]
  exact reflect_twice p

theorem step_back (p : Point) : step (back p) = p := by
  simp [step, shear, back, reflect_twice, Int.sub_add_cancel]

def orbit : Nat → Point
  | 0 => (0, 0)
  | n+1 => step (orbit n)

def hit (n : Nat) : Prop := (orbit n).1 = 0

theorem square_next (k : Nat) : (k+1)*(k+1) = k*k+(2*k+1) := by
  rw [Nat.succ_mul, Nat.mul_succ]
  omega

/-- The signed distance to the line is doubled to avoid division. -/
theorem block (k : Nat) (h : orbit (k*k) = (0, ↑k)) (j : Nat)
    (hj : 0 < j) (hj' : j ≤ 2*k+1) :
    2 * (orbit (k*k+j)).1 = -↑(j*(2*k+1-j)) ∧
    (orbit (k*k+j)).2 = ↑j - (k : Int) := by
  induction j with
  | zero => omega
  | succ j ih =>
    cases j with
    | zero =>
      rw [orbit, Nat.add_zero, h]
      simp [step, shear, reflect]
      omega
    | succ i =>
      obtain ⟨hx,hy⟩ := ih (by omega) (by omega)
      have hx' : (orbit (k*k+(i+1))).1 ≠ 0 := by
        have := Nat.mul_pos (show 0 < i+1 by omega)
          (show 0 < 2*k+1-(i+1) by omega)
        omega
      have hp : (i+1)*(2*k+1-(i+1)) =
          (i+1)*(2*k+1-(i+1+1)) + (i+1) := by
        rw [← Nat.mul_succ]
        congr 1
        omega
      rw [Nat.add_succ, orbit]
      change 2 * (step (orbit (k*k+(i+1)))).1 = _ ∧
        (step (orbit (k*k+(i+1)))).2 = _
      unfold step shear reflect
      rw [if_neg hx', Nat.succ_mul (i+1)]
      rw [hp] at hx
      simp only
      omega

theorem orbit_square (k : Nat) : orbit (k*k) = (0, ↑k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [square_next]
    obtain ⟨hx,hy⟩ := block k ih (2*k+1) (by omega) (by omega)
    rw [Nat.sub_self, Nat.mul_zero] at hx
    apply Prod.ext <;> simp only <;> omega

theorem hit_square (k : Nat) : hit (k*k) := by
  simp [hit, orbit_square]

theorem miss_inside (k j : Nat) (hj : 0 < j) (hj' : j ≤ 2*k) :
    ¬ hit (k*k+j) := by
  have hx := (block k (orbit_square k) j hj (by omega)).1
  have := Nat.mul_pos hj (show 0 < 2*k+1-j by omega)
  unfold hit
  omega

theorem square_interval (n : Nat) : ∃ k : Nat, k*k ≤ n ∧ n < (k+1)*(k+1) := by
  induction n with
  | zero => exact ⟨0, by decide, by decide⟩
  | succ n ih =>
    obtain ⟨k,h,h'⟩ := ih
    by_cases e : n+1 = (k+1)*(k+1)
    · exact ⟨k+1, Nat.le_of_eq e.symm, by rw [square_next (k+1)]; omega⟩
    · exact ⟨k, by omega, by omega⟩

theorem hit_iff_square (n : Nat) : hit n ↔ ∃ k : Nat, n = k*k := by
  constructor
  · intro h
    obtain ⟨k,hk,hk'⟩ := square_interval n
    by_cases e : n = k*k
    · exact ⟨k,e⟩
    rw [square_next] at hk'
    have hn := miss_inside k (n-k*k) (by omega) (by omega)
    rw [Nat.add_sub_of_le hk] at hn
    contradiction
  · rintro ⟨k,rfl⟩
    exact hit_square k

def covers (l : List (Nat × Nat)) (n : Nat) : Prop :=
  ∃ p ∈ l, ∃ j : Nat, n = p.1 + p.2*j

def finiteAP (s : Nat → Prop) : Prop :=
  ∃ l : List (Nat × Nat), ∀ n, s n ↔ covers l n

theorem start_bound (l : List (Nat × Nat)) (p : Nat × Nat) (hp : p ∈ l) :
    p.1 ≤ (l.map Prod.fst).sum := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hp with e|h
    · subst p
      omega
    · have := ih h
      omega

theorem no_progression (a d : Nat) (h : ∀ j, hit (a + d*j)) : d = 0 := by
  apply Classical.byContradiction
  intro hp
  obtain ⟨k,hk⟩ := (hit_iff_square _).mp (h (d*d))
  have hd : d*d ≤ d*(d*d) := by
    have t := Nat.mul_le_mul_right (d*d) (show 1 ≤ d by omega)
    simpa using t
  have hdk : d ≤ k := by
    apply Classical.byContradiction
    intro hlt
    have t := Nat.mul_lt_mul_of_pos_right (show k < d by omega) (show 0 < d by omega)
    have t' := Nat.mul_le_mul_left k (show k ≤ d by omega)
    omega
  have h' := h (d*d+1)
  rw [Nat.mul_succ, ← Nat.add_assoc, hk] at h'
  exact miss_inside k d (by omega) (by omega) h'

theorem squares_not_finiteAP : ¬ finiteAP hit := by
  rintro ⟨l, hl⟩
  let m := (l.map Prod.fst).sum
  obtain ⟨p,hp,j,hj⟩ := (hl _).mp (hit_square (m+1))
  have hd := no_progression p.1 p.2 (fun i => (hl _).mpr ⟨p,hp,i,rfl⟩)
  rw [hd, Nat.zero_mul, Nat.add_zero, square_next] at hj
  have t : p.1 ≤ m := start_bound l p hp
  omega

/-- An invertible family of fibre maps parametrised by the integer y. -/
structure Fibre (α : Type) where
  zero : α
  one : α
  ne : one ≠ zero
  flip : α → α
  flip_zero : flip zero = one
  flip_one : flip one = zero
  act : Int → α → α
  act_zero : ∀ t, act t zero = zero
  center : ∀ z, act 0 z = z
  cancel : ∀ t z, act t (act (-t) z) = z

namespace Fibre
variable {α : Type} (u : Fibre α)

/-- Apply in order the maps starting with parameter t, for j steps. -/
def run (t : Int) (z : α) : Nat → α
  | 0 => z
  | j+1 => u.act (t + ↑j) (run t z j)

theorem run_first (t : Int) (z : α) (j : Nat) :
    u.run t z (j+1) = u.run (t+1) (u.act t z) j := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    rw [run, ih]
    conv => rhs; rw [run]
    congr 1
    omega

theorem full_run (k : Nat) (z : α) : u.run (-(k : Int)) z (2*k+1) = z := by
  induction k generalizing z with
  | zero => simp [run, u.center]
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2*k+1+1+1 by omega, run, run_first]
    rw [show -(↑(k+1) : Int) + 1 = -↑k by omega, ih]
    rw [show -(↑(k+1) : Int) + ↑(2*k+1+1) = ↑(k+1) by omega]
    exact u.cancel _ _

theorem act_eq_zero (t : Int) (z : α) : u.act t z = u.zero ↔ z = u.zero := by
  constructor
  · intro h
    have := u.cancel (-t) z
    rw [Int.neg_neg, h, u.act_zero] at this
    exact this.symm
  · rintro rfl
    exact u.act_zero t

theorem run_eq_zero (t : Int) (z : α) (j : Nat) : u.run t z j = u.zero ↔ z = u.zero := by
  induction j with
  | zero => rfl
  | succ j ih => rw [run, u.act_eq_zero, ih]

/-- The actual fibre recurrence above the integer orbit. -/
def coordinate : Nat → α
  | 0 => u.zero
  | n+1 =>
    if (orbit n).1 = 0 then
      u.act (-(orbit n).2) (u.flip (coordinate n))
    else
      u.act (orbit n).2 (coordinate n)

theorem coordinate_block (k j : Nat) (hj : 0 < j) (hj' : j ≤ 2*k+1) :
    u.coordinate (k*k+j) = u.run (-(k : Int)) (u.flip (u.coordinate (k*k))) j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [Nat.add_succ, coordinate]
    cases j with
    | zero =>
      rw [Nat.add_zero, orbit_square]
      simp [run]
    | succ i =>
      have hm := miss_inside k (i+1) (by omega) (by omega)
      unfold hit at hm
      rw [if_neg hm, (block k (orbit_square k) (i+1) (by omega) (by omega)).2,
          ih (by omega) (by omega), run]
      congr 1
      omega

theorem coordinate_next (k : Nat) :
    u.coordinate ((k+1)*(k+1)) = u.flip (u.coordinate (k*k)) := by
  rw [square_next, u.coordinate_block k (2*k+1) (by omega) (by omega), u.full_run]

theorem coordinate_even (m : Nat) : u.coordinate ((2*m)*(2*m)) = u.zero := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [show 2*(m+1) = 2*m+1+1 by omega, u.coordinate_next,
        u.coordinate_next, ih, u.flip_zero, u.flip_one]

theorem zero_block (m j : Nat) (hj : 0 < j) (hj' : j ≤ 2*(2*m+1)+1) :
    u.coordinate ((2*m+1)*(2*m+1)+j) = u.zero := by
  rw [u.coordinate_block _ _ hj hj', u.coordinate_next, u.coordinate_even,
      u.flip_zero, u.flip_one, u.run_eq_zero]

theorem nonzero_block (m j : Nat) (hj : 0 < j) (hj' : j ≤ 2*(2*m)+1) :
    u.coordinate ((2*m)*(2*m)+j) ≠ u.zero := by
  rw [u.coordinate_block _ _ hj hj', u.coordinate_even, u.flip_zero]
  exact fun h => u.ne ((u.run_eq_zero _ _ _).mp h)

/-- Each sufficiently late interval of length d meets a progression of step d. -/
theorem progression_window (a d n : Nat) (hd : 0 < d) (hn : a ≤ n) :
    ∃ j : Nat, n < a+d*j ∧ a+d*j ≤ n+d := by
  refine ⟨(n-a)/d+1, ?_⟩
  have h := Nat.div_add_mod (n-a) d
  have h' := Nat.mod_lt (n-a) hd
  rw [Nat.mul_succ]
  omega

theorem no_fibre_progression (a d : Nat) (h : ∀ j, u.coordinate (a+d*j) = u.zero) :
    d = 0 := by
  apply Classical.byContradiction
  intro hp
  let m := a+d
  let n := (2*m)*(2*m)
  have hm : a ≤ n := by
    dsimp [n, m]
    have t := Nat.mul_le_mul_left (2*(a+d)) (show 1 ≤ 2*(a+d) by omega)
    rw [Nat.mul_one] at t
    omega
  obtain ⟨j,hj,hj'⟩ := progression_window a d n (by omega) hm
  have t := u.nonzero_block m (a+d*j-n) (by omega) (by dsimp [m]; omega)
  change u.coordinate (n+(a+d*j-n)) ≠ u.zero at t
  rw [Nat.add_sub_of_le (Nat.le_of_lt hj)] at t
  exact t (h j)

/-- After deleting any finitely many contained progressions, the remainder
still contains intervals of arbitrary length, arbitrarily far out. -/
theorem residual_intervals (l : List (Nat × Nat))
    (h : ∀ n, covers l n → u.coordinate n = u.zero) (start len : Nat) :
    ∃ b, start ≤ b ∧ ∀ j, j < len →
      u.coordinate (b+j) = u.zero ∧ ¬ covers l (b+j) := by
  let m := (l.map Prod.fst).sum + start + len
  let n := (2*m+1)*(2*m+1)
  have hn : 2*m+1 ≤ n := by
    have t := Nat.mul_le_mul_left (2*m+1) (show 1 ≤ 2*m+1 by omega)
    rw [Nat.mul_one] at t
    exact t
  refine ⟨n+1, by unfold m at hn; omega, ?_⟩
  intro j hj
  constructor
  · rw [Nat.add_assoc, Nat.add_comm 1 j]
    exact u.zero_block m (j+1) (by omega) (by unfold m; omega)
  · rintro ⟨p,hp,i,hi⟩
    have hd := u.no_fibre_progression p.1 p.2 (fun q => h _ ⟨p,hp,q,rfl⟩)
    rw [hd, Nat.zero_mul, Nat.add_zero] at hi
    have := start_bound l p hp
    unfold m at hn
    omega

end Fibre
end PiecewiseReturns
