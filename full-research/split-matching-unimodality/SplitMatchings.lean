import Std

/-!
Maximal matchings of complete split graphs. Lean 4.19.0, standard library.
The public coefficients count lists of actual labelled edges. Set aside
uncovered vertices, then pair the first remaining vertex with its partner.
-/
namespace SplitMatchings

inductive Vertex where
  | left (i : Nat)
  | right (i : Nat)
  deriving DecidableEq, Repr

abbrev Edge := Vertex × Vertex
abbrev Matching := List Edge

/-- Adjacency of distinct vertices in a graph with two homogeneous parts. -/
structure Graph where
  ll : Bool
  lr : Bool
  rr : Bool

def split : Graph := ⟨false, true, true⟩

def Graph.adj (g : Graph) (x y : Vertex) : Prop :=
  x ≠ y ∧ (match x, y with
    | .left _, .left _ => g.ll
    | .right _, .right _ => g.rr
    | _, _ => g.lr) = true

/-- Can the indicated numbers of uncovered labels span no edge? -/
def free (g : Graph) (u v : Nat) : Bool :=
  !(g.ll && decide (2 ≤ u) || g.lr && decide (0 < u) && decide (0 < v)
     || g.rr && decide (2 ≤ v))

/-- All ways to take one labelled element, preserving order in the residue. -/
def picks {α : Type} : List α → List (α × List α)
  | [] => []
  | x :: xs => (x, xs) :: (picks xs).map (fun (y, ys) => (y, x :: ys))

/-- All complements of a subset with exactly u elements. -/
def rests {α : Type} : Nat → List α → List (List α)
  | 0, xs => [xs]
  | _ + 1, [] => []
  | u + 1, x :: xs => rests u xs ++ (rests (u+1) xs).map (x :: ·)

/-- Enumerate perfect pairings with e edges on the surviving actual labels. -/
def pairings (g : Graph) : Nat → List Nat → List Nat → List Matching
  | 0, xs, ys => if xs.isEmpty && ys.isEmpty then [[]] else []
  | _ + 1, [], [] => []
  | e + 1, [], y :: ys =>
    if g.rr then (picks ys).flatMap fun (z, zs) =>
      (pairings g e [] zs).map ((Vertex.right y, Vertex.right z) :: ·)
    else []
  | e + 1, x :: xs, ys =>
    (if g.ll then (picks xs).flatMap fun (z, zs) =>
       (pairings g e zs ys).map ((Vertex.left x, Vertex.left z) :: ·)
     else []) ++
    (if g.lr then (picks ys).flatMap fun (z, zs) =>
       (pairings g e xs zs).map ((Vertex.left x, Vertex.right z) :: ·)
     else [])

/-- Exactly u uncovered left labels and v uncovered right labels. -/
def stratum (g : Graph) (xs ys : List Nat) (e u v : Nat) : List Matching :=
  if free g u v then
    (rests u xs).flatMap fun a => (rests v ys).flatMap fun b => pairings g e a b
  else []

def diagonals {α : Type} (f : Nat → Nat → List α) : Nat → Nat → List α
  | 0, v => f 0 v
  | u+1, v => f (u+1) v ++ diagonals f u (v+1)

/-- Actual edge lists of the maximal matchings with e edges on the labelled graph. -/
def maximalLists (g : Graph) (b c e : Nat) : List Matching :=
  diagonals (stratum g (List.range b) (List.range c) e) (b+c-2*e) 0

def coefficient (g : Graph) (b c e : Nat) : Nat := (maximalLists g b c e).length

def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

def den : Nat → Nat
  | 0 => 1
  | n+1 => (2*(n+1))*den n

def bin : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => bin n k + bin n (k+1)

private theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

private theorem den_pos (n : Nat) : 0 < den n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

private theorem uniform_length {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (h : ∀ x ∈ xs, (f x).length = n) : (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    rw [h x (by simp), ih (fun a ha => h a (by simp [ha]))]
    simp [Nat.add_mul, Nat.add_comm]

private theorem picks_count {α : Type} (xs : List α) : (picks xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [picks, ih]

private theorem picks_size {α : Type} {xs : List α} {p : α × List α}
    (h : p ∈ picks xs) : p.2.length + 1 = xs.length := by
  induction xs generalizing p with
  | nil => simp [picks] at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with h | h
    · simp [h]
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      simpa using ih hq

private theorem rests_count {α : Type} (xs : List α) (u : Nat) :
    (rests u xs).length = bin xs.length u := by
  induction xs generalizing u with
  | nil => cases u <;> rfl
  | cons x xs ih => cases u <;> simp [rests, bin, ih]

private theorem rests_size {α : Type} {xs a : List α} {u : Nat}
    (h : a ∈ rests u xs) : a.length + u = xs.length := by
  induction xs generalizing a u with
  | nil => cases u <;> simp_all [rests]
  | cons x xs ih =>
    cases u with
    | zero => have he : a = x :: xs := by simpa [rests] using h
              simp [he]
    | succ u =>
      rcases List.mem_append.mp h with h | h
      · have := ih h; simp only [List.length_cons]; omega
      · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
        have := ih hl; simp only [List.length_cons]; omega

/-- Number of perfect pairings on a clique of order 2p. -/
def oddProduct : Nat → Nat
  | 0 => 1
  | p+1 => (2*p+1)*oddProduct p

/-- k left vertices must take distinct right partners, then a clique remains. -/
def ways : Nat → Nat → Nat
  | 0, p => oddProduct p
  | k+1, p => (k+1+2*p)*ways k p

private theorem pairings_clique (p : Nat) (ys : List Nat) (hy : ys.length = 2*p) :
    (pairings split p [] ys).length = oddProduct p := by
  induction p generalizing ys with
  | zero =>
    have : ys = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [this, pairings, oddProduct]
  | succ p ih =>
    cases ys with
    | nil => simp at hy; omega
    | cons y ys =>
      simp only [pairings, split, if_true]
      rw [uniform_length _ _ (oddProduct p) (by
        intro q hq
        rw [List.length_map]
        apply ih
        have := picks_size hq
        simp only [List.length_cons] at hy
        omega), picks_count]
      simp only [List.length_cons] at hy
      have : ys.length = 2*p+1 := by omega
      simp [oddProduct, this]

private theorem pairings_split (k p : Nat) (xs ys : List Nat)
    (hx : xs.length = k) (hy : ys.length = k+2*p) :
    (pairings split (k+p) xs ys).length = ways k p := by
  induction k generalizing xs ys with
  | zero =>
    have : xs = [] := List.eq_nil_of_length_eq_zero hx
    simpa [this, ways] using pairings_clique p ys (by omega)
  | succ k ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      rw [show k+1+p=k+p+1 by omega]
      simp only [pairings, split, Bool.false_eq_true, if_false, if_true, List.nil_append]
      rw [uniform_length _ _ (ways k p) (by
        intro q hq
        rw [List.length_map]
        apply ih
        · simpa using hx
        · have := picks_size hq; omega), picks_count, hy]
      rfl

private theorem odd_scaled (p : Nat) : oddProduct p * den p = fac (2*p) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [show 2*(p+1)=2*p+1+1 by omega, fac, fac, oddProduct, den]
    rw [show 2*(p+1)=2*p+1+1 by omega, ← ih]
    ac_rfl

private theorem ways_scaled (k p : Nat) : ways k p * den p = fac (k+2*p) := by
  induction k with
  | zero => simpa [ways] using odd_scaled p
  | succ k ih =>
    rw [ways, Nat.mul_assoc, ih, show k+1+2*p=k+2*p+1 by omega, fac]

private theorem stratum_count {xs ys : List Nat} {e u v k p : Nat}
    (hf : free split u v = true) (hx : xs.length = k+u)
    (hy : ys.length = k+2*p+v) (he : e = k+p) :
    (stratum split xs ys e u v).length = bin xs.length u * bin ys.length v * ways k p := by
  simp only [stratum, hf, if_true]
  rw [uniform_length _ _ (bin ys.length v * ways k p) (by
    intro a ha
    rw [uniform_length _ _ (ways k p) (by
      intro d hd
      rw [he]
      apply pairings_split
      · have := rests_size ha; omega
      · have := rests_size hd; omega), rests_count]), rests_count, Nat.mul_assoc]

private theorem tail_empty (xs ys : List Nat) (e u v : Nat) (h : 2 ≤ v) :
    diagonals (stratum split xs ys e) u v = [] := by
  induction u generalizing v with
  | zero => simp [diagonals, stratum, free, split, h]
  | succ u ih =>
    rw [diagonals, ih (v+1) (by omega)]
    simp [stratum, free, split, h]

private theorem one_slice (xs ys : List Nat) (e : Nat) :
    diagonals (stratum split xs ys e) 1 0 =
    stratum split xs ys e 1 0 ++ stratum split xs ys e 0 1 := rfl

private theorem large_slice (xs ys : List Nat) (e u : Nat) :
    diagonals (stratum split xs ys e) (u+2) 0 = stratum split xs ys e (u+2) 0 := by
  simp only [diagonals, Nat.zero_add]
  rw [tail_empty xs ys e u 2 (by decide)]
  simp [stratum, free, split]

private theorem bin_one (n : Nat) : bin n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [bin, ih, Nat.add_comm]

private theorem ways_pos (k p : Nat) : 0 < ways k p := by
  have h := ways_scaled k p
  have hp := fac_pos (k+2*p)
  by_cases hw : ways k p = 0
  · simp [hw] at h; omega
  · omega

/-- Move two left partners into a newly formed pair of right vertices. -/
private theorem move_two (k p : Nat) :
    ways (k+2) p = (2*(p+1))*ways k (p+1) := by
  apply Nat.mul_right_cancel (den_pos p)
  rw [ways_scaled]
  calc
    fac (k+2+2*p) = fac (k+2*(p+1)) := by congr 1 <;> omega
    _ = ways k (p+1) * den (p+1) := (ways_scaled ..).symm
    _ = ((2*(p+1))*ways k (p+1))*den p := by rw [den]; ac_rfl

def low (a : Nat) := bin (a+5) 5
def middle (a h : Nat) := bin (a+5) 3 * (2*(h+3))
def high (a h : Nat) := ((a+5)+2*(h+1)) * (2*(h+2)) * (2*(h+3))

/-- The last three attainable edge sizes, with one common positive factor. -/
theorem top_three (a h : Nat) :
    let b := a+5
    let c := a+2*h+6
    let k := a+h+3
    let F := ways a (h+3)
    coefficient split b c k = low a * F ∧
    coefficient split b c (k+1) = middle a h * F ∧
    coefficient split b c (k+2) = high a h * F := by
  dsimp only
  let x := List.range (a+5)
  let y := List.range (a+2*h+6)
  have hx : x.length = a+5 := List.length_range
  have hy : y.length = a+2*h+6 := List.length_range
  have five := stratum_count (xs:=x) (ys:=y) (u:=5) (v:=0) (k:=a) (p:=h+3)
      (e:=a+h+3) (by decide) (by omega) (by omega) (by omega)
  have three := stratum_count (xs:=x) (ys:=y) (u:=3) (v:=0) (k:=a+2) (p:=h+2)
      (e:=a+h+3+1) (by decide) (by omega) (by omega) (by omega)
  have oneL := stratum_count (xs:=x) (ys:=y) (u:=1) (v:=0) (k:=a+4) (p:=h+1)
      (e:=a+h+3+2) (by decide) (by omega) (by omega) (by omega)
  have oneR := stratum_count (xs:=x) (ys:=y) (u:=0) (v:=1) (k:=a+5) (p:=h)
      (e:=a+h+3+2) (by decide) (by omega) (by omega) (by omega)
  simp only [hx, hy, bin_one, show ∀ n, bin n 0 = 1 from fun n => by cases n <;> rfl,
    Nat.mul_one, Nat.one_mul] at five three oneL oneR
  change (diagonals (stratum split x y _) _ _).length = _ ∧
         (diagonals (stratum split x y _) _ _).length = _ ∧
         (diagonals (stratum split x y _) _ _).length = _
  rw [show a+5+(a+2*h+6)-2*(a+h+3)=5 by omega,
      show a+5+(a+2*h+6)-2*(a+h+3+1)=3 by omega,
      show a+5+(a+2*h+6)-2*(a+h+3+2)=1 by omega]
  rw [large_slice x y _ 3, large_slice x y _ 1, one_slice, List.length_append,
    five, three, oneL, oneR]
  have liftR : (a+2*h+6)*ways (a+5) h = ways (a+6) h := by
    rw [ways]; congr 1 <;> omega
  rw [liftR, move_two (a+4) h, move_two (a+2) (h+1), move_two a (h+2)]
  refine ⟨rfl, ?_, ?_⟩
  · unfold middle; ac_rfl
  · unfold high
    rw [Nat.add_mul]
    simp only [Nat.add_mul]
    ac_rfl

def Unimodal (f : Nat → Nat) : Prop :=
  ∃ m, (∀ i, i < m → f i ≤ f (i+1)) ∧ (∀ i, m ≤ i → f (i+1) ≤ f i)

private theorem valley_obstruction {f : Nat → Nat} {k : Nat}
    (h₁ : f (k+1) < f k) (h₂ : f (k+1) < f (k+2)) : ¬ Unimodal f := by
  rintro ⟨m, hL, hR⟩
  by_cases hk : k < m
  · have := hL k hk; omega
  · have hr : f (k+2) ≤ f (k+1) := hR (k+1) (by omega)
    omega

/-- A 289-vertex witness to the Došlić–Zubac question. -/
theorem witness_289 :
    ∃ F > 0, coefficient split 62 227 142 = 6471002 * F ∧
      coefficient split 62 227 143 = 6429400 * F ∧
      coefficient split 62 227 144 = 6511680 * F := by
  obtain ⟨lo,mi,hi⟩ := top_three 57 82
  refine ⟨ways 57 85, ways_pos .., ?_, ?_, ?_⟩
  · rw [lo, show low 57 = 6471002 by decide]
  · rw [mi, show middle 57 82 = 6429400 by decide]
  · rw [hi, show high 57 82 = 6511680 by decide]

theorem doslic_zubac_counterexample : ¬ Unimodal (coefficient split 62 227) := by
  obtain ⟨F,hF,h₁,h₂,h₃⟩ := witness_289
  apply valley_obstruction (k:=142)
  · rw [h₂, h₁]; exact Nat.mul_lt_mul_of_pos_right (by decide) hF
  · rw [h₂, h₃]; exact Nat.mul_lt_mul_of_pos_right (by decide) hF

private theorem bin_large (n k : Nat) (h : n < k) : bin n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
            | zero => omega
            | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [bin, ih k (by omega), ih (k+1) (by omega)]

private theorem bin_self (n : Nat) : bin n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bin, ih, bin_large n (n+1) (by omega)]

def rising (a : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => (a+k+1)*rising a k

private theorem rising_shift (a k : Nat) : rising a (k+1) = (a+1)*rising (a+1) k := by
  induction k with
  | zero => simp [rising]
  | succ k ih =>
    rw [rising, ih, show rising (a+1) (k+1) = (a+1+k+1)*rising (a+1) k by rfl,
        show a+(k+1)+1=a+1+k+1 by omega]
    ac_rfl

private theorem bin_scaled (a k : Nat) : bin (a+k) k * fac k = rising a k := by
  induction a generalizing k with
  | zero =>
    simp only [Nat.zero_add, bin_self, Nat.one_mul]
    induction k with
    | zero => rfl
    | succ k ih => simp [fac, rising, ih]
  | succ a ih =>
    induction k with
    | zero => rfl
    | succ k hk =>
      rw [show a+1+(k+1)=(a+1+k)+1 by omega, bin, Nat.add_mul]
      have second : bin (a+1+k) (k+1)*fac (k+1) = (a+1)*rising (a+1) k := by
        rw [show a+1+k=a+(k+1) by omega, ih, rising_shift]
      rw [second, fac, Nat.mul_left_comm (bin (a+1+k) k) (k+1), hk,
        ← Nat.add_mul, show rising (a+1) (k+1) = (a+1+k+1)*rising (a+1) k by rfl]
      congr 1 <;> omega

private theorem bin_three (a : Nat) :
    bin (a+5) 3 * 6 = (a+5)*(a+4)*(a+3) := by
  have h := bin_scaled (a+2) 3
  change bin (a+5) 3 * 6 = (a+5)*((a+4)*((a+3)*1)) at h
  rw [h, Nat.mul_one, Nat.mul_assoc]

private theorem bin_ratio (a : Nat) :
    bin (a+5) 5 * 20 = bin (a+5) 3 * ((a+1)*(a+2)) := by
  apply Nat.mul_right_cancel (m:=6) (by decide)
  have h := bin_scaled a 5
  change bin (a+5) 5 * 120 = (a+5)*((a+4)*((a+3)*((a+2)*((a+1)*1)))) at h
  rw [Nat.mul_assoc, show 20*6=120 by decide, h, Nat.mul_one,
    Nat.mul_right_comm _ _ 6, bin_three]
  ac_rfl

private theorem bin_three_pos (a : Nat) : 0 < bin (a+5) 3 := by
  have id := bin_three a
  have hp : 0 < (a+5)*(a+4)*(a+3) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  omega

private theorem amplify_weights (R t a h : Nat)
    (ht : t = 200*(R+1)) (ha : a = t^3) (hh : h = t^5) :
    R * middle a h < low a ∧ R * middle a h < high a h := by
  have ht5 : 5 ≤ t := by omega
  have htpos : 0 < t := by omega
  have hap : 0 < a := ha ▸ Nat.pow_pos htpos
  have hhp : 0 < h := hh ▸ Nat.pow_pos htpos
  have ha5 : 5 ≤ a := by
    rw [ha]; exact Nat.le_trans (by decide : 5 ≤ 5^3) (Nat.pow_le_pow_left ht5 3)
  have h1 : t*h = a*a := by rw [ha, hh]; simp [Nat.pow_succ]; ac_rfl
  have h2 : t*(a*a*a) = h*h := by rw [ha, hh]; simp [Nat.pow_succ]; ac_rfl
  have gap5 : 40*R*(h+3) < (a+1)*(a+2) := calc
    40*R*(h+3) ≤ (40*R)*(4*h) := Nat.mul_le_mul_left _ (by omega)
    _ = (160*R)*h := by
      rw [show 160=40*4 by decide]; ac_rfl
    _ < t*h := Nat.mul_lt_mul_of_pos_right (by omega) hhp
    _ = a*a := h1
    _ ≤ (a+1)*(a+2) := Nat.mul_le_mul (by omega) (by omega)
  have gap1 : R*bin (a+5) 3 < ((a+5)+2*(h+1))*(2*(h+2)) := by
    have lim : bin (a+5) 3 ≤ (2*a)*(2*a)*(2*a) := calc
      _ ≤ (a+5)*(a+4)*(a+3) := by have := bin_three a; omega
      _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    calc
      R*bin (a+5) 3 ≤ R*((2*a)*(2*a)*(2*a)) := Nat.mul_le_mul_left R lim
      _ = (8*R)*(a*a*a) := by rw [show 8=2*2*2 by decide]; ac_rfl
      _ < t*(a*a*a) := Nat.mul_lt_mul_of_pos_right (by omega)
        (Nat.mul_pos (Nat.mul_pos hap hap) hap)
      _ = h*h := h2
      _ ≤ _ := Nat.mul_le_mul (by omega) (by omega)
  constructor
  · apply Nat.lt_of_mul_lt_mul_right (a:=20)
    unfold low middle
    rw [bin_ratio]
    calc
      R*(bin (a+5) 3*(2*(h+3)))*20 = bin (a+5) 3*(40*R*(h+3)) := by
        rw [show 40=2*20 by decide]; ac_rfl
      _ < _ := Nat.mul_lt_mul_of_pos_left gap5 (bin_three_pos a)
  · unfold middle high
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right gap1 (by omega)

/-- Both neighbours of one positive coefficient dominate it by any prescribed
integer factor. The graphs are complete split graphs, and the right neighbour
has maximum possible edge size. -/
theorem arbitrarily_deep_valleys (R : Nat) :
    ∃ b c k, 0 < coefficient split b c (k+1) ∧
      R*coefficient split b c (k+1) < coefficient split b c k ∧
      R*coefficient split b c (k+1) < coefficient split b c (k+2) ∧
      b+c = 2*(k+2)+1 := by
  let t := 200*(R+1)
  let a := t^3
  let h := t^5
  have hw := amplify_weights R t a h rfl rfl rfl
  obtain ⟨hl,hm,hh⟩ := top_three a h
  refine ⟨a+5, a+2*h+6, a+h+3, ?_⟩
  rw [hl, hm, hh, ← Nat.mul_assoc]
  have hf := ways_pos a (h+3)
  exact ⟨Nat.mul_pos (Nat.mul_pos (bin_three_pos a) (by omega)) hf,
    Nat.mul_lt_mul_of_pos_right hw.1 hf, Nat.mul_lt_mul_of_pos_right hw.2 hf, by omega⟩

/-- Standard simple-graph independence on labelled prefixes of the two parts. -/
def inParts (u v : Nat) : Vertex → Prop
  | .left i => i < u
  | .right i => i < v

theorem free_iff_independent (g : Graph) (u v : Nat) :
    free g u v = true ↔
      ∀ x y, inParts u v x → inParts u v y → ¬ g.adj x y := by
  have test : free g u v = true ↔
      (g.ll = true → u ≤ 1) ∧ (g.lr = true → u = 0 ∨ v = 0) ∧
      (g.rr = true → v ≤ 1) := by
    obtain ⟨l,m,r⟩ := g
    cases l <;> cases m <;> cases r <;> simp [free] <;> omega
  rw [test]
  constructor
  · rintro ⟨hl,hm,hr⟩ x y hx hy ⟨hn, he⟩
    cases x <;> cases y <;> simp_all [inParts] <;> omega
  · intro H
    refine ⟨?_, ?_, ?_⟩
    · intro he
      apply Classical.byContradiction
      intro hu
      exact H (.left 0) (.left 1) (by change 0 < u; omega) (by change 1 < u; omega)
        ⟨by decide,he⟩
    · intro he
      by_cases hu : u=0
      · exact Or.inl hu
      · right
        apply Classical.byContradiction
        intro hv
        exact H (.left 0) (.right 0) (by change 0<u; omega) (by change 0<v; omega)
          ⟨by decide,he⟩
    · intro he
      apply Classical.byContradiction
      intro hv
      exact H (.right 0) (.right 1) (by change 0<v; omega) (by change 1<v; omega)
        ⟨by decide,he⟩

/-! A declarative check on the matching enumerator. A canonical perfect
matching pairs the first remaining label with a neighbour, erases that
neighbour, and covers the remaining labels. -/

private theorem picks_spec {x : Nat} {xs zs : List Nat} (hn : xs.Nodup) :
    (x,zs) ∈ picks xs ↔ x ∈ xs ∧ zs = xs.erase x := by
  induction xs generalizing x zs with
  | nil => simp [picks]
  | cons a xs ih =>
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp hn
    constructor
    · intro hm
      rcases List.mem_cons.mp hm with he | hp
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        simp
      · obtain ⟨⟨z,l⟩,hq,he⟩ := List.mem_map.mp hp
        cases he
        obtain ⟨hz,rfl⟩ := (ih ht).mp hq
        have haz : a ≠ x := fun he => ha (he ▸ hz)
        exact ⟨List.mem_cons_of_mem _ hz,(List.erase_cons_tail (by simpa using haz)).symm⟩
    · rintro ⟨hm,rfl⟩
      by_cases he : x=a
      · subst x; simp [picks]
      · have hx : x ∈ xs := (List.mem_cons.mp hm).resolve_left he
        rw [List.erase_cons_tail (by simpa using Ne.symm he)]
        apply List.mem_cons_of_mem
        exact List.mem_map.mpr ⟨(x,xs.erase x),(ih ht).mpr ⟨hx,rfl⟩,rfl⟩

private theorem rests_spec {α : Type} {a xs : List α} {u : Nat} :
    a ∈ rests u xs ↔ a.Sublist xs ∧ a.length+u=xs.length := by
  constructor
  · intro h
    refine ⟨?_,rests_size h⟩
    induction xs generalizing a u with
    | nil => cases u <;> simp_all [rests]
    | cons x xs ih =>
      cases u with
      | zero => have he : a=x::xs := by simpa [rests] using h
                rw [he]; exact List.Sublist.refl _
      | succ u =>
        rcases List.mem_append.mp h with h | h
        · exact (ih h).cons x
        · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
          exact (ih hl).cons₂ x
  · rintro ⟨hs,hn⟩
    induction hs generalizing u with
    | slnil =>
      have : u=0 := by simpa using hn
      simp [this,rests]
    | cons x hs ih =>
      cases u with
      | zero =>
        have := hs.length_le; simp only [List.length_cons,Nat.add_zero] at hn; omega
      | succ u => exact List.mem_append_left _ (ih (by simp_all +arith))
    | cons₂ x hs ih =>
      cases u with
      | zero =>
        have he := (hs.cons₂ x).eq_of_length (by simpa using hn)
        simp [rests,he]
      | succ u => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih (by simp_all +arith),rfl⟩)

inductive Canonical (g : Graph) : List Nat → List Nat → Matching → Prop
  | empty : Canonical g [] [] []
  | insideLeft {x z xs ys m} : z ∈ xs → g.ll=true →
      Canonical g (xs.erase z) ys m →
      Canonical g (x::xs) ys ((.left x,.left z)::m)
  | crossEdge {x z xs ys m} : z ∈ ys → g.lr=true →
      Canonical g xs (ys.erase z) m →
      Canonical g (x::xs) ys ((.left x,.right z)::m)
  | insideRight {y z ys m} : z ∈ ys → g.rr=true →
      Canonical g [] (ys.erase z) m →
      Canonical g [] (y::ys) ((.right y,.right z)::m)

private theorem branch_spec (on : Bool) (xs : List Nat) (hn : xs.Nodup)
    (edge : Nat → Edge) (rest : List Nat → List Matching) (m : Matching) :
    m ∈ (if on then (picks xs).flatMap (fun (z,zs) => (rest zs).map (edge z :: ·)) else []) ↔
    on=true ∧ ∃ z ∈ xs, ∃ tail ∈ rest (xs.erase z), m=edge z::tail := by
  cases on with
  | false => simp
  | true =>
    simp only [if_true,true_and]
    constructor
    · intro h
      obtain ⟨⟨z,zs⟩,hp,hm⟩ := List.mem_flatMap.mp h
      obtain ⟨hz,rfl⟩ := (picks_spec hn).mp hp
      obtain ⟨tail,ht,he⟩ := List.mem_map.mp hm
      exact ⟨z,hz,tail,ht,he.symm⟩
    · rintro ⟨z,hz,tail,ht,rfl⟩
      exact List.mem_flatMap.mpr ⟨(z,xs.erase z),(picks_spec hn).mpr ⟨hz,rfl⟩,
        List.mem_map.mpr ⟨tail,ht,rfl⟩⟩

theorem pairings_spec {g : Graph} {e : Nat} {xs ys : List Nat} {m : Matching}
    (hx : xs.Nodup) (hy : ys.Nodup) :
    m ∈ pairings g e xs ys ↔ m.length=e ∧ Canonical g xs ys m := by
  constructor
  · intro h
    induction e generalizing xs ys m with
    | zero =>
      cases xs <;> cases ys <;> simp [pairings] at h
      subst m; exact ⟨rfl,.empty⟩
    | succ e ih =>
      cases xs with
      | nil =>
        cases ys with
        | nil => simp [pairings] at h
        | cons y ys =>
          have hn := (List.nodup_cons.mp hy).2
          obtain ⟨he,z,hz,tail,ht,rfl⟩ := (branch_spec g.rr ys hn
            (fun z => (.right y,.right z)) (pairings g e []) m).mp h
          obtain ⟨hlen,hm⟩ := ih hx (List.Nodup.sublist List.erase_sublist hn) ht
          exact ⟨by simp [hlen],.insideRight hz he hm⟩
      | cons x xs =>
        have hn := (List.nodup_cons.mp hx).2
        rcases List.mem_append.mp h with h | h
        · obtain ⟨he,z,hz,tail,ht,rfl⟩ := (branch_spec g.ll xs hn
            (fun z => (.left x,.left z)) (fun zs => pairings g e zs ys) m).mp h
          obtain ⟨hlen,hm⟩ := ih (List.Nodup.sublist List.erase_sublist hn) hy ht
          exact ⟨by simp [hlen],.insideLeft hz he hm⟩
        · obtain ⟨he,z,hz,tail,ht,rfl⟩ := (branch_spec g.lr ys hy
            (fun z => (.left x,.right z)) (pairings g e xs) m).mp h
          obtain ⟨hlen,hm⟩ := ih hn (List.Nodup.sublist List.erase_sublist hy) ht
          exact ⟨by simp [hlen],.crossEdge hz he hm⟩
  · rintro ⟨rfl,h⟩
    induction h with
    | empty => simp [pairings]
    | @insideLeft x z xs ys m hz he _ ih =>
      have hn := (List.nodup_cons.mp hx).2
      apply List.mem_append_left
      apply (branch_spec g.ll xs hn (fun i => (.left x,.left i))
        (fun zs => pairings g m.length zs ys) _).mpr
      exact ⟨he,_,hz,_,ih (List.Nodup.sublist List.erase_sublist hn) hy,rfl⟩
    | @crossEdge x z xs ys m hz he _ ih =>
      have hn := (List.nodup_cons.mp hx).2
      apply List.mem_append_right
      apply (branch_spec g.lr ys hy (fun i => (.left x,.right i))
        (pairings g m.length xs) _).mpr
      exact ⟨he,_,hz,_,ih hn (List.Nodup.sublist List.erase_sublist hy),rfl⟩
    | @insideRight y z ys m hz he _ ih =>
      have hn := (List.nodup_cons.mp hy).2
      apply (branch_spec g.rr ys hn (fun i => (.right y,.right i))
        (pairings g m.length []) _).mpr
      exact ⟨he,_,hz,_,ih hx (List.Nodup.sublist List.erase_sublist hn),rfl⟩

private theorem diag_spec {α : Type} {f : Nat → Nat → List α} {m : α} (u v : Nat) :
    m ∈ diagonals f u v ↔ ∃ i j, i+j=u+v ∧ v≤j ∧ m∈f i j := by
  induction u generalizing v with
  | zero =>
    simp only [diagonals,Nat.zero_add]
    constructor
    · intro h; exact ⟨0,v,by omega,by omega,h⟩
    · rintro ⟨i,j,ha,hb,hm⟩
      obtain rfl : i=0 := by omega
      obtain rfl : j=v := by omega
      exact hm
  | succ u ih =>
    rw [diagonals,List.mem_append,ih]
    constructor
    · rintro (h | ⟨i,j,ha,hb,hm⟩)
      · exact ⟨u+1,v,rfl,by omega,h⟩
      · exact ⟨i,j,by omega,by omega,hm⟩
    · rintro ⟨i,j,ha,hb,hm⟩
      by_cases h : j=v
      · subst j; obtain rfl : i=u+1 := by omega
        exact Or.inl hm
      · exact Or.inr ⟨i,j,by omega,by omega,hm⟩

private theorem canonical_size {g xs ys m} (h : Canonical g xs ys m) :
    xs.length + ys.length = 2*m.length := by
  induction h with
  | empty => rfl
  | insideLeft hz he _ ih | crossEdge hz he _ ih | insideRight hz he _ ih =>
    have hpos := List.length_pos_of_mem hz
    rw [List.length_erase_of_mem hz] at ih
    simp only [List.length_cons,List.length_nil,Nat.zero_add] at *; omega

private theorem stratum_spec {g xs ys e u v m} (hx : xs.Nodup) (hy : ys.Nodup) :
    m ∈ stratum g xs ys e u v ↔ free g u v = true ∧ m.length=e ∧
    ∃ a b, a.Sublist xs ∧ b.Sublist ys ∧ a.length+u=xs.length ∧
      b.length+v=ys.length ∧ Canonical g a b m := by
  by_cases hf : free g u v = true
  · simp only [stratum,hf,if_true,true_and,List.mem_flatMap]
    constructor
    · rintro ⟨a,ha,b,hb,hm⟩
      obtain ⟨h₁,h₂⟩ := rests_spec.mp ha
      obtain ⟨h₃,h₄⟩ := rests_spec.mp hb
      obtain ⟨h₅,h₆⟩ := (pairings_spec (hx.sublist h₁) (hy.sublist h₃)).mp hm
      exact ⟨h₅,a,b,h₁,h₃,h₂,h₄,h₆⟩
    · rintro ⟨hm,a,b,h₁,h₂,h₃,h₄,h₅⟩
      exact ⟨a,rests_spec.mpr ⟨h₁,h₃⟩,b,rests_spec.mpr ⟨h₂,h₄⟩,
        (pairings_spec (hx.sublist h₁) (hy.sublist h₂)).mpr ⟨hm,h₅⟩⟩
  · simp [stratum,hf]

/-- Edge-list membership has an independent specification in terms of the
surviving sublists, perfect matchings on them and independence of the omitted
vertices. Its last test is graph-theoretic by free_iff_independent. -/
theorem maximalLists_spec (g : Graph) (b c e : Nat) (m : Matching) :
    m ∈ maximalLists g b c e ↔ m.length=e ∧
      ∃ a d, a.Sublist (List.range b) ∧ d.Sublist (List.range c) ∧
        Canonical g a d m ∧ free g (b-a.length) (c-d.length) = true := by
  rw [maximalLists,diag_spec]
  constructor
  · rintro ⟨u,v,_,_,hs⟩
    obtain ⟨hf,he,a,d,ha,hd,hu,hv,hm⟩ :=
      (stratum_spec List.nodup_range List.nodup_range).mp hs
    simp only [List.length_range] at hu hv
    exact ⟨he,a,d,ha,hd,hm,by rwa [show b-a.length=u by omega, show c-d.length=v by omega]⟩
  · rintro ⟨he,a,d,ha,hd,hm,hf⟩
    have hu := ha.length_le
    have hv := hd.length_le
    simp only [List.length_range] at hu hv
    have hs := canonical_size hm
    refine ⟨b-a.length,c-d.length,by omega,by omega,?_⟩
    apply (stratum_spec List.nodup_range List.nodup_range).mpr
    exact ⟨hf,he,a,d,ha,hd,by simp; omega,by simp; omega,hm⟩

private theorem nd_map {α β : Type} {xs : List α} (hn : xs.Nodup)
    (f : α → β) (hi : ∀ a b, f a=f b → a=b) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (hn.imp (fun {a b} h he => h (hi a b he)))

private theorem flat_unique {α β : Type} {xs : List α} (hn : xs.Nodup) (f : α → List β)
    (h₁ : ∀ a ∈ xs, (f a).Nodup)
    (h₂ : ∀ a ∈ xs, ∀ b ∈ xs, ∀ y ∈ f a, y ∈ f b → a=b) : (xs.flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨h₁,hn.imp_of_mem ?_⟩
  intro a b ha hb hab y hya z hzb he
  subst z; exact hab (h₂ a ha b hb y hya hzb)

private theorem picks_unique (xs : List Nat) (hn : xs.Nodup) : (picks xs).Nodup := by
  induction xs with
  | nil => simp [picks]
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    apply List.nodup_cons.mpr
    constructor
    · intro h
      obtain ⟨⟨z,zs⟩,hp,he⟩ := List.mem_map.mp h
      have hz := ((picks_spec hn).mp hp).1
      have e : z=x := congrArg Prod.fst he
      exact hx (e ▸ hz)
    · apply nd_map (ih hn)
      rintro ⟨a,b⟩ ⟨c,d⟩ he
      simpa using he

private theorem rests_unique (xs : List Nat) (hn : xs.Nodup) (u : Nat) : (rests u xs).Nodup := by
  induction xs generalizing u with
  | nil => cases u <;> simp [rests]
  | cons x xs ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hn
    cases u with
    | zero => simp [rests]
    | succ u =>
      apply List.pairwise_append.mpr
      refine ⟨ih hn u, nd_map (ih hn (u+1)) (x :: ·) (by simp), ?_⟩
      intro a ha b hb he
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp hb
      subst a
      exact hx ((rests_spec.mp ha).1.subset (List.mem_cons_self ..))

private theorem branch_unique (on : Bool) (xs : List Nat) (hn : xs.Nodup)
    (edge : Nat → Edge) (hi : ∀ i j, edge i=edge j → i=j)
    (rest : List Nat → List Matching) (hr : ∀ z ∈ xs, (rest (xs.erase z)).Nodup) :
    (if on then (picks xs).flatMap (fun (z,zs) => (rest zs).map (edge z :: ·)) else []).Nodup := by
  cases on with
  | false => simp
  | true =>
    simp only [if_true]
    apply flat_unique (picks_unique xs hn)
    · rintro ⟨z,zs⟩ hp
      obtain ⟨hz,rfl⟩ := (picks_spec hn).mp hp
      exact nd_map (hr z hz) _ (by simp)
    · rintro ⟨z,zs⟩ hp ⟨w,ws⟩ hq m hm hn'
      obtain ⟨_,rfl⟩ := (picks_spec hn).mp hp
      obtain ⟨_,rfl⟩ := (picks_spec hn).mp hq
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hm
      obtain ⟨v,_,eq⟩ := List.mem_map.mp hn'
      obtain rfl : w=z := hi w z (List.cons.inj eq).1
      rfl

private theorem pairings_unique (g : Graph) (e : Nat) (xs ys : List Nat)
    (hx : xs.Nodup) (hy : ys.Nodup) : (pairings g e xs ys).Nodup := by
  induction e generalizing xs ys with
  | zero => simp only [pairings]; split <;> simp
  | succ e ih =>
    cases xs with
    | nil =>
      cases ys with
      | nil => simp [pairings]
      | cons y ys =>
        have hn := (List.nodup_cons.mp hy).2
        exact branch_unique g.rr ys hn (fun i => (.right y,.right i)) (by simp)
          (pairings g e []) (fun z _ => ih [] _ hx (hn.erase z))
    | cons x xs =>
      have hn := (List.nodup_cons.mp hx).2
      apply List.pairwise_append.mpr
      refine ⟨branch_unique g.ll xs hn (fun i => (.left x,.left i)) (by simp)
        (fun zs => pairings g e zs ys) (fun z _ => ih _ ys (hn.erase z) hy),
        branch_unique g.lr ys hy (fun i => (.left x,.right i)) (by simp)
        (pairings g e xs) (fun z _ => ih xs _ hn (hy.erase z)), ?_⟩
      intro m hm n hmem he
      obtain ⟨_,z,_,tail,_,rfl⟩ := (branch_spec g.ll xs hn (fun i => (.left x,.left i))
        (fun zs => pairings g e zs ys) m).mp hm
      obtain ⟨_,w,_,tail',_,rfl⟩ := (branch_spec g.lr ys hy (fun i => (.left x,.right i))
        (pairings g e xs) n).mp hmem
      simp at he

private def hits (v : Vertex) : Matching → Prop
  | [] => False
  | (x,y)::m => v=x ∨ v=y ∨ hits v m

private def present (xs ys : List Nat) : Vertex → Prop
  | .left i => i ∈ xs
  | .right i => i ∈ ys

private theorem restore_mem {xs : List Nat} {z : Nat} (hz : z∈xs) (i : Nat) :
    (i=z ∨ i∈xs.erase z) ↔ i∈xs := by
  by_cases h : i=z
  · subst i; simp [hz]
  · simp [h,List.mem_erase_of_ne h]

private theorem canonical_hits {g xs ys m} (h : Canonical g xs ys m) (v : Vertex) :
    hits v m ↔ present xs ys v := by
  induction h with
  | empty => cases v <;> simp [hits,present]
  | @insideLeft x z xs ys m hz _ _ ih =>
    cases v with
    | left i => simp only [hits,Vertex.left.injEq,ih,present,List.mem_cons]; rw [restore_mem hz]
    | right i => simpa [hits,present] using ih
  | @crossEdge x z xs ys m hz _ _ ih =>
    cases v with
    | left i => simp [hits,present,ih]
    | right i => simpa [hits,present,ih] using restore_mem hz i
  | @insideRight y z ys m hz _ _ ih =>
    cases v with
    | left i => simpa [hits,present] using ih
    | right i => simp only [hits,Vertex.right.injEq,ih,present,List.mem_cons]; rw [restore_mem hz]

private theorem sub_filter {a xs : List Nat} (hs : a.Sublist xs) (hn : xs.Nodup) :
    xs.filter (fun i => decide (i∈a)) = a := by
  induction hs with
  | slnil => rfl
  | @cons a xs x hs ih =>
    obtain ⟨hne,ht⟩ := List.nodup_cons.mp hn
    have hxa : x∉a := fun h => hne (hs.subset h)
    simpa [hxa] using ih ht
  | @cons₂ a xs x hs ih =>
    obtain ⟨hne,ht⟩ := List.nodup_cons.mp hn
    rw [List.filter_cons_of_pos (by simp)]
    congr 1
    calc
      _ = xs.filter (fun i => decide (i∈a)) := by
        apply List.filter_congr
        intro i hi
        have hix : i ≠ x := fun he => hne (he ▸ hi)
        simp [hix]
      _ = a := ih ht

private theorem same_sublist {a b xs : List Nat} (hn : xs.Nodup)
    (ha : a.Sublist xs) (hb : b.Sublist xs) (h : ∀ i, i∈a ↔ i∈b) : a=b := by
  calc
    a = xs.filter (fun i => decide (i∈a)) := (sub_filter ha hn).symm
    _ = xs.filter (fun i => decide (i∈b)) := List.filter_congr (fun i _ => by simp [h i])
    _ = b := sub_filter hb hn

private theorem recover_parts {g m xs ys a b a' b'} (hx : xs.Nodup) (hy : ys.Nodup)
    (sa : a.Sublist xs) (sb : b.Sublist ys) (sa' : a'.Sublist xs) (sb' : b'.Sublist ys)
    (hm : Canonical g a b m) (hm' : Canonical g a' b' m) : a=a' ∧ b=b' :=
  ⟨same_sublist hx sa sa' (fun i =>
      (canonical_hits hm (.left i)).symm.trans (canonical_hits hm' (.left i))),
   same_sublist hy sb sb' (fun i =>
      (canonical_hits hm (.right i)).symm.trans (canonical_hits hm' (.right i)))⟩

private theorem stratum_unique (g : Graph) (xs ys : List Nat) (e u v : Nat)
    (hx : xs.Nodup) (hy : ys.Nodup) : (stratum g xs ys e u v).Nodup := by
  simp only [stratum]
  split
  · apply flat_unique (rests_unique xs hx u)
    · intro a ha
      have sa := (rests_spec.mp ha).1
      apply flat_unique (rests_unique ys hy v)
      · intro b hb
        exact pairings_unique g e a b (hx.sublist sa) (hy.sublist (rests_spec.mp hb).1)
      · intro b hb b' hb' m hm hm'
        have sb := (rests_spec.mp hb).1
        have sb' := (rests_spec.mp hb').1
        exact (recover_parts hx hy sa sb sa sb'
          ((pairings_spec (hx.sublist sa) (hy.sublist sb)).mp hm).2
          ((pairings_spec (hx.sublist sa) (hy.sublist sb')).mp hm').2).2
    · intro a ha a' ha' m hm hm'
      obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨b',hb',hm'⟩ := List.mem_flatMap.mp hm'
      have sa := (rests_spec.mp ha).1
      have sa' := (rests_spec.mp ha').1
      have sb := (rests_spec.mp hb).1
      have sb' := (rests_spec.mp hb').1
      exact (recover_parts hx hy sa sb sa' sb'
        ((pairings_spec (hx.sublist sa) (hy.sublist sb)).mp hm).2
        ((pairings_spec (hx.sublist sa') (hy.sublist sb')).mp hm').2).1
  · simp

private theorem diag_unique {α : Type} (f : Nat → Nat → List α)
    (hs : ∀ i j, (f i j).Nodup) (hv : ∀ i j i' j' m, m∈f i j → m∈f i' j' → j=j')
    (u v : Nat) : (diagonals f u v).Nodup := by
  induction u generalizing v with
  | zero => exact hs _ _
  | succ u ih =>
    apply List.pairwise_append.mpr
    refine ⟨hs ..,ih _,?_⟩
    intro a ha b hb he
    subst b
    obtain ⟨i,j,_,hj,hf⟩ := (diag_spec u (v+1)).mp hb
    have := hv _ _ _ _ a ha hf
    omega

/-- Every canonical maximal matching occurs exactly once. Together with
maximalLists_spec this gives a cardinality certificate for coefficient. -/
theorem maximalLists_nodup (g : Graph) (b c e : Nat) : (maximalLists g b c e).Nodup := by
  unfold maximalLists
  apply diag_unique
  · intro i j
    exact stratum_unique g _ _ e i j List.nodup_range List.nodup_range
  · intro i j i' j' m h h'
    obtain ⟨_,_,a,d,sa,sd,_,hv,hm⟩ :=
      (stratum_spec List.nodup_range List.nodup_range).mp h
    obtain ⟨_,_,a',d',sa',sd',_,hv',hm'⟩ :=
      (stratum_spec List.nodup_range List.nodup_range).mp h'
    obtain ⟨_,rfl⟩ := recover_parts List.nodup_range List.nodup_range sa sd sa' sd' hm hm'
    omega

/-- The positive integer common factor in top_three in ordinary factorial notation. -/
theorem common_factor (a h : Nat) :
    0 < ways a (h+3) ∧ ways a (h+3) * (2^(h+3)*fac (h+3)) = fac (a+2*h+6) := by
  have hd (p : Nat) : den p = 2^p * fac p := by
    induction p with
    | zero => rfl
    | succ p ih => rw [den,fac,Nat.pow_succ,ih]; ac_rfl
  refine ⟨ways_pos .., ?_⟩
  rw [← hd,ways_scaled,show a+2*(h+3)=a+2*h+6 by omega]

#print axioms maximalLists_spec
#print axioms maximalLists_nodup
#print axioms common_factor
#print axioms witness_289
#print axioms doslic_zubac_counterexample
#print axioms arbitrarily_deep_valleys
#print axioms free_iff_independent

end SplitMatchings

