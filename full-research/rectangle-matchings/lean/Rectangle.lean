import Std

/-! One down-right diagonal direction, on genuine labelled cells.
A matching is a list of actual edges, in arbitrary order and orientation;
all the universal assertions below are therefore independent of either choice.
The paper's extremal *counts* count unordered matchings and are not identified
with the number of such lists. -/
namespace RectangleMatchings

abbrev Cell := Nat × Nat
abbrev Tile := Cell × Cell

def cells (a b : Nat) : List Cell :=
  (List.range a).flatMap fun r => (List.range b).map fun c => (r,c)

def ends : List Tile → List Cell
  | [] => []
  | (p,q)::es => p::q::ends es

def Forward (p q : Cell) : Prop :=
  (p.1 = q.1 ∧ p.2+1 = q.2) ∨ (p.1+1 = q.1 ∧ p.2 = q.2) ∨
  (p.1+1 = q.1 ∧ p.2+1 = q.2)

def Allowed (e : Tile) : Prop := Forward e.1 e.2 ∨ Forward e.2 e.1

def Perfect (a b : Nat) (es : List Tile) : Prop :=
  (ends es).Perm (cells a b) ∧ ∀ e ∈ es, Allowed e

def straight (e : Tile) : Bool := decide (e.1.1 = e.2.1 ∨ e.1.2 = e.2.2)
def level (p : Cell) : Int := (p.2 : Int) - (p.1 : Int)
def leftOf (k : Int) (p : Cell) : Bool := decide (level p ≤ k)
def cross (k : Int) (e : Tile) : Bool := leftOf k e.1 != leftOf k e.2

private theorem rows_length (rs : List Nat) (b : Nat) :
    (rs.flatMap fun r => (List.range b).map fun c => (r,c)).length = rs.length * b := by
  induction rs with
  | nil => simp
  | cons r rs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem cells_length (a b) : (cells a b).length = a*b := by
  simpa [cells] using rows_length (List.range a) b

theorem ends_length (ts : List Tile) : (ends ts).length = 2*ts.length := by
  induction ts with
  | nil => rfl
  | cons t ts ih => rcases t with ⟨p,q⟩; simp [ends, ih]; omega

theorem tile_count {a b ts} (h : Perfect a b ts) : 2*ts.length = a*b := by
  simpa [ends_length, cells_length] using h.1.length_eq

theorem no_odd_by_odd (m n : Nat) (ts : List Tile) : ¬ Perfect (2*m+1) (2*n+1) ts := by
  intro h
  have e := tile_count h
  simp [Nat.add_mul, Nat.mul_add, Nat.mul_assoc] at e
  omega

/-- Double-counting endpoints on one side of an arbitrary marked set. -/
theorem cut_decomposition (mark : Cell → Bool) (ts : List Tile) :
    (ends ts).countP mark =
      2 * ts.countP (fun e => mark e.1 && mark e.2) +
      ts.countP (fun e => mark e.1 != mark e.2) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨p,q⟩ := t
    cases hp : mark p <;> cases hq : mark q <;>
      simp [ends, List.countP_cons, hp, hq, ih] <;> omega

theorem genuine_cut_parity {a b ts} (h : Perfect a b ts) (k : Int) :
    (cells a b).countP (leftOf k) % 2 = ts.countP (cross k) % 2 := by
  have h1 := List.Perm.countP_eq (leftOf k) h.1
  have h2 := cut_decomposition (leftOf k) ts
  unfold cross
  omega

theorem crossing_is_unique {e : Tile} (valid : Allowed e) (k : Int)
    (h : cross k e = true) :
    straight e = true ∧ k = min (level e.1) (level e.2) := by
  rcases e with ⟨⟨r,c⟩,⟨s,t⟩⟩
  simp only [Allowed, Forward] at valid
  simp only [cross, leftOf, level, ne_eq, bne_iff_ne, straight, decide_eq_true_eq] at *
  rcases valid with (⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩) | (⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩) <;>
    by_cases h₁ : (c : Int) - (r : Int) ≤ k <;> by_cases h₂ : (t : Int) - (s : Int) ≤ k <;>
      simp_all [Int.min_def] <;> (try split) <;> omega

private theorem at_most_one {α} {x : α} {f : α → Bool} (xs : List α)
    (nd : xs.Nodup) (one : ∀ y ∈ xs, f y = true → y=x) :
    xs.countP f ≤ 1 := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.nodup_cons] at nd
    by_cases fa : f a = true
    · have ax := one a (.head _) fa
      have z : xs.countP f = 0 := by
        by_cases h : xs.countP f = 0
        · exact h
        apply False.elim
        have pos : 0 < xs.countP f := by omega
        obtain ⟨y,hy,fy⟩ := List.countP_pos_iff.mp pos
        exact nd.1 (by have xy := one y (.tail _ hy) fy; simpa [xy,ax] using hy)
      simp [List.countP_cons, fa, z]
    · have tail := ih nd.2 (fun y hy fy => one y (.tail _ hy) fy)
      simpa [List.countP_cons, fa] using tail

private theorem one_charge (cuts : List Int) (nd : cuts.Nodup)
    (e : Tile) (he : Allowed e) :
    cuts.countP (fun k => cross k e) ≤ (if straight e then 1 else 0) := by
  cases h : straight e with
  | true =>
    change _ ≤ 1
    exact at_most_one cuts nd (fun k _ hc => (crossing_is_unique he k hc).2)
  | false =>
    simp only [Bool.false_eq_true, if_false, Nat.le_zero]
    by_cases hz : cuts.countP (fun k => cross k e) = 0
    · exact hz
    apply False.elim
    have hp : 0 < cuts.countP (fun k => cross k e) := by omega
    obtain ⟨k,_,hk⟩ := List.countP_pos_iff.mp hp
    have := (crossing_is_unique he k hk).1
    simp_all

def totalCrossings (cuts : List Int) (ts : List Tile) : Nat :=
  (cuts.map fun k => ts.countP (cross k)).sum

private theorem add_edge (cuts : List Int) (e : Tile) (ts : List Tile) :
    totalCrossings cuts (e::ts) = totalCrossings cuts ts + cuts.countP (fun k => cross k e) := by
  induction cuts with
  | nil => rfl
  | cons k ks ih =>
    simp only [totalCrossings, List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
    omega

/-- Every real straight edge can pay for at most one distinct diagonal cut. -/
theorem all_cut_charges {a b ts} (h : Perfect a b ts) (cuts : List Int) (nd : cuts.Nodup) :
    totalCrossings cuts ts ≤ ts.countP straight := by
  have go (ss : List Tile) (hh : ∀ e ∈ ss, Allowed e) :
      totalCrossings cuts ss ≤ ss.countP straight := by
    induction ss with
    | nil =>
      suffices h : totalCrossings cuts [] = 0 by simpa using h
      clear hh
      induction cuts with
      | nil => rfl
      | cons k ks ih => simpa [totalCrossings] using ih (List.nodup_cons.mp nd).2
    | cons e ss ih =>
      have xx := ih (fun f hf => hh f (.tail _ hf))
      have yy := one_charge cuts nd e (hh e (.head _))
      rw [add_edge, List.countP_cons]
      omega
  exact go ts h.2

def forcedCuts (a b : Nat) (cuts : List Int) : Nat :=
  cuts.countP fun k => decide ((cells a b).countP (leftOf k) % 2 = 1)

/-- Uniform bound on the original board, not on a transfer-model proxy. -/
theorem forced_interface_lower_bound {a b ts} (h : Perfect a b ts)
    (cuts : List Int) (nd : cuts.Nodup) : forcedCuts a b cuts ≤ ts.countP straight := by
  have pay (ks : List Int) : forcedCuts a b ks ≤ totalCrossings ks ts := by
    induction ks with
    | nil => simp [forcedCuts,totalCrossings]
    | cons k ks ih =>
      have hp := genuine_cut_parity h k
      simp only [forcedCuts, List.countP_cons, decide_eq_true_eq, totalCrossings,
        List.map_cons, List.sum_cons] at ih ⊢
      split <;> omega
  exact Nat.le_trans (pay _) (all_cut_charges h cuts nd)

def allCuts (a b : Nat) : List Int :=
  (List.range (a+b)).map fun (i : Nat) => (i : Int) - (a : Int)

private theorem cuts_nodup (a b) : (allCuts a b).Nodup := by
  unfold allCuts
  have go (xs : List Nat) (nd : xs.Nodup) :
      (xs.map fun (i : Nat) => (i : Int) - (a : Int)).Nodup := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at nd
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_, ih nd.2⟩
      intro hx
      obtain ⟨y,hy,ey⟩ := List.mem_map.mp hx
      have eq : y = x := by omega
      exact nd.1 (eq ▸ hy)
  exact go _ List.nodup_range

private theorem in_allCuts {a b : Nat} {k : Int} (hlo : -(a : Int) ≤ k)
    (hhi : k < (b : Int)) : k ∈ allCuts a b := by
  refine List.mem_map.mpr ⟨(k+(a:Int)).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega

private theorem endpoint_members {e : Tile} {es : List Tile} (he : e ∈ es) :
    e.1 ∈ ends es ∧ e.2 ∈ ends es := by
  induction es with
  | nil => simp at he
  | cons t ts ih =>
    obtain ⟨p,q⟩ := t
    cases he with
    | head => simp [ends]
    | tail _ ht => obtain ⟨x,y⟩ := ih ht; simp [ends, x, y]

private theorem in_grid {a b : Nat} {p : Cell} (hp : p ∈ cells a b) : p.1 < a ∧ p.2 < b := by
  obtain ⟨r,hr,thr⟩ := List.mem_flatMap.mp hp
  obtain ⟨c,hc,hpair⟩ := List.mem_map.mp thr
  cases hpair
  exact ⟨List.mem_range.mp hr, List.mem_range.mp hc⟩

private theorem straight_cross {e : Tile} (valid : Allowed e) (hs : straight e = true) :
    cross (min (level e.1) (level e.2)) e = true := by
  rcases e with ⟨⟨r,c⟩,⟨s,t⟩⟩
  simp only [Allowed, Forward] at valid
  simp only [straight, decide_eq_true_eq] at hs
  simp only [cross,leftOf,level,Int.min_def]
  rcases valid with (⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩) | (⟨h₁,h₂⟩|⟨h₁,h₂⟩|⟨h₁,h₂⟩) <;>
    split <;> simp_all <;> omega

private theorem exact_one_charge {a b} (e : Tile) (hv : Allowed e)
    (hp : e.1 ∈ cells a b) (hq : e.2 ∈ cells a b) :
    (allCuts a b).countP (fun k => cross k e) = (if straight e then 1 else 0) := by
  have bound := one_charge (allCuts a b) (cuts_nodup ..) e hv
  by_cases hs : straight e = true
  · simp only [hs, if_true] at bound ⊢
    obtain ⟨h₁,h₂⟩ := in_grid hp
    obtain ⟨h₃,h₄⟩ := in_grid hq
    have hk : min (level e.1) (level e.2) ∈ allCuts a b := by
      apply in_allCuts <;> unfold level <;> rw [Int.min_def] <;> split <;> omega
    have pos : 0 < (allCuts a b).countP (fun k => cross k e) :=
      List.countP_pos_iff.mpr ⟨_,hk,straight_cross hv hs⟩
    omega
  · simpa [hs] using bound

/-- The list of all interfaces counts each actual straight tile exactly once. -/
theorem straight_eq_total {a b ts} (h : Perfect a b ts) :
    ts.countP straight = totalCrossings (allCuts a b) ts := by
  have go (ss : List Tile) (hh : ∀ e ∈ ss, Allowed e ∧ e.1 ∈ cells a b ∧ e.2 ∈ cells a b) :
      ss.countP straight = totalCrossings (allCuts a b) ss := by
    induction ss with
    | nil =>
      suffices ∀ ks, totalCrossings ks [] = 0 from (this (allCuts a b)).symm
      intro ks
      induction ks with
      | nil => rfl
      | cons k ks ih => simpa [totalCrossings] using ih
    | cons e es ih =>
      obtain ⟨hv,hp,hq⟩ := hh e (.head _)
      have e₁ := ih (fun t ht => hh t (.tail _ ht))
      rw [List.countP_cons, add_edge, exact_one_charge e hv hp hq, e₁]
  apply go
  intro e he
  obtain ⟨he₁,he₂⟩ := endpoint_members he
  exact ⟨h.2 e he,h.1.mem_iff.mp he₁,h.1.mem_iff.mp he₂⟩

def extraPairs (ts : List Tile) (ks : List Int) : Nat :=
  (ks.map fun k => ts.countP (cross k) / 2).sum

/-- Exact error identity on all boards, including degenerate rectangles. It
identifies the entire slack: two straight tiles for each extra crossing pair. -/
theorem parity_defect_identity {a b ts} (h : Perfect a b ts) :
    ts.countP straight = forcedCuts a b (allCuts a b) + 2 * extraPairs ts (allCuts a b) := by
  rw [straight_eq_total h]
  have per (ks : List Int) :
      totalCrossings ks ts = forcedCuts a b ks + 2*extraPairs ts ks := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      have hp := genuine_cut_parity h k
      simp only [forcedCuts, List.countP_cons, decide_eq_true_eq, totalCrossings, extraPairs,
        List.map_cons, List.sum_cons] at ih ⊢
      split <;> omega
  exact per _

private theorem extra_zero_iff (ts : List Tile) (ks : List Int) :
    extraPairs ts ks = 0 ↔ ∀ k ∈ ks, ts.countP (cross k) ≤ 1 := by
  induction ks with
  | nil => simp [extraPairs]
  | cons k ks ih =>
    simp only [extraPairs,List.map_cons,List.sum_cons,Nat.add_eq_zero_iff] at ih ⊢
    rw [ih]
    simp only [List.forall_mem_cons]
    apply and_congr_left
    intro _
    omega

theorem reaches_parity_bound_iff {a b ts} (h : Perfect a b ts) :
    ts.countP straight = forcedCuts a b (allCuts a b) ↔
    ∀ k ∈ allCuts a b, ts.countP (cross k) ≤ 1 := by
  rw [← extra_zero_iff]
  have := parity_defect_identity h
  omega

/-- Strip proof on actual horizontal/vertical/down-right tile sets. -/
private theorem count_range_lt (n t : Nat) :
    (List.range n).countP (fun (i : Nat) => decide (i<t)) = min n t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih]
    simp only [List.countP_singleton, decide_eq_true_eq]
    split <;> omega

private theorem strip_prefix (b i : Nat) (hi : i<b) :
    (cells 2 b).countP (leftOf ((i:Int)-1)) = 2*i+1 := by
  have ce (r : Nat) :
      ((List.range b).map (fun (c : Nat) => (r,c))).countP (leftOf ((i:Int)-1)) =
      min b (i+r) := by
    rw [List.countP_map]
    have e : (leftOf ((i:Int)-1) ∘ (fun (c : Nat) => (r,c))) =
        (fun (c : Nat) => decide (c<i+r)) := by
      funext c
      simp only [Function.comp_apply,leftOf,level]
      by_cases h : c < i+r
      · have h' : (c:Int) - (r:Int) ≤ (i:Int)-1 := by omega
        simp [h,h']
      · have h' : ¬ (c:Int) - (r:Int) ≤ (i:Int)-1 := by omega
        simp [h,h']
    rw [e, count_range_lt]
  have e : cells 2 b = ((List.range b).map fun (c : Nat) => (0,c)) ++
                        ((List.range b).map fun (c : Nat) => (1,c)) := by
    simp [cells, show List.range 2 = [0,1] by rfl]
  rw [e,List.countP_append,ce,ce]
  omega

private theorem strip_forced_count (b : Nat) :
    forcedCuts 2 b ((List.range b).map fun (i : Nat) => (i:Int)-1) = b := by
  unfold forcedCuts
  rw [List.countP_map]
  have h (xs : List Nat) (good : ∀ i ∈ xs, i<b) :
      xs.countP ((fun k => decide ((cells 2 b).countP (leftOf k)%2=1)) ∘
        (fun (i : Nat) => (i:Int)-1)) = xs.length := by
    induction xs with
    | nil => rfl
    | cons i is ih =>
      rw [List.countP_cons, ih (fun j hj => good j (.tail _ hj))]
      have hp := strip_prefix b i (good i (.head _))
      simp only [Function.comp_apply, hp, decide_eq_true_eq]
      split <;> simp <;> omega
  simpa using h (List.range b) (fun _ h => List.mem_range.mp h)

theorem two_row_all_straight {b ts} (h : Perfect 2 b ts) : ts.countP straight = b := by
  let ks := (List.range b).map fun (i : Nat) => (i:Int)-1
  have sub : ks.Nodup := by
    have nd := cuts_nodup 1 b
    unfold allCuts at nd
    have e : 1+b=b+1 := by omega
    rw [e,List.range_succ,List.map_append] at nd
    exact (List.pairwise_append.mp nd).1
  have low := forced_interface_lower_bound h ks sub
  have forced : forcedCuts 2 b ks = b := strip_forced_count b
  have high := List.countP_le_length (l := ts) (p := straight)
  have total := tile_count h
  omega

def verticalStrip (b : Nat) : List Tile :=
  (List.range b).map fun (c : Nat) => ((0,c),(1,c))

theorem verticalStrip_perfect (b : Nat) : Perfect 2 b (verticalStrip b) := by
  constructor
  · have rows (cs : List Nat) :
        (ends (cs.map fun (c : Nat) => ((0,c),(1,c)))).Perm
        ((cs.map fun c => (0,c)) ++ (cs.map fun c => (1,c))) := by
      induction cs with
      | nil => exact .nil
      | cons c cs ih =>
        simp only [List.map_cons, ends, List.cons_append]
        exact ((ih.cons (1,c)).trans List.perm_middle.symm).cons (0,c)
    simpa [verticalStrip,cells,show List.range 2 = [0,1] by rfl] using rows (List.range b)
  · intro e he
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp he
    exact Or.inl (Or.inr (Or.inl ⟨rfl,rfl⟩))

/-- The universal lower bound is attained on the entire two-row family. -/
theorem two_row_minimum (b : Nat) :
    (∃ ts, Perfect 2 b ts ∧ ts.countP straight = b) ∧
      (∀ ts, Perfect 2 b ts → b ≤ ts.countP straight) :=
  ⟨⟨verticalStrip b,verticalStrip_perfect b,two_row_all_straight (verticalStrip_perfect b)⟩,
   fun _ h => Nat.le_of_eq (two_row_all_straight h).symm⟩

#print axioms two_row_minimum
#print axioms no_odd_by_odd
#print axioms genuine_cut_parity
#print axioms forced_interface_lower_bound
#print axioms parity_defect_identity
#print axioms reaches_parity_bound_iff
end RectangleMatchings
