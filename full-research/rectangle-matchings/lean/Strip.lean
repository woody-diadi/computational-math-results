import Std

/-! Canonical *unordered* edge masks on a genuine 2×n board. Column j stores
four independent bits, one for each possible labelled edge with left endpoint
in column j: vertical, upper-horizontal, lower-horizontal, and down-right.
Exactly-one incidence is enforced independently at both cells; two incoming
edges at the final lower cell are forbidden. Masks leaving the board fail at
the boundary. No symmetry factor or ordering of tiles is introduced. -/
namespace RectangleStrip
structure Col where
  vertical : Bool
  upper : Bool
  lower : Bool
  diagonal : Bool
  deriving DecidableEq, Repr

def bits (x : Bool) : Nat := if x then 1 else 0

def locallyValid (topIn bottomIn : Bool) (c : Col) : Bool :=
  decide (bits topIn + bits c.vertical + bits c.upper + bits c.diagonal = 1) &&
  decide (bits bottomIn + bits c.vertical + bits c.lower = 1) &&
  !(c.diagonal && c.lower) -- distinct endpoints also on the outgoing side

def valid (t b : Bool) : List Col → Bool
  | [] => !t && !b
  | c::cs => locallyValid t b c && valid c.upper (c.lower || c.diagonal) cs

def V : Col := ⟨true,false,false,false⟩
def HH : Col := ⟨false,true,true,false⟩
def empty : Col := ⟨false,false,false,false⟩

private theorem free_col (c : Col) : locallyValid false false c = true ↔ c=V ∨ c=HH := by
  rcases c with ⟨x,y,z,w⟩
  cases x <;> cases y <;> cases z <;> cases w <;> decide
private theorem full_col (c : Col) : locallyValid true true c = true ↔ c=empty := by
  rcases c with ⟨x,y,z,w⟩
  cases x <;> cases y <;> cases z <;> cases w <;> decide

theorem free_head (c : Col) (xs : List Col) :
    valid false false (c::xs) = true ↔
    (c=V ∧ valid false false xs = true) ∨ (c=HH ∧ valid true true xs = true) := by
  change (_ && _) = true ↔ _
  rw [Bool.and_eq_true,free_col]
  constructor
  · rintro ⟨(rfl|rfl),v⟩ <;> simp_all [V,HH]
  · rintro (⟨rfl,v⟩|⟨rfl,v⟩) <;> simp_all [V,HH]

theorem full_head (c : Col) (xs : List Col) :
    valid true true (c::xs) = true ↔ c=empty ∧ valid false false xs = true := by
  change (_ && _) = true ↔ _
  rw [Bool.and_eq_true,full_col]
  constructor <;> rintro ⟨rfl,v⟩ <;> simpa [empty] using v

def words : Nat → List (List Col)
  | 0 => [[]]
  | 1 => [[V]]
  | n+2 => (words (n+1)).map (V :: ·) ++ (words n).map (fun xs => HH :: empty :: xs)

private theorem twoStep {P : Nat → Prop} (zero : P 0) (one : P 1)
    (more : ∀ n, P n → P (n+1) → P (n+2)) : ∀ n, P n
  | 0 => zero
  | 1 => one
  | n+2 => more n (twoStep zero one more n) (twoStep zero one more (n+1))

theorem words_spec (n : Nat) (w : List Col) :
    w ∈ words n ↔ w.length=n ∧ valid false false w=true := by
  induction n using twoStep generalizing w with
  | zero => cases w <;> simp [words,valid]
  | one =>
    cases w with
    | nil => simp [words]
    | cons c cs =>
      cases cs with
      | nil => rcases c with ⟨x,y,z,w⟩; cases x <;> cases y <;> cases z <;> cases w <;> decide
      | cons d ds => simp [words]
  | more n h₀ h₁ =>
    rw [words,List.mem_append,List.mem_map,List.mem_map]
    constructor
    · rintro (⟨x,h,rfl⟩|⟨x,h,rfl⟩)
      · obtain ⟨l,v⟩ := (h₁ _).mp h
        exact ⟨by simp [l], (free_head ..).mpr (.inl ⟨rfl,v⟩)⟩
      · obtain ⟨l,v⟩ := (h₀ _).mp h
        exact ⟨by simp [l], (free_head ..).mpr (.inr ⟨rfl,(full_head ..).mpr ⟨rfl,v⟩⟩)⟩
    · rintro ⟨l,v⟩
      cases w with
      | nil => simp at l
      | cons c cs =>
        have len : cs.length=n+1 := by simpa using l
        rcases (free_head ..).mp v with ⟨rfl,h⟩|⟨rfl,h⟩
        · exact .inl ⟨cs,(h₁ _).mpr ⟨len,h⟩,rfl⟩
        · cases cs with
          | nil => simp at len
          | cons d ds =>
            obtain ⟨rfl,hd⟩ := (full_head ..).mp h
            exact .inr ⟨ds,(h₀ _).mpr ⟨by simpa using len,hd⟩,rfl⟩

private theorem nodup_map_inj {α β : Type} {f : α → β} (hf : ∀ x y, f x=f y → x=y)
    (xs : List α) (hn : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hn
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih hn.2⟩
    rintro he
    obtain ⟨y,hy,hey⟩ := List.mem_map.mp he
    exact hn.1 (hf _ _ hey ▸ hy)

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n using twoStep with
  | zero => decide
  | one => decide
  | more n h₀ h₁ =>
    rw [words]
    apply List.pairwise_append.mpr
    refine ⟨nodup_map_inj (fun _ _ h => (List.cons.inj h).2) _ h₁,
      nodup_map_inj (fun _ _ h => (List.cons.inj (List.cons.inj h).2).2) _ h₀,?_⟩
    intro a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    simp [V,HH]

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1) + fib n

/-- The exact number of all labelled, unordered perfect edge masks on a
2×n strip. By the general straight-cost bound, all are minimizers. -/
theorem two_row_count (n : Nat) : (words n).length = fib (n+1) := by
  induction n using twoStep with
  | zero => rfl
  | one => rfl
  | more n h₀ h₁ =>
    rw [words,List.length_append,List.length_map,List.length_map,h₀,h₁]
    rfl

#print axioms words_spec
#print axioms words_nodup
#print axioms two_row_count
end RectangleStrip
