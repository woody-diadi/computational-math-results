import Mathlib.Logic.ExistsUnique

/-! Exact diagonal-path completion, including multiplicity, not just a numerical
parity check. A 'true' at a vertex is a hole already occupied by a straight
edge; each bit of the matching word selects the actual uniformly forward edge
from this vertex to its successor. Occupancy outside the right endpoint is
forbidden, and no vertex may be covered twice or left uncovered. -/
namespace RectanglePath

def cover : Bool → List Bool → List Bool → Bool
  | incoming, [], [] => !incoming
  | incoming, h::hs, e::es =>
      (if h then (!incoming && !e) else incoming != e) && cover e hs es
  | _,_,_ => false

/-- Deterministic solver: a hole needs two empty incidences; a normal vertex
needs exactly one. Returning none detects impossibility, including boundaries. -/
def fill : Bool → List Bool → Option (List Bool)
  | inc, [] => if inc then none else some []
  | inc, false::hs => (fill (!inc) hs).map ((!inc) :: ·)
  | inc, true::hs => if inc then none else (fill false hs).map (false :: ·)

theorem fill_spec (inc : Bool) (hs es : List Bool) :
    cover inc hs es=true ↔ fill inc hs=some es := by
  induction hs generalizing inc es with
  | nil => cases es <;> cases inc <;> simp [cover,fill]
  | cons h hs ih =>
    cases es with
    | nil => cases h <;> cases inc <;> simp [cover,fill]
    | cons e es =>
      cases h <;> cases inc <;> cases e <;> simp [cover,fill,ih]

def scan : Bool → List Bool → Option Bool
  | i,[] => some i
  | i,false::xs => scan (!i) xs
  | i,true::xs => if i then none else scan false xs

theorem exists_cover (inc : Bool) (hs : List Bool) :
    (∃ es, cover inc hs es = true) ↔ scan inc hs=some false := by
  induction hs generalizing inc with
  | nil =>
    cases inc with
    | false => exact ⟨fun _ => rfl, fun _ => ⟨[],rfl⟩⟩
    | true => constructor <;> intro h
              · obtain ⟨es,he⟩ := h; cases es <;> simp [cover] at he
              · cases h
  | cons h hs ih =>
    rw [show (∃ es, cover inc (h::hs) es=true) ↔
          ∃ e es, cover inc (h::hs) (e::es)=true from
      ⟨fun ⟨w,hw⟩ => by cases w with
        | nil => simp [cover] at hw
        | cons e es => exact ⟨e,es,hw⟩,
       fun ⟨e,es,he⟩ => ⟨e::es,he⟩⟩]
    cases h <;> cases inc <;> simp [Bool.exists_bool,cover,scan,ih]

theorem unique_cover (inc : Bool) (hs : List Bool) :
    (∃! es, cover inc hs es=true) ↔ scan inc hs=some false := by
  rw [← exists_cover]
  constructor
  · rintro ⟨w,h,_⟩; exact ⟨w,h⟩
  · rintro ⟨w,h⟩; refine ⟨w,h,?_⟩
    intro x hx
    exact Option.some.inj (((fill_spec ..).mp hx).symm.trans ((fill_spec ..).mp h))

private theorem scan_unmarked (i : Bool) (n : Nat) (tail : List Bool) :
    scan i (List.replicate n false ++ tail) =
    scan (if n%2=0 then i else !i) tail := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,scan,ih]
    by_cases h : n%2=0
    · have h' : (n+1)%2 ≠ 0 := by omega
      simp [h,h']
    · have h' : (n+1)%2=0 := by omega
      simp [h,h']

/-- A path with no holes has precisely one completion iff its length is even. -/
theorem no_holes (n : Nat) :
    (∃! es, cover false (List.replicate n false) es=true) ↔ n%2=0 := by
  rw [unique_cover]
  have e := scan_unmarked false n []
  simp only [List.append_nil] at e
  rw [e]
  by_cases h : n%2=0 <;> simp [h,scan]

/-- A single hole cuts the path in two; both lengths must be even. -/
theorem one_hole (l r : Nat) :
    (∃! es, cover false (List.replicate l false ++ true :: List.replicate r false) es=true) ↔
      l%2=0 ∧ r%2=0 := by
  rw [unique_cover,scan_unmarked]
  have e := scan_unmarked false r []
  simp only [List.append_nil] at e
  by_cases a : l%2=0 <;> by_cases b : r%2=0 <;> simp [a,b,scan,e]

/-- Removing two holes leaves a unique completion precisely when each gap is
even. On a path of even total length this is the even-before-odd criterion. -/
theorem two_holes (l m r : Nat) :
    (∃! es, cover false (List.replicate l false ++
        true :: (List.replicate m false ++ true :: List.replicate r false)) es=true) ↔
      l%2=0 ∧ m%2=0 ∧ r%2=0 := by
  rw [unique_cover,scan_unmarked]
  have e := scan_unmarked false r []
  simp only [List.append_nil] at e
  by_cases a : l%2=0 <;> by_cases b : m%2=0 <;> by_cases c : r%2=0 <;>
    simp [a,b,c,scan,scan_unmarked,e]

theorem even_before_odd (l m r : Nat) (even : (l+m+r+2)%2=0) :
    (∃! es, cover false (List.replicate l false ++
      true :: (List.replicate m false ++ true :: List.replicate r false)) es=true) ↔
    l%2=0 ∧ (l+1+m)%2=1 := by
  rw [two_holes]
  omega

#print axioms no_holes
#print axioms one_hole
#print axioms two_holes
#print axioms even_before_odd
end RectanglePath
