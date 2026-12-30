import Independent
import LocalTriple

/-! A genuine *translated* ascending ramp triple, with its holes and all
physical straight/diagonal coordinates. -/
namespace RectangleTriple
open RectangleExact RectangleAssembly RectangleRows RectangleLine RectanglePath RectangleEnumeration
open RectangleIndependent RectangleTwo RectangleLinewise RectangleResidual

def short (r c j : ℕ) := row (r+2) c (2*j-1)
def mid (r c j : ℕ) := row (r+1) c (2*j)
def large (r c j : ℕ) := row r c (2*j+1)
def board3 (r c j : ℕ) := short r c j ∪ mid r c j ∪ large r c j

def sP (r c i : ℕ) := coord (r+2) c i
def mP (r c i : ℕ) := coord (r+1) c i
def lP (r c i : ℕ) := coord r c i

def assignments (r c s x y l : ℕ) : Matching :=
  {connect (sP r c s) (mP r c x),connect (mP r c y) (lP r c l)}

def admissible (x y : ℕ) :=
  (x<y ∧ x%2=0 ∧ y%2=1) ∨ (y<x ∧ y%2=0 ∧ x%2=1)

theorem sc (r c i : ℕ) : level (sP r c i)=(c:ℤ)-(r:ℤ)-2 := by
  simp [sP,coord,level,RectangleMatchings.level]; omega
theorem mc (r c i : ℕ) : level (mP r c i)=(c:ℤ)-(r:ℤ)-1 := by
  simp [mP,coord,level,RectangleMatchings.level]; omega
theorem lc (r c i : ℕ) : level (lP r c i)=(c:ℤ)-(r:ℤ) := by
  simp [lP,coord,level,RectangleMatchings.level]
theorem ss {r c j p} (h : p∈short r c j) : level p=(c:ℤ)-(r:ℤ)-2 := by
  obtain ⟨i,_,rfl⟩ := mem_row.mp h; exact sc r c i
theorem mm {r c j p} (h : p∈mid r c j) : level p=(c:ℤ)-(r:ℤ)-1 := by
  obtain ⟨i,_,rfl⟩ := mem_row.mp h; exact mc r c i
theorem ll {r c j p} (h : p∈large r c j) : level p=(c:ℤ)-(r:ℤ) := by
  obtain ⟨i,_,rfl⟩ := mem_row.mp h; exact lc r c i

theorem split3 (r c j : ℕ) (A : Matching) :
    closed (free (board3 r c j) A) ↔
    (closed (free (short r c j) A) ∧ closed (free (mid r c j) A)) ∧ closed (free (large r c j) A) := by
  unfold board3
  rw [closed_free_union A (fun x hx z hz => by
    rcases Finset.mem_union.mp hx with a|b
    · rw [ss a,ll hz]; omega
    · rw [mm b,ll hz]; omega),
    closed_free_union A (fun x hx z hz => by rw [ss hx,mm hz]; omega)]

theorem used_sites (r c s x y l : ℕ) (p : Cell) :
    occupied (assignments r c s x y l) p ↔ p=sP r c s ∨ p=mP r c x ∨ p=mP r c y ∨ p=lP r c l := by
  simp [assignments,occupied,connect_touch,eq_comm,or_assoc]

theorem masks (r c j s x y l : ℕ) :
    let A:=assignments r c s x y l
    free (short r c j) A=(short r c j).erase (sP r c s) ∧
    free (mid r c j) A=((mid r c j).erase (mP r c x)).erase (mP r c y) ∧
    free (large r c j) A=(large r c j).erase (lP r c l) := by
  constructor
  · apply free_single; intro p hp; rw [used_sites]
    constructor
    · rintro (l|a|b|d)
      · exact l
      · rw [a] at hp; have u:=ss hp; rw [mc] at u; omega
      · rw [b] at hp; have u:=ss hp; rw [mc] at u; omega
      · rw [d] at hp; have u:=ss hp; rw [lc] at u; omega
    · exact Or.inl
  constructor
  · apply free_double; intro p hp; rw [used_sites]
    constructor
    · rintro (l|a|b|d)
      · rw [l] at hp; have u:=mm hp; rw [sc] at u; omega
      · exact Or.inl a
      · exact Or.inr b
      · rw [d] at hp; have u:=mm hp; rw [lc] at u; omega
    · rintro (a|b)
      · exact .inr (.inl a)
      · exact .inr (.inr (.inl b))
  · apply free_single; intro p hp; rw [used_sites]
    constructor
    · rintro (l|a|b|d)
      · rw [l] at hp; have u:=ll hp; rw [sc] at u; omega
      · rw [a] at hp; have u:=ll hp; rw [mc] at u; omega
      · rw [b] at hp; have u:=ll hp; rw [mc] at u; omega
      · exact d
    · exact fun a => .inr (.inr (.inr a))

theorem triple_completion {r c j s x y l : ℕ} (hs : s<2*j-1) (hx : x<2*j)
    (hy : y<2*j) (hl : l<2*j+1) (dif : x≠y) :
    closed (free (board3 r c j) (assignments r c s x y l)) ↔
    s%2=0 ∧ admissible x y ∧ l%2=0 := by
  obtain ⟨a,b,d⟩ := masks r c j s x y l
  rw [split3,a,b,d]
  unfold mid short large mP sP lP
  rw [row_hole _ _ _ _ hs,odd_row_hole _ _ _ _ hl]
  by_cases lt : x<y
  · rw [even_row_holes _ _ _ lt hy]
    unfold admissible; omega
  · have rev : y<x := by omega
    have swap (P : Finset Cell) (v w : Cell) : (P.erase v).erase w=(P.erase w).erase v := by
      ext p; simp only [Finset.mem_erase,and_left_comm]
    rw [swap,even_row_holes _ _ _ rev hx]
    unfold admissible; omega

#print axioms triple_completion
end RectangleTriple
