import Two
import Pair
namespace RectangleIndependent
open RectangleExact RectangleAssembly RectangleResidual RectangleEnumeration RectangleLinewise

theorem closed_union {P Q : Finset Cell} (sep : ∀x∈P,∀y∈Q,level x≠level y) :
    closed (P∪Q) ↔ closed P ∧ closed Q := by
  rw [closed_slices,closed_slices P,closed_slices Q]
  have left {d} (hd : d∈P.image level) : slice (P∪Q) d=slice P d := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hd
    ext p
    simp only [slice,Finset.mem_filter,Finset.mem_union]
    exact ⟨fun ⟨m,t⟩ => ⟨m.elim id (fun h => False.elim ((sep v hv p h) t.symm)),t⟩,
      fun ⟨m,t⟩ => ⟨Or.inl m,t⟩⟩
  have right {d} (hd : d∈Q.image level) : slice (P∪Q) d=slice Q d := by
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hd
    ext p
    simp only [slice,Finset.mem_filter,Finset.mem_union]
    exact ⟨fun ⟨m,t⟩ => ⟨m.elim (fun h => False.elim ((sep p h v hv) t)) id,t⟩,
      fun ⟨m,t⟩ => ⟨Or.inr m,t⟩⟩
  rw [Finset.image_union]
  constructor
  · intro h
    exact ⟨fun d hd => left hd ▸ h d (Finset.mem_union_left _ hd),
      fun d hd => right hd ▸ h d (Finset.mem_union_right _ hd)⟩
  · rintro ⟨l,r⟩ d h
    rcases Finset.mem_union.mp h with x|y
    · rw [left x]; exact l d x
    · rw [right y]; exact r d y

theorem free_union (P Q : Finset Cell) (A : Matching) : free (P∪Q) A=free P A∪free Q A :=
  Finset.filter_union _ _ _

theorem closed_free_union {P Q : Finset Cell} (A : Matching)
    (sep : ∀x∈P,∀y∈Q,level x≠level y) :
    closed (free (P∪Q) A) ↔ closed (free P A) ∧ closed (free Q A) := by
  rw [free_union]; exact closed_union (P:=free P A) (Q:=free Q A) (fun x hx y hy => sep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1)

theorem free_single {P : Finset Cell} {A : Matching} {x : Cell}
    (only : ∀p∈P, occupied A p ↔ p=x) : free P A=P.erase x := by
  ext p
  simp only [free,Finset.mem_filter,Finset.mem_erase]
  by_cases hp : p∈P <;> simp [hp,only]

theorem free_double {P : Finset Cell} {A : Matching} {x y : Cell}
    (only : ∀p∈P, occupied A p ↔ p=x ∨ p=y) : free P A=(P.erase x).erase y := by
  ext p
  simp only [free,Finset.mem_filter,Finset.mem_erase]
  by_cases hp : p∈P <;> simp [hp,only,and_comm]

theorem free_none {P : Finset Cell} {A : Matching} (only : ∀p∈P,¬occupied A p) :
    free P A=P := by ext p; by_cases hp : p∈P <;> simp [free,hp,only]

/-- Canonical orientation of a pair once its unordered endpoints are specified. -/
def connect (x y : Cell) : Edge := if Fwd x y then (x,y) else (y,x)

theorem connect_touch (x y z : Cell) : Touch (connect x y) z ↔ x=z ∨ y=z := by
  by_cases h : Fwd x y <;> simp [connect,h,Touch,or_comm]

theorem connect_valid {x y : Cell} (ok : Fwd x y ∨ Fwd y x) :
  Fwd (connect x y).1 (connect x y).2 := by
  by_cases h : Fwd x y <;> simp [connect,h,ok.resolve_left] at *

theorem connect_or (x y : Cell) : connect x y=(x,y) ∨ connect x y=(y,x) := by
  unfold connect; split <;> simp

theorem connect_sym {x y} (h : Fwd x y ∨ Fwd y x) : connect x y=connect y x := by
  rcases h with a|b
  · simp [connect,a,fwd_asymm a]
  · simp [connect,b,fwd_asymm b]

theorem raw_connect {x y : Cell} {e : Edge} (h : Fwd e.1 e.2)
    (ab : e=(x,y) ∨ e=(y,x)) : e=connect x y := by
  rcases ab with rfl|rfl
  · simp only [connect,if_pos h]
  · simp only [connect,if_neg (fwd_asymm h)]

#print axioms closed_free_union
end RectangleIndependent
