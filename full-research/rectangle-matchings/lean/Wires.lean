import Layers
import Path

/-! An explicit global matching, not an existence assumption. The input data
are just the observed layer lengths and one-bit prefix parities. -/
namespace RectangleWires

structure Chain where
  n : ℕ
  sz : ℕ → ℕ
  turn : ℕ
  flag : ℕ → ℕ
  f01 : ∀ q, flag q ≤ 1
  first : flag 0=0
  last : flag n=0
  positive : ∀ q<n,0<sz q
  parity : ∀ q<n,(flag q + sz q)%2=flag (q+1)

def holes (C : Chain) (q : ℕ) := C.flag q + C.flag (q+1)
def enter (C : Chain) (q : ℕ) :=
  if q<C.turn ∧ C.flag q=1 ∧ C.flag (q+1)=1 then 1 else 0
def leave (C : Chain) (q : ℕ) :=
  if C.turn≤q ∧ C.flag q=1 ∧ C.flag (q+1)=1 then 1 else 0

def interior (h u : ℕ) := if (u-h)%2=0 then u+1 else u-1

def mate (C : Chain) (x : ℕ×ℕ) : ℕ×ℕ :=
  let q := x.1
  let u := x.2
  if C.flag q=1 ∧ u=enter C q then (q-1,leave C (q-1))
  else if C.flag (q+1)=1 ∧ u=leave C q then (q+1,enter C (q+1))
  else (q,interior (holes C q) u)

def valid (C : Chain) (x : ℕ×ℕ) : Prop := x.1<C.n ∧ x.2<C.sz x.1

private theorem hole_budget (C : Chain) {q : ℕ} (hq : q<C.n) :
    holes C q ≤ C.sz q ∧ (C.sz q-holes C q)%2=0 := by
  have := C.f01 q; have := C.f01 (q+1); have := C.positive q hq; have := C.parity q hq
  unfold holes
  omega

private theorem distinct_ports (C : Chain) (q : ℕ) (hin : C.flag q=1) (hout : C.flag (q+1)=1) :
    enter C q ≠ leave C q := by
  by_cases h : q<C.turn <;> simp [enter,leave,hin,hout,h,show C.turn≤q ↔ ¬q<C.turn by omega]

private theorem in_lt (C : Chain) {q : ℕ} (hf : C.flag q=1) : enter C q < holes C q := by
  unfold enter holes
  split <;> omega

private theorem out_lt (C : Chain) {q : ℕ} (hf : C.flag (q+1)=1) : leave C q < holes C q := by
  unfold leave holes
  split <;> omega

private theorem covered_slots (C : Chain) (q u : ℕ)
    (noI : ¬(C.flag q=1 ∧ u=enter C q))
    (noO : ¬(C.flag (q+1)=1 ∧ u=leave C q)) : holes C q≤u := by
  have := C.f01 q; have := C.f01 (q+1)
  unfold enter at noI; unfold leave at noO; unfold holes
  split at noI <;> split at noO <;> omega

private theorem mate_enter (C : Chain) (q : ℕ) (h : C.flag q=1) :
    mate C (q,enter C q)=(q-1,leave C (q-1)) := by simp [mate,h]

private theorem mate_leave (C : Chain) (q : ℕ) (h : C.flag (q+1)=1) :
    mate C (q,leave C q)=(q+1,enter C (q+1)) := by
  have no : ¬(C.flag q=1 ∧ leave C q=enter C q) := fun hh => distinct_ports _ _ hh.1 h hh.2.symm
  simp [mate,h,no]

private theorem mate_inside (C : Chain) (q u : ℕ) (h : holes C q≤u) :
    mate C (q,u)=(q,interior (holes C q) u) := by
  have noI : ¬(C.flag q=1 ∧ u=enter C q) := by
    rintro ⟨hi,rfl⟩; have := in_lt C hi; omega
  have noO : ¬(C.flag (q+1)=1 ∧ u=leave C q) := by
    rintro ⟨hi,rfl⟩; have := out_lt C hi; omega
  simp [mate,noI,noO]

private theorem interior_facts (h u n : ℕ) (hu : h≤u) (hun : u<n) (par : (n-h)%2=0) :
    h≤interior h u ∧ interior h u<n ∧ interior h (interior h u)=u ∧
    (u+1=interior h u ∨ interior h u+1=u) := by
  unfold interior
  split <;> split <;> omega

/-- The pairing maps every actual slot to exactly one different valid slot,
and pairing twice gives back the input. -/
theorem mate_involution (C : Chain) (x : ℕ×ℕ) (hx : valid C x) :
    valid C (mate C x) ∧ mate C (mate C x)=x ∧ mate C x≠x := by
  obtain ⟨q,u⟩ := x
  obtain ⟨hq,hu⟩ := hx
  change q<C.n at hq; change u<C.sz q at hu
  by_cases i : C.flag q=1 ∧ u=enter C q
  · obtain ⟨hf,rfl⟩ := i
    have ne : q≠0 := by intro z; rw [z,C.first] at hf; omega
    have pos : 0<q := Nat.pos_of_ne_zero ne
    have hprev : q-1<C.n := by omega
    have equal : q-1+1=q := by omega
    have flag' : C.flag (q-1+1)=1 := by rwa [equal]
    rw [mate_enter C _ hf, mate_leave C _ flag',equal]
    exact ⟨⟨hprev,lt_of_lt_of_le (out_lt C flag') (hole_budget C hprev).1⟩,rfl,
     fun bad => by have same := congrArg Prod.fst bad; dsimp at same; omega⟩
  · by_cases o : C.flag (q+1)=1 ∧ u=leave C q
    · obtain ⟨hf,rfl⟩ := o
      have ne : q+1≠C.n := by intro z; rw [z,C.last] at hf; omega
      have hnext : q+1<C.n := by omega
      rw [mate_leave C _ hf,mate_enter C _ hf,show q+1-1=q by omega]
      exact ⟨⟨hnext,lt_of_lt_of_le (in_lt C hf) (hole_budget C hnext).1⟩,rfl,
       fun bad => by have same := congrArg Prod.fst bad; dsimp at same; omega⟩
    · have h := covered_slots C _ _ i o
      obtain ⟨hl,hr,inv,adj⟩ := interior_facts (holes C q) u (C.sz q) h hu (hole_budget C hq).2
      rw [mate_inside _ _ _ h,mate_inside _ _ _ hl,inv]
      exact ⟨⟨hq,hr⟩,rfl,fun bad => by have same := congrArg Prod.snd bad; dsimp at same; omega⟩

/-- The whole collection of forward crossing tiles is exactly one source
per flagged cut, not an unspecified choice of successful crossings. -/
theorem forward_cross_iff (C : Chain) (q u : ℕ) :
    (mate C (q,u)).1=q+1 ↔ C.flag (q+1)=1 ∧ u=leave C q := by
  by_cases i : C.flag q=1 ∧ u=enter C q
  · obtain ⟨hi,rfl⟩ := i
    rw [mate_enter C _ hi]
    constructor
    · intro h; dsimp at h; omega
    · rintro ⟨ho,eq⟩; exact False.elim (distinct_ports C _ hi ho eq)
  · by_cases o : C.flag (q+1)=1 ∧ u=leave C q
    · obtain ⟨ho,rfl⟩ := o; rw [mate_leave C _ ho]; simp [ho]
    · rw [mate_inside _ _ _ (covered_slots C q u i o)]
      simp [o]

/-- Each forward crossing has the genuine neighboring slot allowed by the
turn (increasing vs level/decreasing ramp); each internal edge is a unit step. -/
theorem source_target (C : Chain) (q : ℕ) :
    if q<C.turn then
      enter C (q+1)=leave C q ∨ enter C (q+1)=leave C q+1
    else
      enter C (q+1)=leave C q ∨ enter C (q+1)+1=leave C q := by
  unfold enter leave
  split <;> split <;> split <;> omega

def step (C : Chain) (q i k : ℕ) : Prop :=
  if q<C.turn then k=i ∨ k=i+1 else k=i ∨ k+1=i

def neighbor (C : Chain) (x y : ℕ×ℕ) : Prop :=
  (x.1=y.1 ∧ (x.2+1=y.2 ∨ y.2+1=x.2)) ∨
  (y.1=x.1+1 ∧ step C x.1 x.2 y.2) ∨
  (x.1=y.1+1 ∧ step C y.1 y.2 x.2)

theorem mate_neighbor (C : Chain) (x : ℕ×ℕ) (hx : valid C x) : neighbor C x (mate C x) := by
  obtain ⟨q,u⟩ := x
  obtain ⟨hq,hu⟩ := hx
  change q<C.n at hq; change u<C.sz q at hu
  by_cases i : C.flag q=1 ∧ u=enter C q
  · obtain ⟨hf,rfl⟩ := i
    have ne : q≠0 := by intro z; rw [z,C.first] at hf; omega
    have he : q-1+1=q := by omega
    rw [mate_enter C _ hf]
    right; right
    refine ⟨he.symm,?_⟩
    have h : step C (q-1) (leave C (q-1)) (enter C (q-1+1)) := source_target C (q-1)
    simpa only [he] using h
  · by_cases o : C.flag (q+1)=1 ∧ u=leave C q
    · obtain ⟨hf,rfl⟩ := o
      rw [mate_leave C _ hf]; exact Or.inr (Or.inl ⟨rfl,source_target C q⟩)
    · have h := covered_slots C _ _ i o
      have adj := (interior_facts (holes C q) u (C.sz q) h hu (hole_budget C hq).2).2.2.2
      rw [mate_inside _ _ _ h]; exact .inl ⟨rfl,adj⟩

#print axioms mate_neighbor
#print axioms mate_involution
#print axioms forward_cross_iff
#print axioms source_target
end RectangleWires
