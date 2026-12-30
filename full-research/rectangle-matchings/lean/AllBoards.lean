import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card

/-! A verified exact minimum-and-count algorithm on *any* labelled finite subboard.
This module gives an unconditional physical-edge specification, not merely numbers
from a proposed product formula. Its exhaustive subset algorithm need not be fast.
It does NOT establish the paper's all-rectangle closed-form evaluations. -/
namespace RectangleExact

abbrev Cell := ℕ × ℕ
abbrev Edge := Cell × Cell
abbrev Matching := Finset Edge

/-- The unique left-to-right or downwards orientation for an actual unordered
H, V or down-right edge. Opposite orientations are not alternative matches. -/
def Fwd (p q : Cell) : Prop :=
 (p.1=q.1 ∧ p.2+1=q.2) ∨ (p.1+1=q.1 ∧ p.2=q.2) ∨ (p.1+1=q.1 ∧ p.2+1=q.2)
instance (p q : Cell) : Decidable (Fwd p q) := by unfold Fwd; infer_instance
theorem fwd_asymm {p q} (h : Fwd p q) : ¬ Fwd q p := by
  unfold Fwd at *; omega

def Touch (e : Edge) (p : Cell) : Prop := e.1=p ∨ e.2=p
instance (e : Edge) (p : Cell) : Decidable (Touch e p) := by unfold Touch; infer_instance

def pool (V : Finset Cell) : Finset Edge := (V.product V).filter (fun e => Fwd e.1 e.2)

def Physical (V : Finset Cell) (S : Matching) : Prop :=
 (∀ e ∈ S, e.1 ∈ V ∧ e.2 ∈ V ∧ Fwd e.1 e.2) ∧
 (∀ p ∈ V, ∃! e, e ∈ S ∧ Touch e p)

def solutions (V : Finset Cell) : Finset Matching :=
 (pool V).powerset.filter (fun S => ∀ p ∈ V, (S.filter (fun e => Touch e p)).card=1)

private theorem exactlyOne (S : Matching) (p : Cell) :
   (S.filter (fun e => Touch e p)).card=1 ↔ ∃! e, e∈S ∧ Touch e p := by
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨e,he⟩
    have mem : e ∈ S.filter (Touch · p) := by rw [he]; simp
    refine ⟨e,Finset.mem_filter.mp mem,?_⟩
    intro f hf
    have hf' : f ∈ S.filter (Touch · p) := Finset.mem_filter.mpr hf
    rw [he] at hf'
    exact Finset.mem_singleton.mp hf'
  · rintro ⟨e,he,hu⟩
    refine ⟨e,?_⟩
    ext f
    simp only [Finset.mem_filter,Finset.mem_singleton]
    exact ⟨hu f,fun eq => eq.symm ▸ he⟩

@[simp] theorem mem_solutions (V : Finset Cell) (S : Matching) :
    S∈solutions V ↔ Physical V S := by
  unfold solutions Physical
  simp only [Finset.mem_filter,Finset.mem_powerset,exactlyOne]
  apply and_congr_left
  intro _
  constructor
  · intro hh e he
    obtain ⟨hv,hf⟩ := Finset.mem_filter.mp (hh he)
    exact ⟨(Finset.mem_product.mp hv).1,(Finset.mem_product.mp hv).2,hf⟩
  · intro hh e he
    obtain ⟨hp,hq,hf⟩ := hh e he
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,hf⟩

def cost (S : Matching) : ℕ :=
 (S.filter (fun e => e.1.1=e.2.1 ∨ e.1.2=e.2.2)).card

def fibre (V : Finset Cell) (m : ℕ) :=
 (solutions V).filter (fun S => cost S=m)

/-- Independent semantic witness type for a labelled matching with m straight edges. -/
abbrev Witness (V : Finset Cell) (m : ℕ) := {S : Matching // Physical V S ∧ cost S=m}

private theorem mem_fibre (V : Finset Cell) (m : ℕ) (S : Matching) :
    S ∈ fibre V m ↔ Physical V S ∧ cost S=m := by simp [fibre]

instance (V : Finset Cell) (m : ℕ) : Fintype (Witness V m) :=
 Fintype.ofFinset (fibre V m) (mem_fibre V m)

theorem exact_count (V : Finset Cell) (m : ℕ) : (fibre V m).card = Fintype.card (Witness V m) :=
 (Fintype.card_ofFinset (fibre V m) (mem_fibre V m)).symm

def stats (F : Finset Matching) : Option (ℕ × ℕ) :=
 if h : (F.image cost).Nonempty then
   let m := (F.image cost).min' h
   some (m,(F.filter (fun S => cost S=m)).card)
 else none

def optimal (V : Finset Cell) : Option (ℕ × ℕ) := stats (solutions V)

/-- Correctness in *both* directions, including the cardinal of all distinct minimizers. -/
theorem optimal_spec (V : Finset Cell) (m k : ℕ) :
    optimal V = some (m,k) ↔
      (∃ S : Matching, Physical V S ∧ cost S=m) ∧
      (∀ S, Physical V S → m ≤ cost S) ∧ k=Fintype.card (Witness V m) := by
  unfold optimal stats
  split
  next h =>
    let C := (solutions V).image cost
    let lo := C.min' h
    have hlo : lo∈C := C.min'_mem h
    obtain ⟨A,hA,eqA⟩ := Finset.mem_image.mp hlo
    have hAp : Physical V A := (mem_solutions ..).mp hA
    have minS (S : Matching) (hs : Physical V S) : lo≤cost S :=
      C.min'_le _ (Finset.mem_image.mpr ⟨S,(mem_solutions ..).mpr hs,rfl⟩)
    change some (lo,(fibre V lo).card) = _ ↔ _
    constructor
    · intro hmk
      have eq := Option.some.inj hmk
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨⟨A,hAp,eqA⟩, minS,exact_count ..⟩
    · rintro ⟨⟨S,hs,hc⟩,hl,hk⟩
      have meq : m=lo := Nat.le_antisymm (eqA ▸ hl A hAp) (hc ▸ minS S hs)
      rw [meq] at hk ⊢
      rw [hk,exact_count]
  next h =>
    constructor
    · simp
    · rintro ⟨⟨S,hs,_⟩,_,_⟩
      exact False.elim (h ⟨cost S,Finset.mem_image.mpr ⟨S,(mem_solutions ..).mpr hs,rfl⟩⟩)

theorem optimal_none (V : Finset Cell) :
    optimal V=none ↔ ¬ ∃ S, Physical V S := by
  unfold optimal stats
  split
  next h =>
    obtain ⟨_,hx⟩ := h
    obtain ⟨s,hs,_⟩ := Finset.mem_image.mp hx
    simp [(show ∃ S, Physical V S from ⟨s,(mem_solutions ..).mp hs⟩)]
  next h =>
    simp only [true_iff]
    rintro ⟨s,hs⟩
    exact h ⟨cost s,Finset.mem_image.mpr ⟨s,(mem_solutions ..).mpr hs,rfl⟩⟩

def deleteEnds (V : Finset Cell) (e : Edge) : Finset Cell :=
 (V.erase e.1).erase e.2

private theorem mem_delete {p : Cell} {V : Finset Cell} {e : Edge} :
    p ∈ deleteEnds V e ↔ p∈V ∧ ¬Touch e p := by
  simp only [deleteEnds, Finset.mem_erase, Touch, not_or]
  exact ⟨fun ⟨h₂,h₁,hv⟩ => ⟨hv,Ne.symm h₁,Ne.symm h₂⟩,
         fun ⟨hv,h₁,h₂⟩ => ⟨Ne.symm h₂,Ne.symm h₁,hv⟩⟩

private theorem touch_bounded {V : Finset Cell} {S : Matching} (h : Physical V S)
    {e p} (he : e∈S) (ht : Touch e p) : p∈V := by
  obtain ⟨hp,hq,_⟩ := h.1 e he
  rcases ht with rfl|rfl <;> assumption

private theorem unique_edge {V : Finset Cell} {S : Matching} (h : Physical V S)
    {e f p} (he : e∈S) (hf : f∈S) (hp : Touch e p) (hq : Touch f p) : e=f := by
  obtain ⟨q,_,hu⟩ := h.2 p (touch_bounded h he hp)
  exact (hu e ⟨he,hp⟩).trans (hu f ⟨hf,hq⟩).symm

/-- Deleting a genuine edge and both endpoints leaves a matching on the actual residual board. -/
theorem delete_edge {V : Finset Cell} {S : Matching} (h : Physical V S)
    {e : Edge} (he : e∈S) : Physical (deleteEnds V e) (S.erase e) := by
  constructor
  · intro f hf
    obtain ⟨ne,hm⟩ := Finset.mem_erase.mp hf
    obtain ⟨a,b,fw⟩ := h.1 f hm
    refine ⟨mem_delete.mpr ⟨a,?_⟩, mem_delete.mpr ⟨b,?_⟩,fw⟩
    · intro ht; exact ne (unique_edge h hm he (Or.inl rfl) ht)
    · intro ht; exact ne (unique_edge h hm he (Or.inr rfl) ht)
  · intro p hp
    obtain ⟨hv,hn⟩ := mem_delete.mp hp
    obtain ⟨f,⟨hf,ht⟩,hu⟩ := h.2 p hv
    have ne : f≠e := fun eq => hn (eq ▸ ht)
    exact ⟨f,⟨Finset.mem_erase.mpr ⟨ne,hf⟩,ht⟩,
      fun g hg => hu g ⟨(Finset.mem_erase.mp hg.1).2,hg.2⟩⟩

/-- Conversely every matching after deletion extends by the specified genuine edge. -/
theorem restore_edge {V : Finset Cell} {S : Matching} {e : Edge} (he : e∈pool V)
    (h : Physical (deleteEnds V e) S) : Physical V (insert e S) := by
  obtain ⟨hv,fw⟩ := Finset.mem_filter.mp he
  obtain ⟨ep,eq⟩ := Finset.mem_product.mp hv
  constructor
  · intro f hf
    rcases Finset.mem_insert.mp hf with rfl|hm
    · exact ⟨ep,eq,fw⟩
    · obtain ⟨a,b,w⟩ := h.1 f hm
      exact ⟨(mem_delete.mp a).1,(mem_delete.mp b).1,w⟩
  · intro p hp
    by_cases ht : Touch e p
    · refine ⟨e,⟨Finset.mem_insert_self ..,ht⟩,?_⟩
      rintro f ⟨hin,hit⟩
      rcases Finset.mem_insert.mp hin with rfl|hf
      · rfl
      · exact False.elim ((mem_delete.mp (touch_bounded h hf hit)).2 ht)
    · obtain ⟨f,⟨hm,hf⟩,hu⟩ := h.2 p (mem_delete.mpr ⟨hp,ht⟩)
      refine ⟨f,⟨Finset.mem_insert_of_mem hm,hf⟩,?_⟩
      rintro g ⟨hin,hit⟩
      rcases Finset.mem_insert.mp hin with rfl|hg
      · exact False.elim (ht hit)
      · exact hu g ⟨hg,hit⟩

/-- Exact branching recurrence for arbitrary finite subboards; the owner of
the pivot is unique, so different edge branches cannot duplicate a matching. -/
theorem branch_at (V : Finset Cell) (p : Cell) (hp : p∈V) :
    solutions V = ((pool V).filter (Touch · p)).biUnion
      (fun e => (solutions (deleteEnds V e)).image (fun T => insert e T)) := by
  ext S
  rw [mem_solutions,Finset.mem_biUnion]
  constructor
  · intro h
    obtain ⟨e,⟨he,ht⟩,_⟩ := h.2 p hp
    obtain ⟨a,b,fw⟩ := h.1 e he
    have valid : e ∈ pool V := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨a,b⟩,fw⟩
    exact ⟨e,Finset.mem_filter.mpr ⟨valid,ht⟩,
      Finset.mem_image.mpr ⟨S.erase e,(mem_solutions ..).mpr (delete_edge h he),Finset.insert_erase he⟩⟩
  · rintro ⟨e,he,hi⟩
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hi
    exact restore_edge (Finset.mem_filter.mp he).1 ((mem_solutions ..).mp hT)

theorem branches_unique {V : Finset Cell} {p : Cell} {S : Matching} {e f : Edge}
    (he : e∈(pool V).filter (Touch · p)) (hf : f∈(pool V).filter (Touch · p))
    (x : S ∈ (solutions (deleteEnds V e)).image (fun T => insert e T))
    (y : S ∈ (solutions (deleteEnds V f)).image (fun T => insert f T)) : e=f := by
  obtain ⟨T,hT,hTx⟩ := Finset.mem_image.mp x
  obtain ⟨Q,_,hQy⟩ := Finset.mem_image.mp y
  have h : Physical V S := hTx ▸ restore_edge (Finset.mem_filter.mp he).1 ((mem_solutions ..).mp hT)
  exact unique_edge h (hTx ▸ Finset.mem_insert_self ..) (hQy ▸ Finset.mem_insert_self ..)
    (Finset.mem_filter.mp he).2 (Finset.mem_filter.mp hf).2

def board (a b : ℕ) : Finset Cell := (Finset.range a).product (Finset.range b)

/-- Enumerate by deletion rather than testing every subset of all possible edges.
Order may repeat vertices and may include vertices outside the board. -/
def viaOrder : List Cell → Finset Cell → Finset Matching
  | [], V => if V=∅ then {∅} else ∅
  | p::ps, V => if p∈V then
      ((pool V).filter (Touch · p)).biUnion (fun e =>
        (viaOrder ps (deleteEnds V e)).image (fun T => insert e T))
    else viaOrder ps V

private theorem solutions_empty : solutions ∅ = {∅} := by
  simp [solutions,pool]

theorem viaOrder_correct (order : List Cell) (V : Finset Cell)
    (covers : ∀ p ∈ V, p∈order) : viaOrder order V=solutions V := by
  induction order generalizing V with
  | nil =>
    have z : V=∅ := by
      ext p
      simp only [Finset.not_mem_empty, iff_false]
      intro hp
      exact List.not_mem_nil (covers p hp)
    simp [z,viaOrder,solutions_empty]
  | cons p ps ih =>
    by_cases hp : p ∈ V
    · rw [viaOrder,if_pos hp,branch_at V p hp]
      apply Finset.biUnion_congr rfl
      intro e he
      have ht := (Finset.mem_filter.mp he).2
      have cov : ∀ x ∈ deleteEnds V e, x ∈ ps := by
        intro x hx
        obtain ⟨hv,hn⟩ := mem_delete.mp hx
        rcases List.mem_cons.mp (covers x hv) with rfl|hxs
        · exact False.elim (hn ht)
        · exact hxs
      rw [ih _ cov]
    · rw [viaOrder,if_neg hp]
      apply ih
      intro x hx
      rcases List.mem_cons.mp (covers x hx) with rfl|hxs
      · exact False.elim (hp hx)
      · exact hxs

def raster (a b : ℕ) : List Cell :=
  (List.range a).flatMap (fun (r : ℕ) => (List.range b).map (fun c => (r,c)))

private theorem board_coverage (a b : ℕ) (p : Cell) (hp : p∈board a b) : p∈raster a b := by
  obtain ⟨r,c⟩ := p
  obtain ⟨hr,hc⟩ := Finset.mem_product.mp hp
  exact List.mem_flatMap.mpr ⟨r,List.mem_range.mpr (Finset.mem_range.mp hr),
    List.mem_map.mpr ⟨c,List.mem_range.mpr (Finset.mem_range.mp hc),rfl⟩⟩

/-- A direct, executable rectangle algorithm that returns both optimum and count. -/
def orderedOptimal (a b : ℕ) : Option (ℕ×ℕ) := stats (viaOrder (raster a b) (board a b))

theorem orderedOptimal_spec (a b m k : ℕ) :
    orderedOptimal a b=some (m,k) ↔
      (∃ S : Matching, Physical (board a b) S ∧ cost S=m) ∧
      (∀ S, Physical (board a b) S → m ≤ cost S) ∧
      k=Fintype.card (Witness (board a b) m) := by
  rw [orderedOptimal,viaOrder_correct _ _ (board_coverage a b)]
  exact optimal_spec .. 

#print axioms orderedOptimal_spec
#print axioms branch_at
#print axioms branches_unique
#print axioms optimal_spec
#print axioms optimal_none
end RectangleExact
