import CutProduct
import Path

/-! Exact local geometry, including arbitrary patterns of holes on real
down-right coordinate segments; the abstract path search is now connected
to sets of actual physical dominoes. -/
namespace RectangleLine
open RectangleExact RectangleResidual RectangleEnumeration RectanglePath

/-- A true bit is the site already occupied by a straight tile. -/
def mask : ℕ → ℕ → List Bool → Finset Cell
 | _,_,[] => ∅
 | r,c,true::xs => mask (r+1) (c+1) xs
 | r,c,false::xs => insert (r,c) (mask (r+1) (c+1) xs)

theorem within {r c xs p} (h : p∈mask r c xs) : r≤p.1 ∧ c≤p.2 := by
  induction xs generalizing r c with
  | nil => simp [mask] at h
  | cons f fs ih =>
    cases f
    · rw [mask,Finset.mem_insert] at h
      rcases h with rfl|hx
      · simp
      · have z := ih hx; omega
    · unfold mask at h
      have z := ih h; omega

private theorem front_forced {V : Finset Cell} {S : Matching} {r c : ℕ}
    (ph : Physical V S) (allD : ∀e∈S,e=dEdge e.1) (p : (r,c)∈V)
    (low : ∀q∈V,r≤q.1) : dEdge (r,c)∈S := by
  obtain ⟨e,⟨he,ht⟩,_⟩ := ph.2 _ p
  have eq := allD _ he
  rcases ht with start|last
  · exact (eq.trans (congrArg dEdge start)) ▸ he
  · have coords := (congrArg Prod.snd eq).symm.trans last
    have less := congrArg Prod.fst coords
    have more := low e.1 (ph.1 e he).1
    dsimp [dEdge] at less
    omega

private theorem pair_step (r c : ℕ) (V : Finset Cell) (lt : ∀q∈V,r+2≤q.1) :
    closed (insert (r,c) (insert (r+1,c+1) V)) ↔ closed V := by
  let p : Cell := (r,c)
  let q : Cell := (r+1,c+1)
  let W := insert p (insert q V)
  let e := dEdge p
  have pn : p∉V := by intro hp; have := lt p hp; change r+2≤r at this; omega
  have qn : q∉V := by intro hq; have := lt q hq; change r+2≤r+1 at this; omega
  have neq : p≠q := by simp [p,q]
  have erase : deleteEnds W e=V := by
    change ((insert p (insert q V)).erase p).erase q=V
    simp [pn,qn,neq]
  have low (x : Cell) (hx : x∈W) : r≤x.1 := by
    rcases Finset.mem_insert.mp hx with rfl|ht
    · simp [p]
    rcases Finset.mem_insert.mp ht with rfl|hi
    · simp [q]
    · have := lt x hi; omega
  change closed W ↔ _
  rw [← diagonal_solution_iff,← diagonal_solution_iff]
  constructor
  · rintro ⟨S,ph,diag⟩
    have h := front_forced ph diag (show (r,c)∈W from Finset.mem_insert_self ..) low
    have pr := delete_edge ph h
    change Physical (deleteEnds W e) (S.erase e) at pr
    rw [erase] at pr
    exact ⟨_,pr,fun f hf => diag f (Finset.mem_erase.mp hf).2⟩
  · rintro ⟨S,ph,diag⟩
    have edge : e∈pool W := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_insert_self ..,Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩,
        Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
    refine ⟨insert e S,restore_edge edge (erase.symm ▸ ph),?_⟩
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl|hs
    · rfl
    · exact diag f hs

private theorem isolated (r c : ℕ) (V : Finset Cell) (gap : ∀q∈V,r+2≤q.1) :
    ¬closed (insert (r,c) V) := by
  rw [← diagonal_solution_iff]
  rintro ⟨S,ph,ds⟩
  have ir : dEdge (r,c)∈S := front_forced ph ds (Finset.mem_insert_self ..) (by
    intro q hq; rcases Finset.mem_insert.mp hq with rfl|hv
    · exact le_rfl
    · have t := gap q hv; omega)
  have bad := (ph.1 _ ir).2.1
  rcases Finset.mem_insert.mp bad with eq|uq
  · have u := congrArg Prod.fst eq; dsimp [dEdge] at u; omega
  · have u := gap _ uq; change r+2≤r+1 at u; omega

/-- Diagonal perfect matchings of the actual remaining segment are in exact
bijection with the unique-or-empty bit-cover; no unimplemented interval model. -/
theorem mask_closed (r c : ℕ) (xs : List Bool) :
    closed (mask r c xs) ↔ scan false xs=some false := by
  cases xs with
  | nil => simp [mask,closed,scan]
  | cons h xs =>
    cases h
    · cases xs with
      | nil =>
        have h := isolated r c ∅ (by simp)
        simpa [mask,scan] using h
      | cons k ys =>
        cases k
        · rw [mask,mask,pair_step r c _ (fun _ h=> (within h).1)]
          exact mask_closed (r+2) (c+2) ys
        · have h := isolated r c (mask (r+2) (c+2) ys) (fun _ h => (within h).1)
          simpa [mask,scan] using h
    · exact mask_closed (r+1) (c+1) xs
termination_by xs.length

theorem physical_interval (r c : ℕ) (xs : List Bool) :
    (∃! S : Matching, Physical (mask r c xs) S ∧ straightSet S=∅) ↔
      (∃! word, cover false xs word=true) := by
  rw [unique_cover,←mask_closed r c]
  constructor
  · rintro ⟨S,⟨ph,st⟩,_⟩
    have co := RectangleAssembly.extract ph
    have same : RectangleAssembly.free (mask r c xs) (straightSet S)=mask r c xs := by
      simp [st,RectangleAssembly.free,RectangleAssembly.occupied]
    exact same ▸ co.2
  · exact shots_uniq

#print axioms mask_closed
#print axioms physical_interval
end RectangleLine
