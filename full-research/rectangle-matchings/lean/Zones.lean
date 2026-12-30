import Factors
import Mathlib.Data.Fintype.Sum
namespace RectangleZones
open RectangleExact RectangleRows RectangleTriple RectangleLinewise

/-- For height 4t there are t ramp triples and t-1 free even diagonals at
either corner, plus k+1 level plateau paths. Every tag is distinct. -/
abbrev Id (t k : ℕ) := (Fin t ⊕ Fin (t-1)) ⊕ (Fin (k+1) ⊕ (Fin t ⊕ Fin (t-1)))

def zone {t k} : Id t k → ℤ → Prop
 | .inl (.inl h),d => 4*(h.val:ℤ)+1≤d+4*t ∧ d+4*t≤4*h+3
 | .inl (.inr h),d => d+4*t=4*(h.val:ℤ)+4
 | .inr (.inl v),d => d=v.val
 | .inr (.inr (.inl h)),d => 4*(h.val:ℤ)+1≤4*t+k-d ∧ 4*t+k-d≤4*h+3
 | .inr (.inr (.inr h)),d => 4*t+k-d=4*(h.val:ℤ)+4

instance {t k} (z : Id t k) (d : ℤ) : Decidable (zone z d) := by
  rcases z with (v|v)|(v|(v|v)) <;> unfold zone <;> infer_instance

def piece {t k} (v : Id t k) := (board (4*t) (4*t+k)).filter (fun p => zone v (level p))

theorem zone_unique {t k} (pos : 0<t) {z v : Id t k} {d : ℤ} (z' : zone z d) (v' : zone v d) : z=v := by
  rcases z with (⟨a,ha⟩|⟨a,ha⟩)|(⟨a,ha⟩|(⟨a,ha⟩|⟨a,ha⟩)) <;>
   rcases v with (⟨b,hb⟩|⟨b,hb⟩)|(⟨b,hb⟩|(⟨b,hb⟩|⟨b,hb⟩)) <;>
   simp only [zone] at z' v' <;>
   simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq, reduceCtorEq] <;> omega

theorem zone_covers {t k : ℕ} {d : ℤ} (pos : 0<t) (l : -4*(t:ℤ)<d) (r : d<4*t+k) :
    ∃ z : Id t k, zone z d := by
  by_cases left : d<0
  · let n := (d+4*t).toNat
    have ne : (n:ℤ)=d+4*t := by dsimp [n]; omega
    by_cases z : n%4=0
    · refine ⟨.inl (.inr ⟨n/4-1,by omega⟩),?_⟩
      change d+4*t=4*((n/4-1:ℕ):ℤ)+4
      omega
    · refine ⟨.inl (.inl ⟨n/4,by omega⟩),?_⟩
      change 4*((n/4:ℕ):ℤ)+1≤_ ∧ _≤4*((n/4:ℕ):ℤ)+3
      omega
  by_cases center : d≤k
  · exact ⟨.inr (.inl ⟨d.toNat,by omega⟩),by change d=(d.toNat:ℤ); omega⟩
  · let n := (4*t+k-d).toNat
    have ne : (n:ℤ)=4*t+k-d := by dsimp [n]; omega
    by_cases z : n%4=0
    · refine ⟨.inr (.inr (.inr ⟨n/4-1,by omega⟩)),?_⟩
      change 4*t+k-d=4*((n/4-1:ℕ):ℤ)+4
      omega
    · refine ⟨.inr (.inr (.inl ⟨n/4,by omega⟩)),?_⟩
      change 4*((n/4:ℕ):ℤ)+1≤_ ∧ _≤4*((n/4:ℕ):ℤ)+3
      omega

theorem piece_cover (t k : ℕ) (pos : 0<t) :
    Finset.univ.biUnion (piece (t:=t) (k:=k))=board (4*t) (4*t+k) := by
  ext p
  constructor
  · intro h; obtain ⟨_,_,hm⟩ := Finset.mem_biUnion.mp h; exact (Finset.mem_filter.mp hm).1
  · intro hp
    have bounds := Finset.mem_product.mp hp
    have row := Finset.mem_range.mp bounds.1
    have col := Finset.mem_range.mp bounds.2
    obtain ⟨z,hz⟩ := zone_covers (k:=k) (d:=level p) pos
      (by dsimp [level,RectangleMatchings.level]; omega) (by dsimp [level,RectangleMatchings.level]; omega)
    exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hp,hz⟩⟩

theorem piece_disj {t k} (pos : 0<t) {z v : Id t k} (ne : z≠v) : Disjoint (piece z) (piece v) := by
  apply Finset.disjoint_left.mpr
  intro p pz pv
  exact ne (zone_unique pos (Finset.mem_filter.mp pz).2 (Finset.mem_filter.mp pv).2)

theorem bm (a b : ℕ) (p : Cell) : p∈board a b ↔ p.1<a ∧ p.2<b := by
  constructor
  · intro h; have z:=Finset.mem_product.mp h; exact ⟨Finset.mem_range.mp z.1,Finset.mem_range.mp z.2⟩
  · intro h; exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h.1,Finset.mem_range.mpr h.2⟩

theorem left_row {a b n} (ha : a≤b) (hn : n≤a) (p : Cell) :
    p∈row (a-n) 0 n ↔ p∈board a b ∧ level p=(n:ℤ)-a := by
  obtain ⟨r,c⟩ := p
  rw [mem_row,bm]
  simp only [coord,zero_add,Prod.mk.injEq,level,RectangleMatchings.level]
  constructor
  · rintro ⟨i,hi,hx,hy⟩; omega
  · intro h; exact ⟨c,by omega,by omega,rfl⟩

theorem right_row {a b n} (ha : a≤b) (hn : n≤a) (p : Cell) :
    p∈row 0 (b-n) n ↔ p∈board a b ∧ level p=(b:ℤ)-n := by
  obtain ⟨r,c⟩ := p
  rw [mem_row,bm]
  simp only [coord,zero_add,Prod.mk.injEq,level,RectangleMatchings.level]
  constructor
  · rintro ⟨i,hi,hx,hy⟩; omega
  · intro h; exact ⟨r,by omega,rfl,by omega⟩

theorem middle_row {a b v} (h : v+a≤b) (p : Cell) :
    p∈row 0 v a ↔ p∈board a b ∧ level p=(v:ℤ) := by
  obtain ⟨r,c⟩ := p
  rw [mem_row,bm]
  simp only [coord,zero_add,Prod.mk.injEq,level,RectangleMatchings.level]
  constructor
  · rintro ⟨i,hi,hx,hy⟩; omega
  · intro t; exact ⟨r,by omega,rfl,by omega⟩

#print axioms zone_unique
#print axioms piece_cover
end RectangleZones
