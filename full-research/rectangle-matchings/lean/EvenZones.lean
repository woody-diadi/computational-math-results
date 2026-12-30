import Zones
import Mathlib.Data.Fintype.Sum
namespace RectangleEvenZones
open RectangleExact RectangleRows RectangleTriple RectangleLinewise

abbrev Id (t : ℕ) := (Fin t ⊕ Fin t) ⊕ (Unit ⊕ (Fin t ⊕ Fin t))

def zone {t} (k : ℕ) : Id t → ℤ → Prop
 | .inl (.inl h),d => 4*(h.val:ℤ)+1≤d+(4*(t:ℤ)+2) ∧ d+(4*(t:ℤ)+2)≤4*h+3
 | .inl (.inr h),d => d+(4*(t:ℤ)+2)=4*(h.val:ℤ)+4
 | .inr (.inl _),d => -1≤d ∧ d≤(k:ℤ)+1
 | .inr (.inr (.inl h)),d => 4*(h.val:ℤ)+1≤(4*(t:ℤ)+2+k)-d ∧ (4*(t:ℤ)+2+k)-d≤4*h+3
 | .inr (.inr (.inr h)),d => (4*(t:ℤ)+2+k)-d=4*(h.val:ℤ)+4

instance {t k} (z : Id t) (d : ℤ) : Decidable (zone k z d) := by
  rcases z with (v|v)|(v|(v|v)) <;> unfold zone <;> infer_instance

def piece {t} (k : ℕ) (v : Id t) := (board (4*t+2) (4*t+2+k)).filter (fun p => zone k v (level p))

theorem zone_unique {t k} {z v : Id t} {d : ℤ} (z' : zone k z d) (v' : zone k v d) : z=v := by
  rcases z with (⟨a,ha⟩|⟨a,ha⟩)|(_k|(⟨a,ha⟩|⟨a,ha⟩)) <;>
   rcases v with (⟨b,hb⟩|⟨b,hb⟩)|(_l|(⟨b,hb⟩|⟨b,hb⟩)) <;>
   simp only [zone] at z' v' <;>
   simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq, reduceCtorEq, Subsingleton.elim] <;> omega

theorem zone_covers {t k : ℕ} {d : ℤ} (l : -(4*(t:ℤ)+2)<d) (r : d<(4*(t:ℤ)+2+k)) :
    ∃ z : Id t, zone k z d := by
  by_cases left : d< -1
  · let n := (d+(4*(t:ℤ)+2)).toNat
    have ne : (n:ℤ)=d+(4*(t:ℤ)+2) := by dsimp [n]; omega
    by_cases z : n%4=0
    · refine ⟨.inl (.inr ⟨n/4-1,by omega⟩),?_⟩
      change d+(4*(t:ℤ)+2)=4*((n/4-1:ℕ):ℤ)+4
      omega
    · refine ⟨.inl (.inl ⟨n/4,by omega⟩),?_⟩
      change 4*((n/4:ℕ):ℤ)+1≤_ ∧ _≤4*((n/4:ℕ):ℤ)+3
      omega
  by_cases center : d≤(k:ℤ)+1
  · exact ⟨.inr (.inl ()),by dsimp [zone]; omega⟩
  · let n := ((4*(t:ℤ)+2+k)-d).toNat
    have ne : (n:ℤ)=(4*(t:ℤ)+2+k)-d := by dsimp [n]; omega
    by_cases z : n%4=0
    · refine ⟨.inr (.inr (.inr ⟨n/4-1,by omega⟩)),?_⟩
      change (4*(t:ℤ)+2+k)-d=4*((n/4-1:ℕ):ℤ)+4
      omega
    · refine ⟨.inr (.inr (.inl ⟨n/4,by omega⟩)),?_⟩
      change 4*((n/4:ℕ):ℤ)+1≤_ ∧ _≤4*((n/4:ℕ):ℤ)+3
      omega

theorem piece_cover (t k : ℕ) :
    Finset.univ.biUnion (piece (t:=t) k)=board (4*t+2) (4*t+2+k) := by
  ext p
  constructor
  · intro h; obtain ⟨_,_,hm⟩ := Finset.mem_biUnion.mp h; exact (Finset.mem_filter.mp hm).1
  · intro hp
    have bounds := Finset.mem_product.mp hp
    have row := Finset.mem_range.mp bounds.1
    have col := Finset.mem_range.mp bounds.2
    obtain ⟨z,hz⟩ := zone_covers (t:=t) (k:=k) (d:=level p)
      (by dsimp [level,RectangleMatchings.level]; omega) (by dsimp [level,RectangleMatchings.level]; omega)
    exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hp,hz⟩⟩

theorem piece_disj {t k} {z v : Id t} (ne : z≠v) : Disjoint (piece k z) (piece k v) := by
  apply Finset.disjoint_left.mpr
  intro p pz pv
  exact ne (zone_unique (Finset.mem_filter.mp pz).2 (Finset.mem_filter.mp pv).2)


#print axioms piece_cover
end RectangleEvenZones
