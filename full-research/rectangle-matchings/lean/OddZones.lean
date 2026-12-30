import Zones
namespace RectangleOddZones
open RectangleExact RectangleRows RectangleTriple RectangleLinewise

abbrev Id (t ε s : ℕ) := (Fin (t+ε) ⊕ Fin t) ⊕ (Fin (s-ε) ⊕ (Fin (t+ε) ⊕ Fin t))

def zone {t ε s} : Id t ε s → ℤ → Prop
 | .inl (.inl h),d => 4*(h.val:ℤ)+1≤d+(4*(t:ℤ)+2*ε+1) ∧ d+(4*(t:ℤ)+2*ε+1)≤4*h+3
 | .inl (.inr h),d => d+(4*(t:ℤ)+2*ε+1)=4*(h.val:ℤ)+4
 | .inr (.inl v),d => (ε:ℤ)+2*v.val≤d ∧ d≤(ε:ℤ)+2*v.val+1
 | .inr (.inr (.inl h)),d => 4*(h.val:ℤ)+1≤(4*(t:ℤ)+2*ε+2*s)-d ∧ (4*(t:ℤ)+2*ε+2*s)-d≤4*h+3
 | .inr (.inr (.inr h)),d => (4*(t:ℤ)+2*ε+2*s)-d=4*(h.val:ℤ)+4

instance {t ε s} (z : Id t ε s) (d : ℤ) : Decidable (zone z d) := by
  rcases z with (v|v)|(v|(v|v)) <;> unfold zone <;> infer_instance

def piece {t ε s} (v : Id t ε s) := (board (4*t+2*ε+1) (4*t+2*ε+2*s)).filter (fun p => zone v (level p))

theorem zone_unique {t ε s} (bit : ε≤1) (pos : 0<s) {z v : Id t ε s} {d : ℤ} (z' : zone z d) (v' : zone v d) : z=v := by
  rcases z with (⟨a,ha⟩|⟨a,ha⟩)|(⟨a,ha⟩|(⟨a,ha⟩|⟨a,ha⟩)) <;>
   rcases v with (⟨b,hb⟩|⟨b,hb⟩)|(⟨b,hb⟩|(⟨b,hb⟩|⟨b,hb⟩)) <;>
   simp only [zone] at z' v' <;>
   simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.mk.injEq, reduceCtorEq] <;> omega

theorem zone_covers {t ε s : ℕ} {d : ℤ} (bit : ε≤1) (_pos : 0<s) (l : -(4*(t:ℤ)+2*ε+1)<d) (r : d<(4*(t:ℤ)+2*ε+2*s)) :
    ∃ z : Id t ε s, zone z d := by
  by_cases left : d<(ε:ℤ)
  · let n := (d+(4*(t:ℤ)+2*ε+1)).toNat
    have ne : (n:ℤ)=d+(4*(t:ℤ)+2*ε+1) := by dsimp [n]; omega
    by_cases z : n%4=0
    · refine ⟨.inl (.inr ⟨n/4-1,by omega⟩),?_⟩
      change d+(4*(t:ℤ)+2*ε+1)=4*((n/4-1:ℕ):ℤ)+4
      omega
    · refine ⟨.inl (.inl ⟨n/4,by omega⟩),?_⟩
      change 4*((n/4:ℕ):ℤ)+1≤_ ∧ _≤4*((n/4:ℕ):ℤ)+3
      omega
  by_cases center : d<2*(s:ℤ)-ε
  · refine ⟨.inr (.inl ⟨(d-ε).toNat/2,by omega⟩),?_⟩
    dsimp [zone]; omega
  · let n := ((4*(t:ℤ)+2*ε+2*s)-d).toNat
    have ne : (n:ℤ)=(4*(t:ℤ)+2*ε+2*s)-d := by dsimp [n]; omega
    by_cases z : n%4=0
    · refine ⟨.inr (.inr (.inr ⟨n/4-1,by omega⟩)),?_⟩
      change (4*(t:ℤ)+2*ε+2*s)-d=4*((n/4-1:ℕ):ℤ)+4
      omega
    · refine ⟨.inr (.inr (.inl ⟨n/4,by omega⟩)),?_⟩
      dsimp [zone]; omega

theorem piece_cover (t ε s : ℕ) (bit : ε≤1) (pos : 0<s) :
    Finset.univ.biUnion (piece (t:=t) (ε:=ε) (s:=s))=board (4*t+2*ε+1) (4*t+2*ε+2*s) := by
  ext p
  constructor
  · intro h; obtain ⟨_,_,hm⟩ := Finset.mem_biUnion.mp h; exact (Finset.mem_filter.mp hm).1
  · intro hp
    obtain ⟨row,col⟩ := (RectangleZones.bm ..).mp hp
    obtain ⟨z,hz⟩ := zone_covers (t:=t) (s:=s) (d:=level p) bit pos
      (by dsimp [level,RectangleMatchings.level]; omega) (by dsimp [level,RectangleMatchings.level]; omega)
    exact Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ _,Finset.mem_filter.mpr ⟨hp,hz⟩⟩

theorem piece_disj {t ε s} (bit : ε≤1) (pos : 0<s) {z v : Id t ε s} (ne : z≠v) : Disjoint (piece z) (piece v) := by
  apply Finset.disjoint_left.mpr
  intro p pz pv
  exact ne (zone_unique bit pos (Finset.mem_filter.mp pz).2 (Finset.mem_filter.mp pv).2)

#print axioms piece_cover
end RectangleOddZones
