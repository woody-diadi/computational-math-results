import EvenZones
import ZoneFlags
namespace RectangleEvenFlags
open RectangleExact RectangleEvenZones RectangleCutCounts RectangleMatchings RectangleProduct RectangleCutProduct
open RectangleEnumeration

/-- Every single obligatory crossing stays inside one explicit piece. -/
theorem odd_zone {t k : ℕ} (d : ℤ) (leftBd : -(4*(t:ℤ)+2)<d)
    (rightBd : d+1<(4*(t:ℤ)+2+k))
    (odd : (cells (4*t+2) (4*t+2+k)).countP (leftOf d)%2=1) :
    ∃ z : Id t,zone k z d ∧ zone k z (d+1) := by
  let a:=(4*t+2)
  let b:=(4*t+2+k)
  have pa : 0<a := by dsimp [a]; omega
  have ord : a≤b := by dsimp [a,b]; omega
  have obs {n : ℕ} (nr : (n:ℤ)-(a:ℤ)=d) : pref a b n%2=1 := by
    unfold pref; rw [nr]; exact odd
  by_cases neg : d< -1
  · let n:=(d+(4*(t:ℤ)+2)).toNat
    have v : (n:ℤ)=d+(4*(t:ℤ)+2) := by dsimp [n]; omega
    have rn : (n:ℤ)-(a:ℤ)=d := by dsimp [a]; push_cast; omega
    have bound : n≤a-1 := by dsimp [a]; omega
    have g:=obs rn
    rw [left_triangle pa ord bound] at g
    have res := RectangleZoneFlags.tri_odd_residues g
    refine ⟨.inl (.inl ⟨n/4,by omega⟩),?_,?_⟩ <;> change _ ∧ _ <;> dsimp only [zone] <;> omega
  by_cases middleD : d≤(k:ℤ)
  · exact ⟨.inr (.inl ()),by dsimp [zone]; omega,by dsimp [zone]; omega⟩
  · let q:=((4*(t:ℤ)+2+k)-d-1).toNat
    have v : (q:ℤ)=(4*(t:ℤ)+2+k)-d-1 := by dsimp [q]; omega
    have upper : q≤a-1 := by dsimp [a]; omega
    have rn : ((a+b-1-q:ℕ):ℤ)-(a:ℤ)=d := by dsimp [b,a]; omega
    have oddP:=obs rn
    have triQ:=right_triangle pa ord upper
    have ab : a*b=2*((2*t+1)*b) := by dsimp [a]; ring
    rw [ab] at triQ
    have h : tri q%2=1 := by omega
    have res:=RectangleZoneFlags.tri_odd_residues h
    refine ⟨.inr (.inr (.inl ⟨q/4,by omega⟩)),?_,?_⟩ <;> dsimp [zone] <;> omega

theorem every_optimal_edge {t k} {M : Matching}
    (w : M∈winners (board (4*t+2) (4*t+2+k))) {e : Edge} (he : e∈M) :
    ∃z : Id t,e.1∈piece k z ∧ e.2∈piece k z := by
  have hp:=(win_iff.mp w).1
  obtain ⟨ep,eq,fw⟩:=hp.1 e he
  have bound {p : RectangleExact.Cell} (h : p∈board (4*t+2) (4*t+2+k)) :
      -(4*(t:ℤ)+2)<level p ∧ level p<(4*(t:ℤ)+2+k) := by
    obtain ⟨x,y⟩:=Finset.mem_product.mp h
    have rr:=Finset.mem_range.mp x; have cc:=Finset.mem_range.mp y
    unfold level; omega
  obtain ⟨i₁,i₂⟩:=bound ep
  obtain ⟨j₁,j₂⟩:=bound eq
  have nearby : level e.1=level e.2 ∨ level e.1+1=level e.2 ∨ level e.2+1=level e.1 := by
    unfold Fwd at fw; unfold level; omega
  have area : ((4*t+2)*(4*t+2+k))%2=0 := by
    have ar : (4*t+2)*(4*t+2+k)=2*((2*t+1)*(4*t+2+k)) := by ring
    rw [ar]; omega
  have legal := winner_cost (by omega) (by omega) area w
  have compulsory (d : ℤ) (l : -(4*(t:ℤ)+2)<d) (r : d+1<(4*(t:ℤ)+2+k)) (x : cross d e=true) :
      ∃z : Id t,zone k z d ∧ zone k z (d+1) := by
    have mem : d∈allCuts (4*t+2) (4*t+2+k) := by
      apply List.mem_map.mpr
      refine ⟨(d+(4*(t:ℤ)+2)).toNat,List.mem_range.mpr (by omega),?_⟩
      dsimp; omega
    have co:= exact_interface_count hp legal d mem
    have p : 0<M.toList.countP (cross d) := List.countP_pos_iff.mpr ⟨e,Finset.mem_toList.mpr he,x⟩
    apply odd_zone d l r; omega
  rcases nearby with same|up|down
  · obtain ⟨z,g⟩:=zone_covers (t:=t) (k:=k) i₁ i₂
    exact ⟨z,Finset.mem_filter.mpr ⟨ep,g⟩,Finset.mem_filter.mpr ⟨eq,by change zone k z (level e.2); rw [←same]; exact g⟩⟩
  · have cut : cross (level e.1) e=true := by simp [cross,leftOf,←up]
    have ⟨z,g,h⟩:=compulsory (level e.1) i₁ (by omega) cut
    exact ⟨z,Finset.mem_filter.mpr ⟨ep,g⟩,Finset.mem_filter.mpr ⟨eq,by change zone k z (level e.2); rw [←up]; exact h⟩⟩
  · have cut : cross (level e.2) e=true := by simp [cross,leftOf,←down]
    have ⟨z,g,h⟩:=compulsory (level e.2) j₁ (by omega) cut
    exact ⟨z,Finset.mem_filter.mpr ⟨ep,by change zone k z (level e.1); rw [←down]; exact h⟩,Finset.mem_filter.mpr ⟨eq,g⟩⟩

#print axioms every_optimal_edge
end RectangleEvenFlags
