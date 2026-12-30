import OddZones
import ZoneFlags
namespace RectangleOddFlags
open RectangleExact RectangleOddZones RectangleCutCounts RectangleMatchings RectangleProduct RectangleCutProduct RectangleEnumeration

private theorem tri4 (n : ℕ) : tri (4*n)%2=0 ∧ tri (4*n+1)%2=1 ∧
    tri (4*n+2)%2=1 ∧ tri (4*n+3)%2=0 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have base : tri (4*(n+1))%2=0 := by
      rw [show 4*(n+1)=4*n+3+1 by omega,tri]; omega
    refine ⟨base,?_,?_,?_⟩
    · rw [tri]; omega
    · rw [show 4*(n+1)+2=(4*(n+1)+1)+1 by omega,tri,tri]; omega
    · rw [show 4*(n+1)+3=((4*(n+1)+1)+1)+1 by omega,tri,tri,tri]; omega

theorem tri_shape (t : ℕ) : tri (4*t)%2=0 ∧ tri (4*t+2)%2=1 := ⟨(tri4 t).1,(tri4 t).2.2.1⟩

theorem odd_zone {t ε s : ℕ} (bit : ε≤1) (pos : 0<s) (d : ℤ) (leftBd : -(4*(t:ℤ)+2*ε+1)<d)
    (rightBd : d+1<(4*(t:ℤ)+2*ε+2*s))
    (odd : (cells (4*t+2*ε+1) (4*t+2*ε+2*s)).countP (leftOf d)%2=1) :
    ∃ z : Id t ε s,zone z d ∧ zone z (d+1) := by
  let a:=(4*t+2*ε+1)
  let b:=(4*t+2*ε+2*s)
  have pa : 0<a := by dsimp [a]; omega
  have ord : a≤b := by dsimp [a,b]; omega
  have obs {n : ℕ} (nr : (n:ℤ)-(a:ℤ)=d) : pref a b n%2=1 := by
    unfold pref; rw [nr]; exact odd
  by_cases neg : d<0
  · let n:=(d+(4*(t:ℤ)+2*ε+1)).toNat
    have v : (n:ℤ)=d+(4*(t:ℤ)+2*ε+1) := by dsimp [n]; omega
    have rn : (n:ℤ)-(a:ℤ)=d := by dsimp [a]; push_cast; omega
    have bound : n≤a-1 := by dsimp [a]; omega
    have g:=obs rn
    rw [left_triangle pa ord bound] at g
    have res := RectangleZoneFlags.tri_odd_residues g
    refine ⟨.inl (.inl ⟨n/4,by omega⟩),?_,?_⟩ <;> dsimp [zone] <;> omega
  by_cases middleD : d<2*(s:ℤ)-1
  · let u:=d.toNat+1
    have vn : (u:ℤ)=d+1 := by dsimp [u]; omega
    have ub : u≤b-a+1 := by dsimp [b,a]; omega
    have rn : (((a-1+u:ℕ):ℤ)-(a:ℤ))=d := by omega
    have g:=obs rn
    rw [middle pa ord ub] at g
    have tri0 : tri (a-1)%2=ε := by
      rcases (show ε=0 ∨ ε=1 by omega) with rfl|rfl
      · rw [show a-1=4*t by dsimp [a]]; exact (tri_shape t).1
      · rw [show a-1=4*t+2 by dsimp [a]]; exact (tri_shape t).2
    have va : u*a=2*(u*(2*t+ε))+u := by dsimp [a]; ring
    rw [va] at g
    refine ⟨.inr (.inl ⟨(d-ε).toNat/2,by omega⟩),?_,?_⟩ <;> dsimp [zone] <;> omega
  · let q:=((4*(t:ℤ)+2*ε+2*s)-d-1).toNat
    have v : (q:ℤ)=(4*(t:ℤ)+2*ε+2*s)-d-1 := by dsimp [q]; omega
    have upper : q≤a-1 := by dsimp [a]; omega
    have rn : ((a+b-1-q:ℕ):ℤ)-(a:ℤ)=d := by dsimp [b,a]; omega
    have oddP:=obs rn
    have triQ:=right_triangle pa ord upper
    have ab : a*b=2*(a*(2*t+ε+s)) := by dsimp [a,b]; ring
    rw [ab] at triQ
    have h : tri q%2=1 := by omega
    have res:=RectangleZoneFlags.tri_odd_residues h
    refine ⟨.inr (.inr (.inl ⟨q/4,by omega⟩)),?_,?_⟩ <;> dsimp [zone] <;> omega

theorem every_optimal_edge {t ε s} (bit : ε≤1) (pos : 0<s) {M : Matching}
    (w : M∈winners (board (4*t+2*ε+1) (4*t+2*ε+2*s))) {e : Edge} (he : e∈M) :
    ∃z : Id t ε s,e.1∈piece z ∧ e.2∈piece z := by
  have hp:=(win_iff.mp w).1
  obtain ⟨ep,eq,fw⟩:=hp.1 e he
  have bound {p : RectangleExact.Cell} (h : p∈board (4*t+2*ε+1) (4*t+2*ε+2*s)) :
      -(4*(t:ℤ)+2*ε+1)<level p ∧ level p<(4*(t:ℤ)+2*ε+2*s) := by
    obtain ⟨x,y⟩:=Finset.mem_product.mp h
    have rr:=Finset.mem_range.mp x; have cc:=Finset.mem_range.mp y
    unfold level; omega
  obtain ⟨i₁,i₂⟩:=bound ep
  obtain ⟨j₁,j₂⟩:=bound eq
  have nearby : level e.1=level e.2 ∨ level e.1+1=level e.2 ∨ level e.2+1=level e.1 := by
    unfold Fwd at fw; unfold level; omega
  have area : ((4*t+2*ε+1)*(4*t+2*ε+2*s))%2=0 := by
    have ar : (4*t+2*ε+1)*(4*t+2*ε+2*s)=2*((4*t+2*ε+1)*(2*t+ε+s)) := by ring
    rw [ar]; omega
  have legal := winner_cost (by omega) (by omega) area w
  have compulsory (d : ℤ) (l : -(4*(t:ℤ)+2*ε+1)<d) (r : d+1<(4*(t:ℤ)+2*ε+2*s)) (x : cross d e=true) :
      ∃z : Id t ε s,zone z d ∧ zone z (d+1) := by
    have mem : d∈allCuts (4*t+2*ε+1) (4*t+2*ε+2*s) := by
      apply List.mem_map.mpr
      refine ⟨(d+(4*(t:ℤ)+2*ε+1)).toNat,List.mem_range.mpr (by omega),?_⟩
      dsimp; omega
    have co:= exact_interface_count hp legal d mem
    have p : 0<M.toList.countP (cross d) := List.countP_pos_iff.mpr ⟨e,Finset.mem_toList.mpr he,x⟩
    apply odd_zone bit pos d l r; omega
  rcases nearby with same|up|down
  · obtain ⟨z,g⟩:=zone_covers bit pos i₁ i₂
    exact ⟨z,Finset.mem_filter.mpr ⟨ep,g⟩,Finset.mem_filter.mpr ⟨eq,by change zone z (level e.2); rw [←same]; exact g⟩⟩
  · have cut : cross (level e.1) e=true := by simp [cross,leftOf,←up]
    have ⟨z,g,h⟩:=compulsory (level e.1) i₁ (by omega) cut
    exact ⟨z,Finset.mem_filter.mpr ⟨ep,g⟩,Finset.mem_filter.mpr ⟨eq,by change zone z (level e.2); rw [←up]; exact h⟩⟩
  · have cut : cross (level e.2) e=true := by simp [cross,leftOf,←down]
    have ⟨z,g,h⟩:=compulsory (level e.2) j₁ (by omega) cut
    exact ⟨z,Finset.mem_filter.mpr ⟨ep,by change zone z (level e.1); rw [←down]; exact h⟩,Finset.mem_filter.mpr ⟨eq,g⟩⟩


#print axioms every_optimal_edge
end RectangleOddFlags
