import Zones

/-! The central cap is an actual finite subset of board coordinates, with
a left and a right odd diagonal and k+1 full even diagonals in between. -/
namespace RectangleCapGeometry
open RectangleExact RectangleRows RectangleZones RectangleLinewise

def cap (m k : ℕ) := (board (2*m) (2*m+k)).filter
    (fun p=>-1≤level p ∧ level p≤(k:ℤ)+1)

theorem bounds {m k p} (h : p∈cap m k) : -1≤level p ∧ level p≤(k:ℤ)+1 :=
  (Finset.mem_filter.mp h).2
theorem left_slice (m k : ℕ) (pos : 0<m) : slice (cap m k) (-1)=row 1 0 (2*m-1) := by
  ext p
  have eq : 2*m-(2*m-1)=1 := by omega
  have part:=left_row (a:=2*m) (b:=2*m+k) (n:=2*m-1) (by omega) (by omega) p
  rw [eq] at part
  simp only [slice,cap,Finset.mem_filter,part]
  constructor
  · rintro ⟨⟨hv,_⟩,d⟩; exact ⟨hv,by omega⟩
  · rintro ⟨hv,d⟩; exact ⟨⟨hv,by omega⟩,by omega⟩
theorem right_slice (m k : ℕ) (pos : 0<m) :
    slice (cap m k) ((k:ℤ)+1)=row 0 (k+1) (2*m-1) := by
  ext p
  have eq : (2*m+k)-(2*m-1)=k+1 := by omega
  have part:=right_row (a:=2*m) (b:=2*m+k) (n:=2*m-1) (by omega) (by omega) p
  rw [eq] at part
  simp only [slice,cap,Finset.mem_filter,part]
  constructor
  · rintro ⟨⟨hv,_⟩,d⟩; exact ⟨hv,by omega⟩
  · rintro ⟨hv,d⟩; exact ⟨⟨hv,by omega⟩,by omega⟩
theorem middle_slice (m k : ℕ) (v : Fin (k+1)) : slice (cap m k) (v.val:ℤ)=row 0 v.val (2*m) := by
  ext p
  rw [middle_row (b:=2*m+k) (by have:=v.isLt; omega)]
  simp only [slice,cap,Finset.mem_filter]
  have hv:=v.isLt
  constructor
  · rintro ⟨⟨hv,_⟩,d⟩; exact ⟨hv,by omega⟩
  · rintro ⟨hv,d⟩; exact ⟨⟨hv,by omega⟩,by omega⟩

theorem left_mem {m k i} (h : i<2*m-1) : coord 1 0 i∈cap m k := by
  have s : coord 1 0 i∈slice (cap m k) (-1) := by rw [left_slice m k (by omega)]; exact mem_row.mpr ⟨i,h,rfl⟩
  exact (Finset.mem_filter.mp s).1
theorem right_mem {m k i} (h : i<2*m-1) : coord 0 (k+1) i∈cap m k := by
  have s : coord 0 (k+1) i∈slice (cap m k) ((k:ℤ)+1) := by
     rw [right_slice m k (by omega)]; exact mem_row.mpr ⟨i,h,rfl⟩
  exact (Finset.mem_filter.mp s).1
theorem mid_mem {m k i} (v : Fin (k+1)) (h : i<2*m) : coord 0 v.val i∈cap m k := by
  have s : coord 0 v.val i∈slice (cap m k) (v.val:ℤ) := by
     rw [middle_slice]; exact mem_row.mpr ⟨i,h,rfl⟩
  exact (Finset.mem_filter.mp s).1

#print axioms middle_slice
end RectangleCapGeometry
