import CapCoordinates
import PortClosure

namespace RectangleCapWinning
open RectangleExact RectangleRows RectangleIndependent RectangleCapGeometry RectanglePorts
open RectangleAssembly RectangleEnumeration RectangleLinewise RectanglePortEdges RectangleResidual
open RectangleProduct RectangleCapCoordinates RectanglePortClosure RectangleTransfer

def seed (m n : ℕ) (pos : 0<m) : Frame m n :=
 ⟨(fun _=>(⟨0,by omega⟩,⟨1,by omega⟩)),
   (fun _=>Or.inl ⟨by change (0:ℕ)<1; decide,rfl,rfl⟩),fun _=>by unfold link; simp⟩

theorem score_eq_edges {V : Finset Cell} {A : Matching} (h : completable V A) :
    cost (assemble V A)=A.card := by
  have id:=(restore h).2
  change (straightSet (assemble V A)).card=_
  rw [id]

noncomputable def filling {m n} (p : Frame m n) : Matching :=
  assemble (cap m n) (edges p.val)

theorem filling_wins {m n} (p : Frame m n) : filling p∈winners (cap m n) := by
  have h:=complete_edges p.property
  have phys:=(restore h).1
  have c : cost (filling p)=n+2 := (score_eq_edges h).trans (edges_card p.val)
  have pos : 0<m := by have:=(p.val 0).1.isLt; omega
  exact win_iff.mpr ⟨phys,fun M hM=>c ▸ cost_bound pos hM⟩

theorem winning_exact_cost {m n} (pos : 0<m) {M : Matching} (h : M∈winners (cap m n)) :
    cost M=n+2 := by
  have p:=seed m n pos
  have ph:=(restore (complete_edges p.property)).1
  have c:=(win_iff.mp h).2 _ ph
  rw [score_eq_edges (complete_edges p.property),edges_card] at c
  exact Nat.le_antisymm c (cost_bound pos (win_iff.mp h).1)

theorem index_bijection {m n} (pos : 0<m) {M : Matching} (h : M∈winners (cap m n)) :
    Function.Bijective (cutNo (win_iff.mp h).1) :=
  per_cut pos _ (winning_exact_cost pos h)

#print axioms winning_exact_cost
end RectangleCapWinning
