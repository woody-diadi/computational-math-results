import CapWinning
import DecodePorts
import EvenCapFactor
namespace RectangleCapCount
open RectangleExact RectangleRows RectangleIndependent RectangleCapGeometry RectanglePorts RectangleProduct
open RectangleAssembly RectangleEnumeration RectanglePortEdges RectangleCapWinning RectangleTransfer
open RectangleMatchings RectangleObserved RectangleDecodePorts RectanglePortClosure RectangleCapCoordinates

private theorem lo_lev {m n} (p : Raw m n) (i : Fin (n+2)) :
    level (lo p i)=(i.val:ℤ)-1 := lo_level p i
private theorem hi_lev {m n} (p : Raw m n) (i : Fin (n+2)) :
    level (hi p i)=(i.val:ℤ) := hi_level p i

theorem one_terminal {m n} (p : Raw m n) (v : Fin (n+2)) :
    low (one p v)=lo p v ∧ high (one p v)=hi p v := by
  have lt : level (lo p v)<level (hi p v) := by rw [lo_lev,hi_lev]; omega
  have rev : ¬level (hi p v)<level (lo p v) := by omega
  rcases connect_or (lo p v) (hi p v) with h|h <;> simp [one,h,low,high,lt,rev]

theorem edges_inj {m n} : Function.Injective (edges (m:=m) (n:=n)) := by
  intro a b eq
  have each (i : Fin (n+2)) : one a i=one b i := by
    have mem : one a i∈edges b := eq ▸ Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨j,_,h⟩:=Finset.mem_image.mp mem
    have v:=congrArg (fun e=>level (high e)) h
    change level (high (one b j))=level (high (one a i)) at v
    rw [(one_terminal ..).2,(one_terminal ..).2,hi_lev,hi_lev] at v
    have ji : j=i := Fin.ext (by omega)
    exact h.symm.trans (congrArg (one b) ji)
  funext j
  apply Prod.ext
  · apply Fin.ext
    have v:=congrArg high (each j.castSucc)
    rw [(one_terminal ..).2,(one_terminal ..).2,hi_cast,hi_cast] at v
    simpa [coord] using congrArg Prod.fst v
  · apply Fin.ext
    have v:=congrArg low (each j.succ)
    rw [(one_terminal ..).1,(one_terminal ..).1,lo_succ,lo_succ] at v
    simpa [coord] using congrArg Prod.fst v

theorem win_count (m n : ℕ) (pos : 0<m) :
 (winners (cap m n)).card=∑i,∑j,(D m*(C m*D m)^n) i j := by
  classical
  let f:=filling (m:=m) (n:=n)
  have rows : winners (cap m n) = Finset.univ.image f := by
    ext M
    constructor
    · intro w
      have ph:=(win_iff.mp w).1
      let o:=fromMatching pos ph (winning_exact_cost pos w)
      have mask : image o=straightSet M := from_image pos ph _
      have good : completable (cap m n) (image o) := mask.symm ▸ extract ph
      let fr : Frame m n:=⟨raw o,from_observed o good⟩
      apply Finset.mem_image.mpr
      refine ⟨fr,Finset.mem_univ _,?_⟩
      apply straight_set_injective (restore (complete_edges fr.property)).1 ph
      exact (restore (complete_edges fr.property)).2.trans ((exact_chart o good).trans mask)
    · intro w; obtain ⟨fr,_,rfl⟩:=Finset.mem_image.mp w; exact filling_wins fr
  have inj : Function.Injective f := by
    intro x y e
    have q:=congrArg straightSet e
    change straightSet (assemble (cap m n) (edges x.val))=straightSet (assemble (cap m n) (edges y.val)) at q
    rw [(restore (complete_edges x.property)).2,(restore (complete_edges y.property)).2] at q
    exact Subtype.ext (edges_inj q)
  rw [rows,Finset.card_image_of_injective _ inj,Finset.card_univ,frame_count]

/-- Exact original transfer formula for every 4t+2 by 4t+2+k physical board,
all t,k≥0. -/
theorem count_matrix (t k : ℕ) :
  Fintype.card (Witness (board (4*t+2) (4*t+2+k)) (4*t+2+k)) =
  ((2*t).factorial)^2*(∑i,∑j,(D (2*t+1)*(C (2*t+1)*D (2*t+1))^k) i j) := by
  rw [RectangleEvenCapFactor.count_factor,win_count _ _ (by omega)]

#print axioms count_matrix
end RectangleCapCount
