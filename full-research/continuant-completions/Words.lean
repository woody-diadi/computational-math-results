import ShearFibers.Count

/-! Passage from a continuant word with three unspecified entries to its exact count. -/

namespace ShearFibers

variable {R : Type*} [CommRing R]

def eta (v : R) : Mat R := !![v,-1;1,0]
def J : Mat R := eta 0
def evalWord (l : List R) : Mat R := (l.map eta).prod

def fill (P A B Q : List R) (p : Triple R) : List R :=
  P ++ [p.1] ++ A ++ [p.2.1] ++ B ++ [p.2.2] ++ Q

abbrev Completions (P A B Q : List R) (G : Mat R) :=
  {p : Triple R // evalWord (fill P A B Q p) = G}

theorem eta_det (v : R) : (eta v).det=1 := by simp [eta, Matrix.det_fin_two]

theorem eval_det (l : List R) : (evalWord l).det=1 := by
  induction l with
  | nil => simp [evalWord]
  | cons a l ih => simpa [evalWord, Matrix.det_mul, eta_det] using ih

theorem eta_lower (v : R) : eta v = J * lower (-v) := by
  simp [eta, J, lower, Matrix.mul_fin_two]

def adj2 (M : Mat R) : Mat R := !![M 1 1,-M 0 1;-M 1 0,M 0 0]

theorem adj_det (M : Mat R) : (adj2 M).det=M.det := by simp [adj2, Matrix.det_fin_two]; ring

private theorem adj_left (M : Mat R) (h : M.det=1) : adj2 M * M = 1 := by
  conv_lhs => rhs; rw [Matrix.eta_fin_two M]
  rw [adj2, Matrix.mul_fin_two, Matrix.one_fin_two, entry_eq]
  rw [Matrix.det_fin_two] at h
  exact ⟨by linear_combination h, by ring, by ring, by linear_combination h⟩

private theorem adj_right (M : Mat R) (h : M.det=1) : M * adj2 M = 1 := by
  conv_lhs => lhs; rw [Matrix.eta_fin_two M]
  rw [adj2, Matrix.mul_fin_two, Matrix.one_fin_two, entry_eq]
  rw [Matrix.det_fin_two] at h
  exact ⟨by linear_combination h, by ring, by ring, by linear_combination h⟩

def leftBlock (l : List R) := evalWord l * J

theorem leftBlock_det (l : List R) : (leftBlock l).det=1 := by
  simp [leftBlock, Matrix.det_mul, eval_det, J, eta_det]

def target (P Q : List R) (G : Mat R) := adj2 (leftBlock P) * G * adj2 (evalWord Q)

theorem target_det (P Q : List R) (G : Mat R) (h : G.det=1) : (target P Q G).det=1 := by
  simp [target, Matrix.det_mul, adj_det, leftBlock_det, eval_det, h]

private theorem strip_iff (P X Q G : Mat R) (hP : P.det=1) (hQ : Q.det=1) :
    P*X*Q=G ↔ X=adj2 P*G*adj2 Q := by
  have cancel (U V W : Mat R) (h : U*V=1) : U*(V*W)=W := by rw [← mul_assoc,h,one_mul]
  constructor
  · rintro rfl
    simp only [mul_assoc, adj_right Q hQ, mul_one, cancel _ _ _ (adj_left P hP)]
  · rintro rfl
    simp only [mul_assoc, adj_left Q hQ, mul_one, cancel _ _ _ (adj_right P hP)]

/-- Converts left-to-right entries to right-to-left lower-shear coordinates. -/
def shearCoords : Triple R ≃ Triple R where
  toFun p := (-p.2.2,-p.2.1,-p.1)
  invFun p := (-p.2.2,-p.2.1,-p.1)
  left_inv p := by rcases p with ⟨x,y,z⟩; simp
  right_inv p := by rcases p with ⟨x,y,z⟩; simp

theorem word_blocks (P A B Q : List R) (p : Triple R) :
    evalWord (fill P A B Q p) =
      leftBlock P * blockWord (leftBlock A) (leftBlock B) (shearCoords p) * evalWord Q := by
  simp only [fill, evalWord, List.map_append, List.map_cons, List.map_nil, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one]
  rw [eta_lower p.1, eta_lower p.2.1, eta_lower p.2.2]
  simp [leftBlock, blockWord, middle, shearCoords, evalWord, mul_assoc]

theorem same_output (P A B Q : List R) (v w : Triple R) :
    evalWord (fill P A B Q v) = evalWord (fill P A B Q w) ↔
      blockWord (leftBlock A) (leftBlock B) (shearCoords v) =
      blockWord (leftBlock A) (leftBlock B) (shearCoords w) := by
  rw [word_blocks P A B Q v, word_blocks P A B Q w]
  let Y := blockWord (leftBlock A) (leftBlock B) (shearCoords w)
  have hY := (strip_iff (leftBlock P) Y (evalWord Q) _ (leftBlock_det P) (eval_det Q)).mp rfl
  rw [strip_iff _ _ _ _ (leftBlock_det P) (eval_det Q), ← hY]

def wordSystem (P A B Q : List R) (G : Mat R) :=
  systemOf (leftBlock A) (leftBlock B) (target P Q G)

def completionsEquiv (P A B Q : List R) (G : Mat R) (hG : G.det=1) :
    Completions P A B Q G ≃ Solutions (wordSystem P A B Q G) :=
  (Equiv.subtypeEquiv shearCoords (fun p => by
    rw [word_blocks, strip_iff _ _ _ _ (leftBlock_det P) (eval_det Q)]
    rfl)).trans (blockEquiv _ _ _ (leftBlock_det A) (leftBlock_det B) (target_det P Q G hG))

/-- Main theorem: all lengths, all three positions, all positive moduli. -/
theorem completions_card {m : ℕ} [NeZero m] (P A B Q : List (ZMod m)) (G : Mat (ZMod m))
    (hG : G.det=1) :
    Nat.card (Completions P A B Q G) = countFormula (wordSystem P A B Q G) :=
  (Nat.card_congr (completionsEquiv P A B Q G hG)).trans (solutions_card _)

end ShearFibers
