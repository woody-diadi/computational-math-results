import Klamkin.Basic
import Klamkin.Certificate

noncomputable section
namespace Klamkin
open MvPolynomial Certificate
variable {K : Type*} [Field K]

def ev (n : Node) : Ternary K →+* K := eval ![(n.x:K),(n.y:K),1]

theorem ev_mono (n : Node) (s : Fin 3 →₀ ℕ) (a : K) :
    ev n (monomial s a) = a*(n.x:K)^(s 0)*(n.y:K)^(s 1) := by
  rw [ev, eval_monomial, s.prod_fintype _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp [mul_assoc]

theorem node_vals {n : Node} (hn : n ∈ nodes) :
    n.g = gValue n.x n.y ∧ n.gx = gxValue n.x n.y ∧ n.gy = gxValue n.y n.x := by
  have h := List.all_eq_true.mp node_values n hn
  simpa [valid,and_assoc] using h

theorem ev_g {n : Node} (hn : n ∈ nodes) : ev n (form K) = (n.g:K) := by
  rw [(node_vals hn).1]
  simp [ev, form, sextic, symForm, gValue, map_ofNat]
  ring
private theorem dnum (k : Fin 3) (m : ℕ) [m.AtLeastTwo] :
    pderiv k (ofNat(m):Ternary K) = 0 := (pderiv k).map_natCast m

private theorem chain (k : Fin 3) (s p q : Ternary K) :
    pderiv k (symForm s p q) =
      (12*s^5-56*s^3*p+21*s^2*q+56*s*p^2-14*p*q) * pderiv k s +
      (-14*s^4+56*s^2*p-14*s*q-42*p^2) * pderiv k p +
      (7*s^3-14*s*p-28*q) * pderiv k q := by
  simp only [symForm, map_sub, map_add, pderiv_mul, pderiv_pow, dnum, Nat.reduceSub,
    Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero]
  ring

theorem ev_gx {n : Node} (hn : n ∈ nodes) :
    ev n (pderiv 0 (form K)) = (n.gx:K) := by
  rw [(node_vals hn).2.1]
  simp only [form, sextic, chain, pderiv_mul, map_add, map_mul, map_sub, map_pow, map_ofNat,
    pderiv_X, Pi.single_apply]
  have he : ![(n.x:K),(n.y:K),1] (2:Fin 3) = 1 := rfl
  have h20 : (2:Fin 3) ≠ 0 := by decide
  have h21 : (2:Fin 3) ≠ 1 := by decide
  norm_num [ev, gxValue, he, h20, h21]
  ring
theorem ev_gy {n : Node} (hn : n ∈ nodes) :
    ev n (pderiv 1 (form K)) = (n.gy:K) := by
  rw [(node_vals hn).2.2]
  simp only [form, sextic, chain, pderiv_mul, map_add, map_mul, map_sub, map_pow, map_ofNat,
    pderiv_X, Pi.single_apply]
  have he : ![(n.x:K),(n.y:K),1] (2:Fin 3) = 1 := rfl
  have h20 : (2:Fin 3) ≠ 0 := by decide
  have h21 : (2:Fin 3) ≠ 1 := by decide
  norm_num [ev, gxValue, he, h20, h21]
  ring

theorem ev_monoP {n : Node} (hn : n ∈ nodes) (s : Fin 3 →₀ ℕ) (a : K) :
    ev n (Lp (monomial s a)) = a * (aP n (s 0) (s 1) : ℤ) := by
  simp [Lp, ev_g hn, ev_gy hn, pderiv_monomial, ev_mono, aP, Finsupp.single_apply]
  ring

theorem ev_monoQ {n : Node} (hn : n ∈ nodes) (s : Fin 3 →₀ ℕ) (a : K) :
    ev n (Lq (monomial s a)) = a * (aQ n (s 0) (s 1) : ℤ) := by
  simp [Lq, ev_g hn, ev_gx hn, pderiv_monomial, ev_mono, aQ, Finsupp.single_apply]
  ring

/-- Weighted evaluation is additive for all ternary polynomials. -/
def sample (k : Fin 5) : Ternary K →+ K :=
  ((row k).map fun nw => (nw.2 : ℤ) • (ev (K:=K) nw.1).toAddMonoidHom).sum

theorem sample_mul_int {k : Fin 5} {F : Ternary K} {a : K} {f : Node → ℤ}
    (h : ∀ n ∈ nodes, ev n F = a * (f n:K)) :
    sample k F = a * (measure k f : K) := by
  have aux (t : List (Node × ℤ)) (ht : ∀ nw ∈ t, nw.1 ∈ nodes) :
      ((t.map fun nw => nw.2 • (ev (K:=K) nw.1).toAddMonoidHom).sum : Ternary K →+ K) F =
        a * (↑((t.map (fun nw => nw.2 * f nw.1)).sum) : K) := by
    induction t with
    | nil => simp
    | cons hd tl ih =>
      have hh := h hd.1 (ht hd (by simp))
      have ht' : ∀ nw ∈ tl, nw.1 ∈ nodes := fun nw hn => ht nw (by simp [hn])
      simp only [List.map_cons, List.sum_cons, AddMonoidHom.add_apply, Int.cast_add, Int.cast_mul]
      change hd.2 • (ev hd.1 F) + _ = _
      rw [ih ht', hh]
      simp only [zsmul_eq_mul]
      ring
  exact aux _ (fun nw hn => (List.of_mem_zip hn).1)
end Klamkin
