import Kuramoto.Near.Strips
import Kuramoto.Mu0.Kernel
namespace Kuramoto.Near
open Mu0 P2.NearMain ComplexConjugate Finset
noncomputable section
variable {V : Type} [Fintype V] {θ : V → ℝ} {P : FullSheets θ}
variable {i : Fin 4} {f : V → Atom}
def rot (i : Fin 4) := (i:ℕ)*Real.pi/2

lemma I_sub (j i : Fin 4) :
    Complex.I^(j:ℕ)*conj (Complex.I^(i:ℕ)) = Complex.I^((j-i:Fin 4):ℕ) := by
  fin_cases j <;> fin_cases i <;> simp only [Fin.sub_def] <;> norm_num [pow_succ]

lemma rotated (i : Fin 4) (t : ℝ) :
    let z := Complex.I^(i:ℕ)*Complex.exp ((t:ℂ)*Complex.I)
    z.re = (turn i (Real.cos t) (Real.sin t)).1 ∧
    z.im = (turn i (Real.cos t) (Real.sin t)).2 := by
  fin_cases i <;> norm_num [turn,pow_succ,Complex.mul_re,Complex.mul_im]

namespace Represents
variable (h : Represents P i f)
include h
lemma coords (u : V) :
    Real.cos (θ u-P.shift-rot i) = (f u).c ∧
    Real.sin (θ u-P.shift-rot i) = (f u).s := by
  have he := P.exp_phase u (rot i)
  rw [exp_real_difference (P.u u) (rot i),← mul_assoc,mul_right_comm _ _ (conj _)] at he
  have e : Complex.exp (((rot i:ℝ):ℂ)*Complex.I) = Complex.I^(i:ℕ) := exp_corner i
  rw [e,I_sub,← h.j] at he
  have ht := rotated (f u).j (P.u u)
  simp only [Atom.c,Atom.s,Atom.co,Atom.si,h.x,← chart_cos (P.abs_u u),← chart_sin]
  rw [← Complex.exp_ofReal_mul_I_re, ← Complex.exp_ofReal_mul_I_im (θ u-P.shift-rot i), he]
  exact ht

lemma diff (u v : V) :
    Real.sin (θ v-θ u) = (f u).c*(f v).s-(f u).s*(f v).c ∧
    Real.cos (θ v-θ u) = (f u).c*(f v).c+(f u).s*(f v).s := by
  rw [show θ v-θ u = (θ v-P.shift-rot i)-(θ u-P.shift-rot i) by ring, Real.sin_sub,
      Real.cos_sub (θ v-P.shift-rot i) (θ u-P.shift-rot i),
      (h.coords v).1,(h.coords v).2,(h.coords u).1,(h.coords u).2]
  constructor <;> ring

lemma meanP : avg (fun u => (f u).p) = 0 := by
  have he : (fun u => (f u).p) = P.p := by
    funext u
    simp only [Atom.p,Atom.co,Atom.si,h.x, FullSheets.p,chart_p (P.abs_u u)]
    ring
  rw [he,P.mean_p]

lemma meanQ [Nonempty V] : avg (fun u => (f u).q) = P.z := by
  have he : (fun u => (f u).q) = P.q := by
    funext u
    simp only [Atom.q,Atom.co,Atom.si,h.x, P.q_eq,chart_q (P.abs_u u)]
    ring
  rw [he,P.mean_q]

omit h in
lemma kernel_eq {s : Far.St V} {O : FullSheets s.θ} (g : Represents O i f) (u v : V) :
    kernel s (fun a => (f a).r.b) (fun a => (f a).r.t)
      (fun a (b : Fin 19) => (f a).r.v b) u v = kern (f u) (f v) := by
  unfold kernel kern
  rw [(g.diff u v).1,(g.diff u v).2,← Fin.sum_univ_eq_sum_range]
end Represents
end
end Kuramoto.Near
