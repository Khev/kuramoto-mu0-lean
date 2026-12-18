import Kuramoto.Near.M1Graph
namespace Kuramoto.Near.Central.Certificate
open RPoly Finset

structure ReducedField where
  degree : P
  torque : P
  vx : P
  vy : P
  shift : Fin 4 → P
  deriving Inhabited

def shiftNorm (p : ReducedField) : P :=
  sumP (List.ofFn fun j => mul (p.shift j) (p.shift j))
def retained (x : P) (p : ReducedField) : P :=
  add (scale (36/25) (fourthP x)) (scale (-1) (shiftNorm p))

noncomputable section
lemma degree_sound {p : ReducedField} {x : P} {ts : Tree}
    (h : check p.degree ts = true) {t : ℝ} (ht : t ∈ UnitI) :
    0 ≤ (ev x t)^2*ev p.degree t := mul_nonneg (sq_nonneg _) (RPoly.sound h ht)

lemma retained_sound {p : ReducedField} {x : P} {ts : Tree}
    (h : check (retained x p) ts = true) {t : ℝ} (ht : t ∈ UnitI) :
    (∑ j, (ev (p.shift j) t)^2) ≤ (6/5)^2*(ev x t)^4 := by
  have he := RPoly.sound h ht
  have hs : ev (shiftNorm p) t = ∑ j, (ev (p.shift j) t)^2 := by
    rw [shiftNorm,ev_sumP,List.map_ofFn,List.sum_ofFn]
    apply sum_congr rfl;intro j hj
    change ev (mul (p.shift j) (p.shift j)) t = _
    rw [ev_mul,pow_two]
  have h4 : ev (fourthP x) t = (ev x t)^4 := by simp [fourthP,square,ev_mul];ring
  simp only [retained,ev_add,ev_scale,hs,h4] at he
  norm_num at he
  linarith only [he]
end
end Kuramoto.Near.Central.Certificate
