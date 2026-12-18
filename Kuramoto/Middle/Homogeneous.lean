import Kuramoto.Middle.Gram
/-! PROVED. Dense homogeneous fields with exact rational coefficients.
The checked Gram forms define actual Euclidean fields by Gram.euclidean. -/
namespace Kuramoto.Middle.Homogeneous
open Kuramoto.Near Mu0 Finset
structure Quad where
  a : ℚ
  b : ℚ
  c : ℚ

def betaCheck (q : Quad) : Bool :=
  decide (0 ≤ q.a ∧ 0 ≤ 2*q.a+q.b ∧ 0 ≤ q.a+q.b+q.c)

noncomputable def Quad.val (q : Quad) (u : ℝ) : ℝ := q.a+q.b*u+q.c*u^2

lemma beta_sound {q : Quad} (h : betaCheck q = true) {u : ℝ} (hu : u ∈ UnitI) :
    0 ≤ q.val u := by
  obtain ⟨a,b,c⟩ := of_decide_eq_true h
  have ha : (0:ℝ) ≤ q.a := by exact_mod_cast a
  have hb : (0:ℝ) ≤ 2*(q.a:ℝ)+q.b := by exact_mod_cast b
  have hc : (0:ℝ) ≤ (q.a:ℝ)+q.b+q.c := by exact_mod_cast c
  have h0 := hu.1
  have h1 := sub_nonneg.mpr hu.2
  have h : 0 ≤ (q.a:ℝ)*(1-u)^2+(2*(q.a:ℝ)+q.b)*u*(1-u)+
      ((q.a:ℝ)+q.b+q.c)*u^2 := by positivity
  unfold Quad.val
  nlinarith only [h]

structure Piece where
  j : Fin 4
  lo : ℚ
  hi : ℚ
  b : Quad
  t : Quad
  a : Fin 4 → Quad
  p : Quad
  d : Quad

noncomputable def Piece.x (p : Piece) (u : ℝ) : ℝ := p.lo+u*(p.hi-p.lo)
noncomputable def feature (n : ℕ) (j : Fin 4) (x : ℝ) (i : Fin n) : ℝ :=
  if i.val < 2 then
    if i.val = 0 then (if j=0 then 1 else 0)-(if j=2 then 1 else 0)
    else (if j=1 then 1 else 0)-(if j=3 then 1 else 0)
  else x^((i.val-2)/4+1)*(if j.val = (i.val-2)%4 then 1 else 0)
noncomputable def observable (n : ℕ) (j : Fin 4) (x : ℝ) (i : Fin n) : ℝ :=
  x^(i.val/4+1)*(if j.val=i.val%4 then 1 else 0)

structure Packet (n r : ℕ) where
  G : Gram.Data n
  S : Gram.Data r
  H : ℚ
  omega : ℚ
  fee : ℚ
  inc : Fin 5
  pieces : List Piece

def checked {n r} (p : Packet n r) : Bool :=
  Gram.check p.G && Gram.check p.S &&
  decide (0 < p.H ∧ 0 ≤ p.omega ∧ 0 ≤ p.fee ∧ (p.inc = 2 ∨ p.inc = 4)) &&
  p.pieces.all (fun q => betaCheck q.b)

noncomputable section
variable {n r : ℕ} (p : Packet n r)
def atom (q : Piece) (u : ℝ) : Atom :=
  let x := q.x u
  ⟨q.j,x,⟨x^2*q.b.val u,-x+x^2*q.t.val u,
    fun j => x^2*(m*q.b.val u-(q.a j).val u)+x^2*q.d.val u*p.H^2,
    x*q.p.val u,x^2*q.d.val u,
    fun i => if h : i < n then feature n q.j x ⟨i,h⟩ else 0,
    fun i => if h : i < r then observable r q.j x ⟨i,h⟩ else 0⟩⟩

def hessian (l a : Atom) := Gram.form p.G
  (fun i => l.r.v i-a.r.v i) (fun i => l.r.v i-a.r.v i)
def kern (l a : Atom) := l.r.b+a.r.b+(l.r.t-a.r.t)*(l.c*a.s-l.s*a.c)+
  hessian p l a*(l.c*a.c+l.s*a.s)
def envelope (l a : Atom) := part l a+part a l-
  Gram.form p.S (fun i => l.r.u i) (fun i => a.r.u i)

lemma atom_beta (h : checked p = true) (q : Piece) (hq : q ∈ p.pieces)
    (u : ℝ) (hu : u ∈ UnitI) : 0 ≤ (atom p q u).r.b := by
  simp only [checked,Bool.and_eq_true] at h
  have hc : p.pieces.all (fun q => betaCheck q.b) = true := h.2
  exact mul_nonneg (sq_nonneg _) (beta_sound (List.all_eq_true.mp hc q hq) hu)

/-- Exact reduced homogeneous price, including the nominal-width term. -/
lemma atom_price {V : Type} [Fintype V] [Nonempty V] {θ : V → ℝ} (P : FullSheets θ)
    (i : Fin 4) (q : Piece) (u : ℝ) :
    price P i (atom p q u) = (q.x u)^2*(m*q.b.val u-
      (∑ j, (q.a (j-i)).val u*P.X j)+q.d.val u*((p.H:ℝ)^2-P.z)) := by
  unfold price atom
  dsimp only
  have he (j : Fin 4) :
      ((q.x u)^2*(m*q.b.val u-(q.a (j-i)).val u)+(q.x u)^2*q.d.val u*p.H^2)*P.X j =
      (q.x u)^2*(m*q.b.val u+q.d.val u*p.H^2)*P.X j-
        (q.x u)^2*((q.a (j-i)).val u*P.X j) := by ring
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum,← mul_sum,P.mass_one]
  ring

/-- The pointwise signed product uses the same reduced coefficients as its price. -/
lemma atom_part (q : Piece) (u : ℝ) (a : Atom) :
    part (atom p q u) a = (q.x u)^2*((q.a a.j).val u+
      q.d.val u*(a.q-(p.H:ℝ)^2))+(q.x u)*q.p.val u*a.p := by
  unfold part atom; dsimp only; ring

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
  {P : FullSheets s.θ} {i : Fin 4} {f : V → Atom}
/-- Every checked dense packet supplies the genuine finite-law row whenever
both pointwise envelope inequalities and its chart realization are supplied. -/
theorem row_bound (h : checked p = true) (hd : DegreeGE s m)
    (rep : Represents P i f) (hb : ∀ u, 0 ≤ (f u).r.b) (J : V → V → ℝ)
    (he : ∀ u v, 0 ≤ envelope p (f u) (f v) ∧
      kern p (f u) (f v)+J u v ≤ envelope p (f u) (f v)) :
    avg (fun u => price P i (f u)) +
      (1/2)*pairAvg (fun u v => s.A u v*J u v) ≤ 0 := by
  simp only [checked,Bool.and_eq_true] at h
  have hc := h.1.1
  have hlo := Gram.kernel_lower hc.1 s hd (fun u => (f u).r.b)
    (fun u => (f u).r.t) (fun u (i : Fin n) => (f u).r.v i) hb
  have hk (u v) : (f u).r.b+(f v).r.b+
      ((f u).r.t-(f v).r.t)*Real.sin (s.θ v-s.θ u)+
      Gram.form p.G (fun k => (f u).r.v k-(f v).r.v k)
        (fun k => (f u).r.v k-(f v).r.v k)*Real.cos (s.θ v-s.θ u) =
      kern p (f u) (f v) := by
    rw [(rep.diff u v).1,(rep.diff u v).2]; rfl
  simp_rw [hk] at hlo
  have hup := pairAvg_mono (fun u v => link_majorant
    (s.nonneg u v) (s.le_one u v) (he u v).1 (he u v).2)
  simp_rw [mul_add] at hup
  rw [pairAvg_add] at hup
  have er : pairAvg (fun u v => envelope p (f u) (f v)) =
      2*(m*avg (fun u => (f u).r.b)-avg (fun u => price P i (f u))) -
      pairAvg (fun u v => Gram.form p.S (fun k => (f u).r.u k) (fun k => (f v).r.u k)) := by
    unfold envelope
    rw [pair_sub,pairAvg_add,pairAvg_swap (fun u v => part (f u) (f v)),← two_mul]
    congr 2
    unfold pairAvg
    simp_rw [rep.part_mean]
    rw [avg_sub,avg_mul]
  rw [er] at hup
  have hg := Gram.average_nonneg hc.2 (fun u (k : Fin r) => (f u).r.u k)
  linarith only [hlo,hup,hg]
end
end Kuramoto.Middle.Homogeneous
