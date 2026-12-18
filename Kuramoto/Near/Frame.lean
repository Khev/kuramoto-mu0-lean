import Kuramoto.Near.Cuts
import Kuramoto.P2.CapsGraph
namespace Kuramoto.Near.Bounds
open Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] {s : Far.St V}
structure Frame (s : Far.St V) where
  J : V → Fin 4
  a : V → Arc
  hs : ∀ u v, Real.sin (s.θ v-s.θ u) = ds (J u) (J v) (a u) (a v)
  hc : ∀ u v, Real.cos (s.θ v-s.θ u) = dc (J u) (J v) (a u) (a v)
  axis : ℝ
  proj : ∀ u, Real.cos (s.θ u-axis) = (turn (J u) (a u).c (a u).s).1
namespace Frame
variable (F : Frame s)
def X (j : Fin 4) := avg fun u => I j (F.J u)
def M := F.X 0
def Y := F.X 2
def Z := avg fun u => (F.a u).q
def L := avg fun u => |(F.a u).s|
def O := pairAvg fun u v => s.A u v*opp (F.J u) (F.J v)
def Q (j : Fin 4) := avg fun u => I j (F.J u)*(F.a u).q
def price (u v : V) := I (F.J u) (F.J v)*((F.a u).q)
def cross (u v : V) := (F.a u).q*|(F.a v).s|
lemma Xp (j) : 0 ≤ F.X j := avg_nonneg fun u => by unfold I; split <;> norm_num
lemma Zp : 0 ≤ F.Z := avg_nonneg fun u => (F.a u).qp
lemma Lp : 0 ≤ F.L := avg_nonneg fun _ => abs_nonneg _
lemma Qp (j) : 0 ≤ F.Q j := avg_nonneg fun u =>
  mul_nonneg (by unfold I; split <;> norm_num) (F.a u).qp
lemma Qle (j) : F.Q j ≤ F.Z := by
  apply avg_mono; intro u
  unfold I; split <;> simp [(F.a u).qp]

variable [Nonempty V]
lemma adj_avg : avg (fun u => adj (F.J u)) = 1-F.M-F.Y := by
  unfold adj M Y X; rw [avg_sub,avg_sub,avg_const]
lemma Lle (hz : F.Z ≤ (53/500)^2) : F.L ≤ 152/1000 := by
  have h : avg (fun u => 2*(152/1000)*|(F.a u).s|) ≤
      avg (fun u => 201/100*(F.a u).q + (152/1000:ℝ)^2) := by
    apply avg_mono; intro u
    nlinarith only [(F.a u).s2, sq_abs (F.a u).s, sq_nonneg (|(F.a u).s|-152/1000)]
  rw [avg_add,avg_mul,avg_mul,avg_const] at h
  unfold L; unfold Z at hz; linarith
end Frame

variable (P : FullSheets s.θ) (i : Fin 4)
def point (u : V) : Atom :=
  ⟨P.corner u-i,chart (P.u u),⟨0,0,fun _ => 0,0,0,fun _ => 0,fun _ => 0⟩⟩
def arc (u : V) : Arc :=
  ⟨Real.cos (P.u u), Real.sin (P.u u), chart_cos_lower (P.abs_u u), Real.sin_sq_add_cos_sq _⟩
lemma represents : Represents P i (point P i) := ⟨fun _ => rfl,fun _ => rfl⟩
lemma turns (u : V) :
    let t := turn (P.corner u-i) (arc P u).c (arc P u).s
    (point P i u).c = t.1 ∧ (point P i u).s = t.2 := by
  simp only [Atom.c,Atom.s,Atom.co,Atom.si,point,arc,← chart_cos (P.abs_u u),← chart_sin,and_self]
lemma differences (u v : V) :
    Real.sin (s.θ v-s.θ u) = ds (P.corner u-i) (P.corner v-i) (arc P u) (arc P v) ∧
    Real.cos (s.θ v-s.θ u) = dc (P.corner u-i) (P.corner v-i) (arc P u) (arc P v) := by
  have h := (represents P i).diff u v
  rw [(turns P i u).1,(turns P i u).2,(turns P i v).1,(turns P i v).2] at h
  have e := turn_pair (P.corner u-i) (P.corner v-i) (arc P u) (arc P v)
  exact ⟨h.1.trans e.1,h.2.trans e.2⟩
def frame : Frame s where
  J u := P.corner u-i
  a := arc P
  hs u v := (differences P i u v).1
  hc u v := (differences P i u v).2
  axis := P.shift + rot i
  proj u := by
    rw [← sub_sub]; exact ((represents P i).coords u).1.trans (turns P i u).1

lemma mass (j : Fin 4) : (frame P i).X j = P.X (j+i) := by
  rw [P.mass_indicator]
  simp only [Frame.X,I,frame,sub_eq_iff_eq_add]
lemma z_eq [Nonempty V] : (frame P i).Z = P.z := by
  rw [← P.mean_q]
  simp only [Frame.Z,frame,arc,Arc.q]; congr 1; funext u; exact (P.q_eq u).symm

lemma r1 [Nonempty V] (hd : DegreeGE s m) (hp : 0 < P.width) : ‖orderParam s.θ 1‖ ≤ 1-m := by
  by_contra! hr
  have hd' : ∀ u, (P2.Caps.ofState s).q u ≤ 1-m := by
    apply P2.Caps.ofState_degree
    intro u
    exact (le_div_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ)<Fintype.card V)).mp (hd u)
  have h := (P2.Caps.ofState s).semicircle (a:=1-m) (by norm_num [m]) (by norm_num [m]) hd' hr
  let r := (orderParam s.θ 1).arg
  have he (u v : V) : Complex.exp ((s.θ u:ℂ)*Complex.I) = Complex.exp ((s.θ v:ℂ)*Complex.I) := by
    have ha : Complex.exp (((s.θ u-r:ℝ):ℂ)*Complex.I) =
        Complex.exp (((s.θ v-r:ℝ):ℂ)*Complex.I) := by
      apply Complex.ext
      · rw [Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_re]; exact (h u v).1
      · rw [Complex.exp_ofReal_mul_I_im,Complex.exp_ofReal_mul_I_im]; exact (h u v).2
    rw [P2.NearMain.exp_real_difference,P2.NearMain.exp_real_difference] at ha
    exact mul_right_cancel₀ (by simp [Complex.exp_ne_zero]) ha
  obtain ⟨v⟩ := ‹Nonempty V›
  have hc (u : V) : Complex.exp ((((4:ℤ):ℝ)*s.θ u:ℝ)*Complex.I) =
      Complex.exp ((((4:ℤ):ℝ)*s.θ v:ℝ)*Complex.I) := by
    push_cast
    rw [mul_assoc,mul_assoc,show (4:ℂ) = ((4:ℕ):ℂ) by norm_num, Complex.exp_nat_mul, Complex.exp_nat_mul,he u v]
  have hn : ‖orderParam s.θ 4‖ = 1 := by
    unfold orderParam
    rw [sum_congr rfl (fun u _ => hc u),sum_const,card_univ,nsmul_eq_mul]
    have hv : (Fintype.card V : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [mul_div_cancel_left₀ _ hv, Complex.norm_exp_ofReal_mul_I]
  have hz := P.width_sq
  unfold FullSheets.z at hz
  rw [hn] at hz; nlinarith
end
end Kuramoto.Near.Bounds
