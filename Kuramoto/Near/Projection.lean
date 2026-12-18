import Kuramoto.Near.Central
namespace Kuramoto.Near.Central
open Mu0 Finset
noncomputable section

def K (r v e : ℝ) : Prop :=
  |r|+e ≤ 65/10000 ∧ -(65/10000) ≤ v ∧ 0 ≤ e ∧
  v ≤ 89/100*r-60/100*e ∧ v ≤ 3/2*r-1075/1000*e

def w := 1-3*nominal
def mr := 2-5*nominal
def fa (r v e : ℝ) :=
  2*nominal*v - 3*nominal*r+(mr-2*nominal+2*w)*e+3*r^2-2*r*v+6*r*e-2*e*v-e^2
def fb (r v e : ℝ) :=
  mr*v-(4*nominal-2*w)*r+2*w*e+4*r^2-2*r*v-v^2+4*r*e-2*e*v

theorem projection {r v e u : ℝ} (hr : |r|+e ≤ 61/10000) (hv : |v| ≤ 61/10000)
    (he : 0 ≤ e) (hu : 0 < u) (ht : u ≤ 4/10000)
    (ha : fa r v e ≤ 124/100*u) (hb : fb r v e ≤ 124/100*u) : K (r+u) (v-u) e := by
  have hr' := le_abs_self r
  have hv' := abs_le.mp hv
  have ha' : v-u ≤ 3/2*(r+u)-1075/1000*e := by
    by_contra! h
    let a0 := 3/2*r-1075/1000*e
    have hp : 0 ≤ fa r a0 e := by
      have hs : 0 ≤ mr-2*nominal+2*w-2*nominal*(1075/1000)+515/100*r := by
        unfold mr w nominal; linarith [neg_le_abs r]
      unfold fa a0; linarith only [mul_nonneg hs he,sq_nonneg e]
    have hs : 51/100 ≤ 2*nominal-2*r-2*e := by unfold nominal;linarith
    have hd : 5/2*u < v-a0 := by unfold a0; linarith only [h]
    have hg := mul_le_mul hs hd.le (by linarith) (by linarith)
    unfold fa at ha hp
    linarith only [hg,ha,hp,hu]
  refine ⟨?_,by linarith,he,?_,ha'⟩
  · have e := abs_add_le r u; rw [abs_of_pos hu] at e
    linarith
  rcases le_total (r+u) 0 with hn | hn
  · linarith only [hn,he,ha']
  by_contra! h
  let b0 := 89/100*r-60/100*e
  have hs : 66/100 ≤ mr-2*r-2*e-v-b0 := by unfold mr nominal b0; linarith
  have hd : 189/100*u < v-b0 := by unfold b0; linarith only [h]
  have hg := mul_le_mul hs hd.le (by linarith) (by linarith)
  have h0 : -(3/1000)*u ≤ fb r b0 e := by
    have h1 : -(3/1000)*u ≤ (89/100*mr-4*nominal+2*w)*r := by
      unfold mr nominal w; unfold nominal; linarith only [hn,hu]
    have h2 : 0 ≤ 2*w-60/100*mr+4488/1000*r := by
      unfold mr w nominal; linarith only [hn,ht]
    unfold fb b0
    linarith only [h1,mul_nonneg h2 he,sq_nonneg r,sq_nonneg e]
  unfold fb at hb h0
  linarith only [h0,hb,hg,hu]

def shift (S O g : ℝ) := min (33/100*S) (23/100*S+165/100*g)+165/100*O+1/10^15

lemma pay {S O g y : ℝ} (hs : 0 ≤ S) (ho : 0 ≤ O) (hg : 0 ≤ g)
    (h : y ≤ 405/1000*S+2*O+1/10^15) (h' : y ≤ 28/100*S+2*g+2*O+1/10^15) :
    y ≤ 124/100*shift S O g := by
  unfold shift; rw [min_def]; split <;> linarith

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V} {θ : V → ℝ}
def r (O : OrderedSheets θ) := nominal-(O.X 1+O.X 3)/2
def v (O : OrderedSheets θ) := O.X 2-nominal
def e (O : OrderedSheets θ) := (O.X 1-O.X 3)/2
def deficit (O : OrderedSheets θ) (j : Fin 4) := O.X j*(m-O.X j)-2*O.X 0*O.X 3

structure Cut (O : OrderedSheets s.θ) (g : ℝ) : Prop where
  nonneg : 0 ≤ g
  coarse : ∀ j, j = 1 ∨ j = 2 → deficit O j ≤ 405/1000*S O.sheets+2*opp s O
  fine : ∀ j, j = 1 ∨ j = 2 → deficit O j ≤ 28/100*S O.sheets+2*g+2*opp s O

lemma boundS (O : OrderedSheets θ) (hh : O.sheets.width ≤ 101/10000) :
    S O.sheets ≤ 281/10^6 := by
  have h := (moments O.sheets).high
  rw [← O.sheets.width_sq] at h
  linarith only [h,pow_le_pow_left₀ O.sheets.width_nonneg hh 2]

theorem project (hd : DegreeGE s mu0) (O : OrderedSheets s.θ) (hp : 0 < O.sheets.width)
    (hh : O.sheets.width ≤ 101/10000) (hs : deviation O ≤ 61/10000)
    {g : ℝ} (hc : Cut O g) :
    let u := shift (S O.sheets) (opp s O) g
    K (r O+u) (v O-u) (e O) := by
  let u := shift (S O.sheets) (opp s O) g
  obtain ⟨ho,ho'⟩ := opposite hd O hp hh hs
  have h0 := O.sheets.z_nonneg.trans (moments O.sheets).low
  have hu : 0 < u := by have := hc.nonneg; unfold u shift; positivity
  have ht : u ≤ 4/10000 := by
    unfold u shift
    linarith only [min_le_left (33/100*S O.sheets) (23/100*S O.sheets+165/100*g),ho',boundS O hh]
  have hw := O.mass_one
  rw [Fin.sum_univ_four] at hw
  have hm : mr-m ≤ 1/10^15 := by norm_num [mr,nominal,m]
  have hd' (j : Fin 4) (hj : j=1 ∨ j=2) :
      O.X j*(mr-O.X j)-2*O.X 0*O.X 3 ≤ 124/100*u := by
    have ht' := mul_le_mul_of_nonneg_left hm (O.mass_nonneg j)
    have h1 := hc.coarse j hj;have h2 := hc.fine j hj; unfold deficit at h1 h2
    apply pay h0 ho hc.nonneg <;> linarith only [ht',h1,h2,max_mass O hs j]
  have hp' : 0 ≤ e O := by unfold e; linarith [O.C_le_A]
  unfold deviation at hs
  simp only [max_le_iff,abs_le] at hs
  apply projection _ _ hp' hu ht
  · apply le_trans _ (hd' 1 (Or.inl rfl))
    rw [show O.X 0 = 1-O.X 1-O.X 2-O.X 3 by linarith only [hw]]
    unfold fa r v e mr w; exact le_of_eq (by ring)
  · apply le_trans _ (hd' 2 (Or.inr rfl))
    rw [show O.X 0 = 1-O.X 1-O.X 2-O.X 3 by linarith only [hw]]
    unfold fb r v e mr w; exact le_of_eq (by ring)
  · unfold r e; rw [← le_sub_iff_add_le,abs_le]; constructor <;> linarith
  · exact abs_le.mpr hs.2.1
end
end Kuramoto.Near.Central
