import Kuramoto.Near.Slopes
import Kuramoto.Near.Rays
namespace Kuramoto.Near.Ultra
open Mu0 Finset
noncomputable section
set_option maxHeartbeats 3000000
def W (A B C : ℝ) := -A-B-C
def line (A B C : ℝ) := 1285/1000*A+2668/1000*B+1285/1000*C+12/1000
def tax (A B C : ℝ) := 152/1000*|W A B C+A/2|
def ta (A B C σ : ℝ) := aa A B C σ*A+ab A B C σ*B+ac A B C σ*C
def tb (A B C σ : ℝ) := ba A B C σ*A+bb A B C σ*B+bc A B C σ*C

lemma coarse {A B C σ : ℝ} (hA : |A| ≤ 1) (hB : |B| ≤ 1) (hC : |C| ≤ 1)
    (hl : 0 ≤ σ) (hu : σ ≤ 1/10^5) :
    ta A B C σ ≤ line A B C ∧ tb A B C σ ≤ line A B C ∧ ww A B C σ < -(1/1000) := by
  obtain ⟨p,q,r,s,t,u,h⟩ := slopes hA hB hC hl hu
  unfold ta tb line
  refine ⟨?_,?_,by linarith only [h.2]⟩
  · linarith only [p.near hA (1285/1000) (4/1000) (by norm_num),
      q.near hB (2668/1000) (4/1000) (by norm_num),r.near hC (1285/1000) (4/1000) (by norm_num)]
  · linarith only [s.near hA (1285/1000) (4/1000) (by norm_num),
      t.near hB (2668/1000) (4/1000) (by norm_num),u.near hC (1285/1000) (4/1000) (by norm_num)]

def BoundGap (D Y R : ℝ) :=
  26142/100000*D+21574/100000*Y-8504/100000*R+1/10000
def ExactGap (D Y R σ : ℝ) := x*D+z*Y-(z-x/2)*R+σ*(D*Y+R^2/2)
def OnFace (A B C : ℝ) := A=1 ∨ A= -1 ∨ B=1 ∨ B= -1 ∨ C=1 ∨ C= -1
def Cuts (A B C g : ℝ) :=
  g ≤ BoundGap (W A B C) A A ∧ g ≤ BoundGap (W A B C) A B ∧ g ≤ BoundGap (W A B C) A C ∧
  g ≤ BoundGap (W A B C) C A ∧ g ≤ BoundGap (W A B C) C B ∧ g ≤ BoundGap (W A B C) C C

lemma linear {A B C g : ℝ} (hA : |A| ≤ 1) (hB : |B| ≤ 1) (hC : |C| ≤ 1)
    (hf : OnFace A B C) (hg : g ≤ 0) (h : Cuts A B C g) :
    line A B C+tax A B C+14*g ≤ -(45/1000) := by
  simp only [Cuts,BoundGap,W] at h
  simp only [abs_le] at hA hB hC
  unfold line tax W
  rcases hf with e|e|e|e|e|e <;> rw [abs_eq_max_neg] <;> rw [max_def] <;> split <;> linarith

lemma gap_estimate {D Y R σ : ℝ} (hD : |D| ≤ 3) (hY : |Y| ≤ 1) (hR : |R| ≤ 1)
    (hl : 0 ≤ σ) (hu : σ ≤ 1/10^5) : ExactGap D Y R σ ≤ BoundGap D Y R := by
  have hx : Span (261418/10^6) (261419/10^6) x := by
    have e := close 1
    norm_num [base,approx,xt,abs_lt] at e
    constructor <;> linarith
  have hz : Span (215743/10^6) (215746/10^6) z := by
    unfold z; constructor <;> linarith [hx.1,hx.2]
  have hw : Span (-(85037/10^6)) (-(85033/10^6)) (x/2-z) := by
    constructor <;> linarith [hx.1,hx.2,hz.1,hz.2]
  have hx' : x*D ≤ 26142/100000*D+6/10^6 := by
    have h : |D/3| ≤ 1 := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<3)]; linarith
    linarith only [hx.near h (26142/100000) (2/10^6) (by norm_num)]
  have hy := hz.near hY (21574/100000) (6/10^6) (by norm_num)
  have hr := hw.near hR (-8504/100000) (7/10^6) (by norm_num)
  have hp : D*Y+R^2/2 ≤ 4 := by
    have he := mul_le_mul hD hY (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at he
    have ht := pow_le_pow_left₀ (abs_nonneg _) hR 2
    rw [sq_abs] at ht
    linarith only [he,ht,le_abs_self (D*Y)]
  unfold ExactGap BoundGap
  linarith only [hx',hy,hr,mul_le_mul_of_nonneg_left hp hl,hu]
end
end Kuramoto.Near.Ultra
