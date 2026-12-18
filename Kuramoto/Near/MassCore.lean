import Kuramoto.Near.Quadratic
import Kuramoto.Near.Short
namespace Kuramoto.Near.Ultra
open Mu0 Finset
noncomputable section
set_option maxHeartbeats 2000000
variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}

structure Axis (O : OrderedSheets s.θ) (A B C σ : ℝ) : Prop where
  hA : |A| ≤ 1
  hB : |B| ≤ 1
  hC : |C| ≤ 1
  hf : OnFace A B C
  hl : 0 ≤ σ
  hu : σ ≤ 1/10^5
  mw : O.X 0 = z+σ*W A B C
  ma : O.X 1 = x+σ*A
  mb : O.X 2 = x+σ*B
  mc : O.X 3 = x+σ*C

omit [Nonempty V] in
lemma axis (O : OrderedSheets s.θ) (ht : Kuramoto.Near.Central.Tight O)
    (hd : CentralDomain O) : ∃ A B C σ, Axis O A B C σ := by
  rcases hd with he|⟨σ,f,hl,_,hz,he,hf,j,hj,hr⟩
  · refine ⟨1,0,0,0,?_⟩
    constructor <;> norm_num [OnFace,he,base]
  · have hw := he 0
    have hA := he 1
    have hB := he 2
    have hC := he 3
    norm_num [base] at hw hA hB hC
    rw [Fin.sum_univ_four] at hz
    have he' : f 0 = W (f 1) (f 2) (f 3) := by unfold W;linarith only [hz]
    rw [he'] at hw
    have hu := ht j
    rw [he j,add_sub_cancel_left,abs_mul,abs_of_nonneg hl] at hu
    have h1 : |f j| = 1 := by rcases hr with h|h <;> simp [h]
    rw [h1,mul_one] at hu
    refine ⟨f 1,f 2,f 3,σ,hf 1 (by decide),hf 2 (by decide),hf 3 (by decide),
      ?_,hl,hu,hw,hA,hB,hC⟩
    unfold OnFace
    fin_cases j <;> simp at hj hr ⊢ <;> tauto

structure Paid (O : OrderedSheets s.θ) (A B C σ : ℝ) : Prop extends Axis O A B C σ where
  pw : ww A B C σ < -(1/1000)
  pa : phiA A B C σ + σ*tax A B C ≤ 126/10*O.sheets.radianSq - 45/1000*σ
  pb : phiB A B C σ ≤ 126/10*O.sheets.radianSq - 45/1000*σ
  pc : phiA C B A σ + σ*tax C B A ≤ 126/10*O.sheets.radianSq - 45/1000*σ

variable {A B C σ : ℝ} {O : OrderedSheets s.θ}

omit [Nonempty V] in
lemma Axis.cuts (e : Input O) (a : Axis O A B C σ) (hp : 0 < σ) :
    Cuts A B C (-(9/10)*O.sheets.radianSq/σ) := by
  have hd : |W A B C| ≤ 3 := by
    unfold W; rw [abs_le]; constructor <;> linarith [abs_le.mp a.hA,abs_le.mp a.hB,abs_le.mp a.hC]
  have core (Y R : ℝ) (hY : |Y| ≤ 1) (hR : |R| ≤ 1)
      (h : -(9/10)*O.sheets.radianSq ≤
        (z+σ*W A B C)*(x+σ*Y)-(x+σ*R)*(mu0-(x+σ*R))/2) :
      -(9/10)*O.sheets.radianSq/σ ≤ BoundGap (W A B C) Y R := by
    apply le_trans _ (gap_estimate hd hY hR a.hl a.hu)
    rw [div_le_iff₀ hp]; apply h.trans_eq
    unfold ExactGap
    rw [threshold]; ring
  have hw (j) := e.sharp j 0
  have hc (j) := e.sharp j 3
  simp only [gap,show (0:Fin 4)+1=1 by decide,show (3:Fin 4)+1=0 by decide,a.mw,a.ma,
    a.mc,mul_comm (x+σ*C) (z+σ*W A B C)] at hw hc
  refine ⟨core A A a.hA a.hA ?_,core A B a.hA a.hB ?_,core A C a.hA a.hC ?_,
    core C A a.hC a.hA ?_,core C B a.hC a.hB ?_,core C C a.hC a.hC ?_⟩
  · simpa only [a.ma] using hw 1
  · simpa only [a.mb] using hw 2
  · simpa only [a.mc] using hw 3
  · simpa only [a.ma] using hc 1
  · simpa only [a.mb] using hc 2
  · simpa only [a.mc] using hc 3

theorem paid (e : Input O) (a : Axis O A B C σ) : Paid O A B C σ := by
  obtain ⟨ha,hb,hw⟩ := coarse a.hA a.hB a.hC a.hl a.hu
  have hc := (coarse a.hC a.hB a.hA a.hl a.hu).1
  have he := expandA a.hA a.hB a.hC a.hl a.hu
  have hf := expandB a.hA a.hB a.hC a.hl a.hu
  have hj := expandA a.hC a.hB a.hA a.hl a.hu
  have hn := O.sheets.z_nonneg.trans O.sheets.radianSq_bounds.1
  rcases a.hl.eq_or_lt with h|h
  · subst σ; refine ⟨a,hw,?_,?_,?_⟩ <;> linarith only [he,hf,hj,hn]
  let g := -(9/10)*O.sheets.radianSq/σ
  have hg : g ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h.le
  have eq : g*σ = -(9/10)*O.sheets.radianSq := div_mul_cancel₀ _ h.ne'
  have ct := a.cuts e h
  have ct' : Cuts C B A g := by
    unfold Cuts; rw [show W C B A = W A B C by unfold W;ring]
    unfold Cuts at ct; unfold g; tauto
  have hs : OnFace C B A := by have := a.hf;unfold OnFace at *;tauto
  have hm := linear a.hA a.hB a.hC a.hf hg ct
  have hm' := linear a.hC a.hB a.hA hs hg ct'
  have hx : 0 ≤ tax A B C := by unfold tax; positivity
  refine ⟨a,hw,?_,?_,?_⟩
  · linarith only [he,eq,mul_le_mul_of_nonneg_right ha h.le,mul_le_mul_of_nonneg_right hm h.le]
  · linarith only [hf,eq,mul_le_mul_of_nonneg_right hb h.le,mul_le_mul_of_nonneg_right hm h.le,
      mul_nonneg hx h.le]
  · linarith only [hj,eq,mul_le_mul_of_nonneg_right hc h.le,mul_le_mul_of_nonneg_right hm' h.le]

def TestsOnCore : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (s : Far.St V), DegreeGE s mu0 →
    ∀ O : OrderedSheets s.θ, 0 < O.sheets.width → O.sheets.width ≤ 1/10^8 →
      0 < O.sheets.radianSq → O.sheets.radianSq ≤ (1/500000:ℝ)^2 → Input O →
      Kuramoto.Near.Central.Tight O → ∀ A B C σ, Paid O A B C σ → Central O

theorem core (u : TestsOnCore) : Kuramoto.Near.Central.Core := by
  intro V _ _ s hd O hp hh hl hu hi ht he
  obtain ⟨A,B,C,σ,ha⟩ := axis O ht he
  exact u V s hd O hp hh hl hu hi ht A B C σ (paid hi ha)
end
end Kuramoto.Near.Ultra
