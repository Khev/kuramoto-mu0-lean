from pathlib import Path
import re
D=dict(re.findall(r'^def (\w+) \(V r t : ℝ\) := (.+)$',Path('lean/Kuramoto/Near/U1AngularData.lean').read_text(),re.M))
def deps(keys,stops=('n109',)):
 seen=set()
 def rec(k):
  if k in seen or k in stops:return
  seen.add(k)
  for d in re.findall(r'\bn\d+\b',D[k]):rec(d)
 for k in keys:rec(k)
 return sorted(seen,reverse=True)
s='''import Kuramoto.Near.U1LocalBudget
namespace Kuramoto.Near.Ultra.AngularData
open Kuramoto.Mu0 Finset
noncomputable section
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false

def cubicRa (V : ℝ) := 1/4+h^2/(a+V)+c^2/(b-V)
def cubicRb (V : ℝ) := 1/4+d^2/(b-V)
def cubicRc (V : ℝ) := 3/4+2*c*d/(b-V)
def cubicDelta (V r : ℝ) := r^3*kb-(1+r)*(cubicRa V+cubicRb V*r^2+cubicRc V*r)
def cubicKA (r : ℝ) := (J-G*r)/2+2*c
'''
s+='lemma data_kb (V r t : ℝ) : n109 V r t = kb := by\n  simp only ['+','.join(deps(['n109'],stops=()))+']\n  norm_num [kb,cube,ra,rb,rc,Ultra.kap,J]\n  ring\n'
expr=[('(X 1-X 3)*(1/4+(31/40)^2/(b-V))'),
 '(-620)*(2*X 0+X 1-mu0)+X 1*cubicKA r+(X 0+X 1+X 2-mu0)*cubicDelta V r+(X 2-X 0)*cubicRa V',
 'G*X 2*(1/r-1/t)/2+(X 1-X 3)*(kb-cubicRb V)',
 '-((-620)*(2*X 0+X 3-mu0)+X 3*cubicKA t+(X 0+X 3+X 2-mu0)*cubicDelta V t+(X 2-X 0)*cubicRa V)']
for i in range(4):
 keys=[k for k in [f'same{i}_3_0',f'adj{i}_3_0',f'adj{(i-1)%4}_0_3',f'b3{i}'] if k in D]
 s+=f'lemma Q{i}_3_compact (V r t : ℝ) (X : Fin 4 → ℝ) : Q{i}_3 V r t X =\n    {expr[i]} := by\n'
 s+='  simp only ['+','.join([f'Q{i}_3','b3','cubicRa','cubicRb','cubicRc','cubicDelta','cubicKA','J','data_kb']+deps(keys))+']\n  norm_num\n  ring\n'
s+='''
lemma cubic_base : x*cubicKA w+(x-z)*(cubicDelta 0 w+cubicRa 0) = 0 := by
  have he := cubic
  simp only [cubicKA,cubicDelta,cubicRa,cubicRb,cubicRc,delta,cube,ra,rb,rc,Ultra.kap,add_zero,sub_zero] at *
  linear_combination he

def diffRa (v V : ℝ) := v*(-h^2/((a+V)*a)+c^2/((b-V)*b))
def diffRb (v V : ℝ) := v*d^2/((b-V)*b)
def diffRc (v V : ℝ) := v*2*c*d/((b-V)*b)
def diffDelta (v V dr r : ℝ) :=
  dr*((kb-cubicRb V)*(r^2+r*w+w^2)-(cubicRb V+cubicRc V)*(r+w)-(cubicRa V+cubicRc V))-
    (1+w)*(diffRa v V+diffRb v V*w^2+diffRc v V*w)

lemma diffRa_identity {v σ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hU : a+σ*v ≠ 0) (hZ : b-σ*v ≠ 0) :
    cubicRa (σ*v)-cubicRa 0 = σ*diffRa v (σ*v) := by
  simp only [cubicRa,diffRa,add_zero,sub_zero]
  field_simp
  <;> ring
lemma diffRb_identity {v σ : ℝ} (hb : b ≠ 0) (hZ : b-σ*v ≠ 0) :
    cubicRb (σ*v)-cubicRb 0 = σ*diffRb v (σ*v) := by
  simp only [cubicRb,diffRb,sub_zero]
  field_simp
  <;> ring
lemma diffRc_identity {v σ : ℝ} (hb : b ≠ 0) (hZ : b-σ*v ≠ 0) :
    cubicRc (σ*v)-cubicRc 0 = σ*diffRc v (σ*v) := by
  simp only [cubicRc,diffRc,sub_zero]
  field_simp
  <;> ring
lemma diffDelta_identity {v dr σ : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hU : a+σ*v ≠ 0) (hZ : b-σ*v ≠ 0) :
    cubicDelta (σ*v) (w+σ*dr)-cubicDelta 0 w =
      σ*diffDelta v (σ*v) dr (w+σ*dr) := by
  have h0 := diffRa_identity ha hb hU hZ
  have h1 := diffRb_identity hb hZ
  have h2 := diffRc_identity hb hZ
  unfold cubicDelta diffDelta
  linear_combination (-(1+w))*h0+(-(1+w)*w^2)*h1+(-(1+w)*w)*h2

def cubicResidual (A B C σ : ℝ) :=
  A*cubicKA (maR A B C σ)+x*G*maD A B C σ/2+
  (W A B C+A+B)*cubicDelta (σ*maV A B C σ) (maR A B C σ)+
  (B-W A B C)*cubicRa (σ*maV A B C σ)+
  (x-z)*(diffDelta (maV A B C σ) (σ*maV A B C σ) (-maD A B C σ) (maR A B C σ)+
    diffRa (maV A B C σ) (σ*maV A B C σ))

lemma Q1_3_axis {A B C σ : ℝ} (hA : |A| ≤ 1) (hB : |B| ≤ 1) (hC : |C| ≤ 1)
    (hl : 0 ≤ σ) (hu : σ ≤ 1/10^5) :
    Q1_3 (σ*maV A B C σ) (maR A B C σ) (maT A B C σ) (axisMass A B C σ) =
      σ*((-1240)*(W A B C+A/2)+cubicResidual A B C σ) := by
  obtain ⟨ha,hb,hU,hZ,_⟩ := regular hA hB hC hl hu
  have hU' : a+σ*maV A B C σ ≠ 0 := hU.ne'
  have hZ' : b-σ*maV A B C σ ≠ 0 := by convert hZ.ne' using 1 <;> unfold maZ maU a <;> ring
  have h0 := diffRa_identity ha.ne' hb.ne' hU' hZ'
  have h1 := diffDelta_identity (dr := -maD A B C σ) ha.ne' hb.ne' hU' hZ'
  have hr : w+σ*(-maD A B C σ) = maR A B C σ := by unfold maR;ring
  rw [hr] at h1
  rw [Q1_3_compact]
  simp only [axisMass,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.reduceFinMk]
  unfold cubicResidual
  rw [threshold]
  have hk : cubicKA (maR A B C σ)-cubicKA w = σ*G*maD A B C σ/2 := by
    unfold cubicKA maR;ring
  linear_combination cubic_base+x*hk+(x-z)*h0+(x-z)*h1

lemma Q3_3_reflect (A B C σ : ℝ) :
    Q3_3 (σ*maV A B C σ) (maR A B C σ) (maT A B C σ) (axisMass A B C σ) =
      -Q1_3 (σ*maV C B A σ) (maR C B A σ) (maT C B A σ) (axisMass C B A σ) := by
  rw [Q3_3_compact,Q1_3_compact]
  have hv : maV C B A σ=maV A B C σ := by unfold maV;ring
  have hr : maR C B A σ=maT A B C σ := by unfold maR maT maD;ring
  have hw : W C B A=W A B C := by unfold W;ring
  simp only [axisMass,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.cons_val_three,Matrix.cons_val_succ,Matrix.vecHead,Matrix.vecTail,Function.comp_apply,Fin.reduceFinMk,hv,hr,hw]
'''
s+='end\nend Kuramoto.Near.Ultra.AngularData\n'
Path('lean/Kuramoto/Near/U1CubicIdentity.lean').write_text(s)
