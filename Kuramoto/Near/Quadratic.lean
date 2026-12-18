import Kuramoto.Near.Direction
namespace Kuramoto.Near.Ultra
open Mu0
noncomputable section
set_option maxHeartbeats 4000000

def phiA (A B C σ : ℝ) :=
  (x+σ*A)*(1+h^2/maU A B C σ+c^2/maZ A B C σ)+
  (x+σ*A-mu0)*((G*maR A B C σ+J)/2+2*h)+
  (x+σ*B)*G*maR A B C σ+(z+σ*W A B C)*J
def phiB (A B C σ : ℝ) :=
  (x+σ*B)*(1+d^2/maZ A B C σ)+
  (x+σ*B-mu0)*((G/maT A B C σ+G/maR A B C σ)/2-2*d)+
  (x+σ*C)*G/maT A B C σ+(x+σ*A)*G/maR A B C σ

lemma ratio : z = (1+qStar)*x/2 := by
  have := qStar_spec.1.1
  unfold z x;field_simp;ring
lemma zeroA (ha : 0 < a) (hb : 0 < b) :
    x*(1+h^2/a+c^2/b)-4*z*h+(x-z)*G*w = 0 := by
  rw [show h^2/a = a*ell^2 by unfold h;field_simp,
      show c^2/b = b*la^2 by unfold c;field_simp,ratio]
  unfold h
  linear_combination x*splitA
lemma zeroB (hb : 0 < b) : x*(1+d^2/b)+4*z*d+2*(x-z)*G/w = 0 := by
  rw [show d^2/b = b*lb^2 by unfold d;field_simp,ratio]
  unfold d
  linear_combination x*splitB

lemma moveU {A B C σ : ℝ} (ha : 0 < a) (hU : 0 < maU A B C σ) :
    h^2/maU A B C σ = h^2/a-σ*maV A B C σ*(h*h/(maU A B C σ*a)) := by
  field_simp; unfold maU;ring
lemma moveZ {A B C σ : ℝ} (u : ℝ) (hb : 0 < b) (hZ : 0 < maZ A B C σ) :
    u^2/maZ A B C σ = u^2/b+σ*maV A B C σ*(u*u/(maZ A B C σ*b)) := by
  field_simp;unfold maZ maU a;ring

lemma expandA {A B C σ : ℝ} (hA : |A| ≤ 1) (hB : |B| ≤ 1) (hC : |C| ≤ 1)
    (hl : 0 ≤ σ) (hu : σ ≤ 1/10^5) : phiA A B C σ = σ*ta A B C σ := by
  obtain ⟨ha,hb,hU,hZ,_⟩ := regular hA hB hC hl hu
  unfold phiA ta aa ab ac
  rw [moveU ha hU,moveZ c hb hZ,threshold]
  unfold maV maR maD W
  linear_combination zeroA ha hb

lemma expandB {A B C σ : ℝ} (hA : |A| ≤ 1) (hB : |B| ≤ 1) (hC : |C| ≤ 1)
    (hl : 0 ≤ σ) (hu : σ ≤ 1/10^5) : phiB A B C σ = σ*tb A B C σ := by
  obtain ⟨_,hb,_,hZ,hR,hT⟩ := regular hA hB hC hl hu
  have hw := wp
  have hr : G/maR A B C σ = G/w+σ*maD A B C σ*G/w/maR A B C σ := by
    field_simp; unfold maR;ring
  have ht : G/maT A B C σ = G/w-σ*maD A B C σ*G/w/maT A B C σ := by
    field_simp; unfold maT;ring
  unfold phiB tb ba bb bc
  rw [moveZ d hb hZ,threshold,mul_div_assoc (x+σ*C) G,mul_div_assoc (x+σ*A) G,hr,ht]
  unfold maV maD
  linear_combination zeroB hb
end
end Kuramoto.Near.Ultra
