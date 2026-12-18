import Kuramoto.Near.M1Scalar
import Kuramoto.Kernel.SignCertificate
namespace Kuramoto.Near.Central.Certificate
open Finset RPoly Kuramoto.Near.Poly Mu0
noncomputable section

def q (r : ℝ) := (1-r^2/4)^2*r^2/(1+r^2/4)^4
def extra (z r : ℝ) := 23/100*z*8*r^2+4/1000*r^4+3/10^12*r^2-16/1000*r^3

def Normal (p : Packet) (c : Card) (i j : Fin c.vs.length) (z k t : ℝ) : Prop :=
  k*(q (ev p.radius t)-z)+(c.n i+c.n j)*(5/10^8*(ev p.radius t)^2) ≤
    value p c i j z t+value p c j i z t

def Exceptional (p : Packet) (c : Card) (i j : Fin c.vs.length) (z t : ℝ) : Prop :=
  -((c.n i+c.n j)*extra z (ev p.radius t)) ≤ value p c i j z t+value p c j i z t

def Derivatives (p : Packet) : Prop := ∀ d t, t ∈ UnitI →
  ev (derivative (costAt p d)) t ≤ 8

lemma normal_full {p : Packet} {c : Card} {i j : Fin c.vs.length} {z k : ℚ} {ts : Tree}
    (ok : check (ordinaryFull p c i j z k) ts = true) {t : ℝ} (ht : t ∈ UnitI) :
    Normal p c i j z k t := by
  have he := full_sound ok ht
  have h : ev (chartCos p) t = 1-(ev p.radius t)^2/4 := by
    simp [chartCos,square,ev_add,ev_scale,ev_mul,ev]; ring
  simpa only [Normal,q,h] using he

lemma normal_zero {p : Packet} {c : Card} {i j : Fin c.vs.length} {z : ℚ} {ts : Tree}
    (ok : check (pairReduced p c i j z) ts = true) {t : ℝ} (ht : t ∈ UnitI) :
    Normal p c i j z 0 t := by simpa [Normal] using zero_sound ok ht

lemma deriv_sound {p : Packet} {d : Fin 15} {ts : Tree}
    (ok : check (add [8] (scale (-1) (derivative (costAt p d)))) ts = true)
    {t : ℝ} (ht : t ∈ UnitI) : ev (derivative (costAt p d)) t ≤ 8 := by
  have h := RPoly.sound ok ht
  simp [ev_add,ev_scale,ev] at h
  linarith

lemma exceptional_sound {p : Packet} {c : Card} {i j : Fin c.vs.length} {z : ℚ} {ts : Tree}
    (hp : c.pt i = 0) (hp' : c.pt j = 0) (hz : 0 ≤ z) (hd : Derivatives p)
    (ok : check (pairExceptional p c i j z) ts = true) {t : ℝ} (ht : t ∈ UnitI) :
    Exceptional p c i j z t := by
  have aux (i j : Fin c.vs.length) (hp : c.pt j = 0) :
      (ev p.radius t)^2*ev (weighted p c i (fun f => exceptional p f z)) t ≤
        value p c i j z t+c.n i*extra z (ev p.radius t) := by
    rw [ev_weighted,mul_sum]
    unfold value Card.n
    rw [sum_mul,← sum_add_distrib]
    apply sum_le_sum; intro d hd'
    have h := mul_nonneg (by exact_mod_cast hz : (0:ℝ) ≤ z)
      (sub_nonneg.mpr (hd d t ht))
    have he := mul_nonneg (sq_nonneg (ev p.radius t)) h
    have hb : 0 ≤ (c.weight i d:ℝ) := by positivity
    rw [mul_left_comm]
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ hb
    simp only [exceptional,ev_add,ev_scale,ev,Packet.bill,Cost.bill,
      extra,Bill.J,Bill.eval,hp,Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero]
    simp only [derivative,ev_add,ev_scale] at he
    norm_num only [Rat.cast_neg,Rat.cast_one,neg_one_mul] at he
    push_cast
    nlinarith only [he]
  have h := mul_nonneg (sq_nonneg (ev p.radius t)) (RPoly.sound ok ht)
  simp only [pairExceptional,ev_add,mul_add] at h
  have ha := aux i j hp'
  have hb := aux j i hp
  unfold Exceptional
  linarith only [h,ha,hb]

lemma value_affine (p : Packet) (c : Card) (i j : Fin c.vs.length) (l h u t : ℝ) :
    value p c i j ((1-u)*l+u*h) t =
      (1-u)*value p c i j l t+u*value p c i j h t := by
  unfold value
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_congr rfl; intro d hd
  simp only [Packet.bill,Cost.bill,Bill.eval,Bill.J]
  ring

lemma normal_interpolate {p : Packet} {c : Card} {i j : Fin c.vs.length} {l h k t z : ℝ}
    (hl : Normal p c i j l k t) (hh : Normal p c i j h k t)
    (hz : z ∈ Set.Icc l h) : Normal p c i j z k t := by
  obtain ⟨u,hu,he⟩ := Kernel.Bernstein.interval_parameter (hz.1.trans hz.2) hz
  have h0 := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu.2)
  have h1 := mul_le_mul_of_nonneg_left hh hu.1
  have ez : z=(1-u)*l+u*h := by rw [he];ring
  unfold Normal at *
  rw [ez,value_affine,value_affine]
  linarith only [h0,h1]

lemma exceptional_interpolate {p : Packet} {c : Card} {i j : Fin c.vs.length} {l h t z : ℝ}
    (hl : Exceptional p c i j l t) (hh : Exceptional p c i j h t)
    (hz : z ∈ Set.Icc l h) : Exceptional p c i j z t := by
  obtain ⟨u,hu,he⟩ := Kernel.Bernstein.interval_parameter (hz.1.trans hz.2) hz
  have h0 := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hu.2)
  have h1 := mul_le_mul_of_nonneg_left hh hu.1
  have ez : z=(1-u)*l+u*h := by rw [he];ring
  unfold Exceptional extra at *
  rw [ez,value_affine,value_affine]
  linarith only [h0,h1]

lemma Normal.swap {p : Packet} {c : Card} {i j : Fin c.vs.length} {z k t : ℝ}
    (h : Normal p c i j z k t) : Normal p c j i z k t := by
  simpa only [Normal,add_comm] using h
lemma Exceptional.swap {p : Packet} {c : Card} {i j : Fin c.vs.length} {z t : ℝ}
    (h : Exceptional p c i j z t) : Exceptional p c j i z t := by
  simpa only [Exceptional,add_comm] using h
end
end Kuramoto.Near.Central.Certificate
