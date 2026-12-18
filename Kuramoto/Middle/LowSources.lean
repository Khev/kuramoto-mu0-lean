import Kuramoto.Middle.LowLayout
import Kuramoto.Middle.HomPriceProxy
import Kuramoto.Middle.PriceDense
namespace Kuramoto.Middle.LowSources
open Kuramoto.Near Mu0 Finset Homogeneous LowLayout
open PolygonAssembly (point)
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def zero : Fin 7 → ℚ := fun _ => 0

theorem raw {ps : List Patch} {N : ℕ} (hv : PolygonAssembly.PriceVerified ps N)
    (t j : Fin 4) (r : Bool) (H : ℚ) : PaidVerified ps N t r zero zero 0 j H := by
  intro V _ _ s hd O hz f hf hj hx
  have h := hv V s hd O t r f hf hj hx
  simpa [qextra,zero] using h

def proxyCheck {n r} (p : Packet n r) (S : ℤ) (N : ℕ) (q : Piece) (a : Patch) : Bool :=
  decide (q.j=a.j ∧ q.lo=(a.lo:ℚ)/N ∧ q.hi=(a.hi:ℚ)/N) &&
  HomPriceProxy.check p q S 0 0 false a

def Proxies {n r} (p : Packet n r) (S : ℤ) (N : ℕ) (ps : List Patch) : Prop :=
  ∀ a∈ps,∃ q∈p.pieces,proxyCheck p S N q a=true

lemma proxy_sound {n r} (p : Packet n r) (S : ℤ) (N : ℕ) (q : Piece) (a : Patch)
    (h : proxyCheck p S N q a=true) (X : Fin 4 → ℝ) (hX : ∑ k,X k=1)
    (t : Fin 4) (b : Bool) (z u : ℝ) :
    q.j=(point N a u).j ∧ q.x u=(point N a u).x ∧
    (∑ k,(point N a u).r.a (axes t b k)*X k)-(point N a u).r.d*z=
      (S:ℝ)*(q.x u)^2*(m*q.b.val u-(∑ k,(q.a (axes t b k)).val u*X k)+q.d.val u*((p.H:ℝ)^2-z)) := by
  simp only [proxyCheck,Bool.and_eq_true] at h
  obtain ⟨hm,hp⟩ := h
  obtain ⟨hj,hl,hh⟩ := of_decide_eq_true hm
  refine ⟨hj,?_,?_⟩
  · have h0 := congrArg (fun q : ℚ => (q:ℝ)) hl
    have h1 := congrArg (fun q : ℚ => (q:ℝ)) hh
    push_cast at h0 h1
    simp only [Piece.x,point,h0,h1]
    ring
  · obtain ⟨ha,hd⟩ := of_decide_eq_true hp
    simp only [point,Row.map]
    simp_rw [HomPriceProxy.poly_sound (ha _),HomPriceProxy.price_eval,
      HomPriceProxy.poly_sound hd,HomPriceProxy.width_eval]
    simp [HomPriceProxy.gamma]
    simp only [Fin.sum_univ_four] at hX ⊢
    linear_combination (S:ℝ)*(q.x u)^2*(m*q.b.val u+q.d.val u*(p.H:ℝ)^2)*hX

lemma choose_proxy {n r} (p : Packet n r) (S : ℤ) (N : ℕ) (ps : List Patch)
    (hm : Proxies p S N ps) {V : Type} (f : V → Atom)
    (hf : ∀ v,∃ a∈ps,∃ u∈UnitI,f v=point N a u) :
    ∃ (q : V → Piece) (u : V → ℝ), (∀ v,q v∈p.pieces) ∧ (∀ v,u v∈UnitI) ∧
      (∀ v,(q v).j=(f v).j) ∧ (∀ v,(q v).x (u v)=(f v).x) ∧
      (∀ (X : Fin 4 → ℝ), (∑ k,X k=1) → ∀ t b z v,
        (∑ k,(f v).r.a (axes t b k)*X k)-(f v).r.d*z=
          (S:ℝ)*(q v).x (u v)^2*(m*(q v).b.val (u v)-
          (∑ k,((q v).a (axes t b k)).val (u v)*X k)+(q v).d.val (u v)*((p.H:ℝ)^2-z))) := by
  choose a ha u hu he using hf
  choose q hq hh using fun v => hm (a v) (ha v)
  refine ⟨q,u,hq,hu,?_,?_,?_⟩
  · intro v; rw [he]; exact (proxy_sound p S N (q v) (a v) (hh v) (fun _ => 1/4) (by norm_num) 0 false 0 (u v)).1
  · intro v; rw [he]; exact (proxy_sound p S N (q v) (a v) (hh v) (fun _ => 1/4) (by norm_num) 0 false 0 (u v)).2.1
  · intro X hX t b z v; rw [he]; exact (proxy_sound p S N (q v) (a v) (hh v) X hX t b z (u v)).2.2

/-- Retain the real opposite budget in an uncredited homogeneous source. -/
theorem homogeneous {n r} (p : Packet n r) (hs : PacketSigns p) (S : ℤ) (hS : 0≤S)
    (N : ℕ) (ps : List Patch) (hm : Proxies p S N ps)
    (t j : Fin 4) (b : Bool) (H : ℚ) :
    PaidVerified ps N t b zero zero (S*p.omega) j H := by
  intro V _ _ s hd O hz f hf hj hx
  obtain ⟨q,u,hq,hu,hj',hx',he⟩ := choose_proxy p S N ps hm f hf
  have h := HomogeneousTransport.sampled_safe p hs.valid
    (PolygonAssembly.envelopeChecks_opposite p hs) hd O t b q u hq hu
    (fun v => (hj' v).trans (hj v)) (fun v => (hx' v).trans (hx v))
  have hSr : (0:ℝ)≤S := by exact_mod_cast hS
  have hscaled := mul_nonpos_of_nonneg_of_nonpos hSr h
  have hp (v) := he O.X O.mass_one t b O.sheets.z v
  simp_rw [hp]
  simp only [zero,qextra,Rat.cast_mul,Rat.cast_intCast,Rat.cast_zero,zero_mul,mul_zero,
    Finset.sum_const_zero,add_zero]
  simp_rw [mul_assoc]
  rw [avg_mul]
  linarith only [hscaled]

/-- Coefficients of the true mass tilt, in the ordered seven-moment basis. -/
def tilt (theta : ℚ) : Fin 7 → ℚ := ![-theta,0,0,theta,0,-theta^2/2,1]
def scaled (a : ℚ) (c : Fin 7 → ℚ) : Fin 7 → ℚ := fun d => a*c d

lemma tilt_eval (theta : ℚ) (j : Fin 4) (hj : j=1 ∨ j=2) (X : Fin 4 → ℝ)
    (hX : ∑ k,X k=1) (z : ℝ) :
    qextra (tilt theta) X z (Middle.debit j (X 1,X 2,X 3))=massTilt j theta X := by
  rcases hj with rfl|rfl <;>
    norm_num [qextra,tilt,Middle.debit,Middle.maxcoord,Middle.totalWC,massTilt,Fin.sum_univ_four]
  all_goals simp only [Fin.sum_univ_four] at hX
  all_goals rw [show X 0=1-X 1-X 2-X 3 by linarith only [hX]]; ring

lemma scaled_eval (a : ℚ) (c : Fin 7 → ℚ) (X : Fin 4 → ℝ) (z F : ℝ) :
    qextra (scaled a c) X z F=(a:ℝ)*qextra c X z F := by
  simp only [qextra,scaled,Rat.cast_mul,Fin.sum_univ_four]; ring

/-- Actual incident credit with multiplier one or q/H². -/
theorem credited {n r} (p : Packet n r) (hs : PacketSigns p) (S : ℤ) (hS : 0≤S)
    (N : ℕ) (ps : List Patch) (hm : Proxies p S N ps)
    (t j : Fin 4) (hj0 : j=1 ∨ j=2) (b : Bool)
    (hi : p.inc=4 ∨ p.inc.val=(axes t b j).val) (theta H : ℚ) (hH : 0<H) (useQ : Bool) :
    PaidVerified ps N t b
      (if useQ then zero else scaled (S*p.fee) (tilt theta))
      (if useQ then scaled (S*p.fee/H^2) (tilt theta) else zero)
      (S*p.omega) j H := by
  intro V _ _ s hd O hz f hf hj hx
  obtain ⟨q,u,hq,hu,hj',hx',he⟩ := choose_proxy p S N ps hm f hf
  have hHr : (0:ℝ)<H := by exact_mod_cast hH
  let R : V → ℝ := if useQ then (fun v => O.sheets.q v/(H:ℝ)^2) else fun _ => 1
  have hR : (∀ v,0≤R v) ∧ avg R≤1 := by
    cases useQ
    · change (∀ v : V,(0:ℝ)≤1) ∧ avg (fun _ : V => (1:ℝ))≤1
      exact ⟨fun _ => zero_le_one,by rw [avg_const]⟩
    · exact Budget.q_bounds O.sheets hHr hz
  have h := M6Transport.credited p hs hd O j t b hi q u hq hu
    (fun v => (hj' v).trans (hj v)) (fun v => (hx' v).trans (hx v)) theta R hR.1 hR.2
  have hSr : (0:ℝ)≤S := by exact_mod_cast hS
  have hscaled := mul_le_mul_of_nonneg_left h hSr
  have hp (v) := he O.X O.mass_one t b O.sheets.z v
  have ht : Middle.debit j (Exterior.abc O)=Middle.debit j (O.X 1,O.X 2,O.X 3) := rfl
  have hz0 (X : Fin 4 → ℝ) (z F : ℝ) : qextra zero X z F=0 := by simp [qextra,zero]
  have hex (v : V) :
      qextra (if useQ then zero else scaled (S*p.fee) (tilt theta)) O.X O.sheets.z (Middle.debit j (Exterior.abc O))+
      O.sheets.q v*qextra (if useQ then scaled (S*p.fee/H^2) (tilt theta) else zero) O.X O.sheets.z (Middle.debit j (Exterior.abc O))=
      (S:ℝ)*(p.fee:ℝ)*(R v*massTilt j theta O.X) := by
    cases useQ <;> simp only [Bool.false_eq_true,↓reduceIte,hz0,scaled_eval,ht,
      tilt_eval theta j hj0 O.X O.mass_one O.sheets.z,zero_add,mul_zero,add_zero]
    all_goals dsimp only [R]; norm_num only [Bool.false_eq_true,↓reduceIte,Rat.cast_mul,Rat.cast_intCast,Rat.cast_div,Rat.cast_pow]; ring
  have hp' (v : V) :
      (∑ k,(f v).r.a (axes t b k)*O.X k)-(f v).r.d*O.sheets.z+
      qextra (if useQ then zero else scaled (S*p.fee) (tilt theta)) O.X O.sheets.z (Middle.debit j (Exterior.abc O))+
      O.sheets.q v*qextra (if useQ then scaled (S*p.fee/H^2) (tilt theta) else zero) O.X O.sheets.z (Middle.debit j (Exterior.abc O))=
      (S:ℝ)*((q v).x (u v)^2*(m*(q v).b.val (u v)-
        (∑ k,((q v).a (axes t b k)).val (u v)*O.X k)+(q v).d.val (u v)*((p.H:ℝ)^2-O.sheets.z))+
        (p.fee:ℝ)*(R v*massTilt j theta O.X)) := by
    rw [add_assoc,hex,hp]; ring
  simp_rw [hp']
  rw [avg_mul]
  norm_num only [Rat.cast_mul,Rat.cast_intCast]
  linarith only [hscaled]
end
end Kuramoto.Middle.LowSources
