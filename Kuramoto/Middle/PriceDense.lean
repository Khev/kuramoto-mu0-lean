import Kuramoto.Middle.PriceLayout
import Kuramoto.Middle.HomogeneousTransport
import Kuramoto.Envelope.Middle
import Kuramoto.Near.RPoly
/-! A dense Euclidean kernel certifies conservative rational prices on the same
closed chart pieces. Comparisons use all polynomial coefficients via RPoly. -/
namespace Kuramoto.Middle.PolygonAssembly
open Kuramoto.Near Mu0 Finset Homogeneous
open PrismAssembly

def quadP (q : Quad) : RPoly.P := [q.a,q.b,q.c]
def xP (q : Piece) : RPoly.P := [q.lo,q.hi-q.lo]
def rawP (q : Poly4) : RPoly.P :=
  [(q.a:ℚ)/D,(q.b:ℚ)/D,(q.c:ℚ)/D,(q.d:ℚ)/D,(q.e:ℚ)/D]
def affP {n r} (p : Packet n r) (q : Piece) (j : Fin 4) : RPoly.P :=
  RPoly.mul (RPoly.mul (xP q) (xP q))
    (RPoly.add (RPoly.scale (6929077063695863/10^16) (quadP q.b))
      (RPoly.add (RPoly.scale (-1) (quadP (q.a j))) (RPoly.scale (p.H^2) (quadP q.d))))
def widthP (q : Piece) : RPoly.P := RPoly.mul (RPoly.mul (xP q) (xP q)) (quadP q.d)

def matchCheck {n r} (p : Packet n r) (q : Piece) (a : Patch) : Bool :=
  decide (q.j=a.j ∧ q.lo=(a.lo:ℚ)/1000 ∧ q.hi=(a.hi:ℚ)/1000) &&
  ([0,1,2,3] : List (Fin 4)).all (fun j =>
    RPoly.leaf (RPoly.add (affP p q j) (RPoly.scale (-1) (rawP (a.row.a j))))) &&
  RPoly.leaf (RPoly.add (rawP a.row.d) (RPoly.scale (-1) (widthP q)))

def PriceDominates {n r} (p : Packet n r) (ps : List Patch) : Prop :=
  ∀ a ∈ ps, ∃ q ∈ p.pieces, matchCheck p q a = true

noncomputable section
lemma ev_quadP (q : Quad) (u : ℝ) : RPoly.ev (quadP q) u=q.val u := by
  simp [quadP,RPoly.ev,Quad.val]; ring
lemma ev_xP (q : Piece) (u : ℝ) : RPoly.ev (xP q) u=q.x u := by
  simp [xP,RPoly.ev,Piece.x]
lemma ev_rawP (q : Poly4) (u : ℝ) : RPoly.ev (rawP q) u=Poly4.val u q := by
  simp [rawP,RPoly.ev,Poly4.val]; ring
lemma ev_affP {n r} (p : Packet n r) (q : Piece) (j : Fin 4) (u : ℝ) :
    RPoly.ev (affP p q j) u=(atom p q u).r.a j := by
  simp only [affP,RPoly.ev_mul,RPoly.ev_add,RPoly.ev_scale,ev_quadP,ev_xP,
    Rat.cast_neg,Rat.cast_one,Rat.cast_pow]
  change _=(q.x u)^2*(m*q.b.val u-(q.a j).val u)+(q.x u)^2*q.d.val u*(p.H:ℝ)^2
  norm_num [m]; ring
lemma ev_widthP (q : Piece) (u : ℝ) : RPoly.ev (widthP q) u=q.x u^2*q.d.val u := by
  simp only [widthP,RPoly.ev_mul,ev_quadP,ev_xP]; ring

lemma match_sound {n r} {p : Packet n r} {q : Piece} {a : Patch}
    (h : matchCheck p q a = true) {u : ℝ} (hu : u ∈ UnitI) :
    q.j=(a.pt u).j ∧ q.x u=(a.pt u).x ∧
      (∀ j, (a.pt u).r.a j ≤ (atom p q u).r.a j) ∧ (atom p q u).r.d ≤ (a.pt u).r.d := by
  simp only [matchCheck,Bool.and_eq_true] at h
  obtain ⟨hj,hl,hr⟩ := of_decide_eq_true h.1.1
  refine ⟨hj,?_,?_,?_⟩
  · have el := congrArg (fun x : ℚ => (x:ℝ)) hl
    have er := congrArg (fun x : ℚ => (x:ℝ)) hr
    push_cast at el er
    simp only [Piece.x,Patch.pt,el,er]; ring
  · intro j
    have hm : j ∈ ([0,1,2,3] : List (Fin 4)) := by fin_cases j <;> decide
    have he := RPoly.leaf_sound (List.all_eq_true.mp h.1.2 j hm) hu
    rw [RPoly.ev_add,RPoly.ev_scale,ev_affP,ev_rawP] at he
    change Poly4.val u (a.row.a j) ≤ _
    norm_num at he; linarith
  · have he := RPoly.leaf_sound h.2 hu
    rw [RPoly.ev_add,RPoly.ev_scale,ev_widthP,ev_rawP] at he
    change (q.x u)^2*q.d.val u ≤ Poly4.val u a.row.d
    norm_num at he; linarith

lemma envelopeChecks_opposite {n r} (p : Packet n r) (hs : PacketSigns p) :
    EnvelopeChecks p (fun l a => (p.omega:ℝ)*Bounds.opp l.j a.j) := by
  have hf : (0:ℝ)≤p.fee := by
    have hv := hs.valid
    simp only [Homogeneous.checked,Bool.and_eq_true] at hv
    exact_mod_cast (of_decide_eq_true hv.1.2).2.2.1
  have hh := envelopeChecks_of_signs p hs
  intro q hq a ha u hu v hv
  obtain ⟨h0,h1⟩ := hh q hq a ha u hu v hv
  refine ⟨h0,le_trans ?_ h1⟩
  apply add_le_add (le_refl _)
  let l := atom p q u
  let b := atom p a v
  have hop : 0≤Bounds.opp l.j b.j := by unfold Bounds.opp; split <;> norm_num
  have hloss : 0≤1-(l.co*b.co+l.si*b.si) := by
    rw [chart_loss]
    exact div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) (chartD_pos l.x).le) (chartD_pos b.x).le)
  unfold packetCharge
  split_ifs <;> nlinarith only [mul_nonneg hf hop,mul_nonneg hf hloss]

theorem priceVerified_of_dense {n r} (p : Packet n r) (hs : PacketSigns p)
    {ps : List Patch} (hmatches : PriceDominates p ps) : PriceVerified ps 1000 := by
  intro V _ _ s hd O t b f hf hj hx
  have witnesses (v : V) : ∃ (q : Piece) (u : ℝ), q ∈ p.pieces ∧ u ∈ UnitI ∧
      q.j=(f v).j ∧ q.x u=(f v).x ∧
      (∀ j, (f v).r.a j ≤ (atom p q u).r.a j) ∧ (atom p q u).r.d ≤ (f v).r.d := by
    obtain ⟨a,ha,u,hu,he⟩ := hf v
    obtain ⟨q,hq,hm⟩ := hmatches a ha
    rw [he,point1000]
    exact ⟨q,u,hq,hu,match_sound hm hu⟩
  choose q u hq hu hjq hxq hA hD using witnesses
  have safe := HomogeneousTransport.sampled_safe p hs.valid (envelopeChecks_opposite p hs)
    hd O t b q u hq hu (fun v => (hjq v).trans (hj v)) (fun v => (hxq v).trans (hx v))
  have eq (v : V) :
      (∑ j,(atom p (q v) (u v)).r.a (axes t b j)*O.X j)-
        (atom p (q v) (u v)).r.d*O.sheets.z =
      (q v).x (u v)^2*(m*(q v).b.val (u v)-
        (∑ j,((q v).a (axes t b j)).val (u v)*O.X j)+
        (q v).d.val (u v)*((p.H:ℝ)^2-O.sheets.z)) := by
    change (∑ j, ((q v).x (u v)^2*(m*(q v).b.val (u v)-((q v).a (axes t b j)).val (u v))+
      (q v).x (u v)^2*(q v).d.val (u v)*(p.H:ℝ)^2)*O.X j)-_ = _
    change (∑ j, ((q v).x (u v)^2*(m*(q v).b.val (u v)-((q v).a (axes t b j)).val (u v))+
      (q v).x (u v)^2*(q v).d.val (u v)*(p.H:ℝ)^2)*O.X j)-
      (q v).x (u v)^2*(q v).d.val (u v)*O.sheets.z = _
    have hm := O.mass_one
    simp only [Fin.sum_univ_four] at hm ⊢
    linear_combination ((q v).x (u v)^2*(m*(q v).b.val (u v)+(q v).d.val (u v)*(p.H:ℝ)^2))*hm
  have hmean : avg (fun v => (∑ j,(atom p (q v) (u v)).r.a (axes t b j)*O.X j)-
      (atom p (q v) (u v)).r.d*O.sheets.z) ≤ 0 := by
    simp_rw [eq]
    have ho : (0:ℝ)≤p.omega := by
      have hv := hs.valid
      simp only [Homogeneous.checked,Bool.and_eq_true] at hv
      exact_mod_cast (of_decide_eq_true hv.1.2).2.1
    linarith only [safe,mul_nonneg (div_nonneg ho (by norm_num : (0:ℝ)≤2))
      (OrderedBudget.opposite_nonneg O)]
  apply le_trans (avg_mono _) hmean
  intro v
  apply sub_le_sub
  · apply sum_le_sum; intro j _
    exact mul_le_mul_of_nonneg_right (hA v (axes t b j)) (O.mass_nonneg j)
  · exact mul_le_mul_of_nonneg_right (hD v) (by rw [← O.sheets.width_sq]; positivity)
end
end Kuramoto.Middle.PolygonAssembly
