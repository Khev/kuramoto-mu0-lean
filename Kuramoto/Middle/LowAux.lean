import Kuramoto.Middle.LowSources
namespace Kuramoto.Middle.LowAux
open Kuramoto.Near Mu0 Finset Homogeneous LowLayout LowSources
open PolygonAssembly (point)
noncomputable section
set_option maxHeartbeats 0

def xPiece (a : Patch) (N : ℕ) : Piece :=
  ⟨a.j,(a.lo:ℚ)/N,(a.hi:ℚ)/N,⟨0,0,0⟩,⟨0,0,0⟩,fun _ => ⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
def alpha (S : ℤ) (j : Fin 4) (a : Patch) (k : Fin 4) : Quad :=
  ⟨if a.j=j+2 ∨ k=j+2 then 0 else -(S:ℚ)/2,0,0⟩
def check (S : ℤ) (j : Fin 4) (N : ℕ) (a : Patch) : Bool :=
  decide ((∀ k,HomPriceProxy.checkPoly (a.row.a k) (HomPriceProxy.square (xPiece a N) (alpha S j a k))=true) ∧
    HomPriceProxy.checkPoly a.row.d (fun _ => 0)=true)

lemma xeq (a : Patch) (N : ℕ) (u : ℝ) : (xPiece a N).x u=(point N a u).x := by
  unfold xPiece Piece.x point
  push_cast
  ring

lemma cost (S : ℤ) (j : Fin 4) (N : ℕ) (a : Patch) (h : check S j N a=true)
    (X : Fin 4 → ℝ) (hs : ∑ k,X k=1) (z u : ℝ) :
    (∑ k,(point N a u).r.a k*X k)-(point N a u).r.d*z=
      -(S:ℝ)/2*(1-X (j+2))*(1-(if a.j=j+2 then 1 else 0))*(point N a u).x^2 := by
  obtain ⟨ha,hd⟩ := of_decide_eq_true h
  simp only [point,Row.map]
  simp_rw [HomPriceProxy.poly_sound (ha _),HomPriceProxy.square_eval,HomPriceProxy.poly_sound hd]
  simp only [HomPriceProxy.evalPoly,zero_mul,mul_zero,add_zero]
  have he : ∑ k,(alpha S j a k).val u*X k=
      -(S:ℝ)/2*(1-X (j+2))*(1-(if a.j=j+2 then 1 else 0)) := by
    by_cases hj : a.j=j+2
    · simp [alpha,Quad.val,hj]
    · have hr : ∑ k, (if k=j+2 then (0:ℝ) else -(S:ℝ)/2)*X k=
          -(S:ℝ)/2*(1-X (j+2)) := by
        have ee : ∀ k : Fin 4,(if k=j+2 then (0:ℝ) else -(S:ℝ)/2)*X k=
            -(S:ℝ)/2*X k+(if k=j+2 then (S:ℝ)/2*X k else 0) := by
          intro k; split_ifs <;> ring
        simp_rw [ee]
        rw [sum_add_distrib,← mul_sum,hs]
        simp
        ring
      have hee (k : Fin 4) : (alpha S j a k).val u=(if k=j+2 then 0 else -(S:ℝ)/2) := by
        by_cases hk : k=j+2 <;> simp [alpha,Quad.val,hj,hk]
      simpa only [hee,if_neg hj,sub_zero,mul_one] using hr
  norm_num only [Rat.cast_zero,zero_mul,mul_zero,zero_add,add_zero,sub_zero,Int.cast_zero]
  simp_rw [mul_assoc]
  rw [← mul_sum,he,xeq]
  simp only [point]
  push_cast
  ring

/-- Exact ordered L31 auxiliary mean for multiplier one or q/H². -/
theorem paid (S : ℤ) (hS : 0≤S) (j : Fin 4) (hj : j=1 ∨ j=2) (N : ℕ)
    (ps : List Patch) (hc : ∀ a∈ps,check S j N a=true)
    (theta H : ℚ) (hH : 0<H) (useQ : Bool) :
    PaidVerified ps N 0 false
      (if useQ then zero else scaled S (tilt theta))
      (if useQ then scaled (S/H^2) (tilt theta) else zero) (-2*S) j H := by
  intro V _ _ s hd O hz f hf hlabel hx
  have hHr : (0:ℝ)<H := by exact_mod_cast hH
  have hS' : (0:ℝ)≤S := by exact_mod_cast hS
  have xeq' (v) : (f v).x=chart (O.offset v) := by simpa [Cone.sign] using hx v
  have label (v) : (f v).j=O.label v := by simpa [axes] using hlabel v
  have hp (v) : (∑ k,(f v).r.a (axes 0 false k)*O.X k)-(f v).r.d*O.sheets.z=
      -(S:ℝ)*((1/2)*(1-O.X (j+2))*(1-(if O.label v=j+2 then 1 else 0))*chart (O.offset v)^2) := by
    obtain ⟨a,ha,u,hu,he⟩ := hf v
    have hh := cost S j N a (hc a ha) O.X O.mass_one O.sheets.z u
    have ht : ∀ k : Fin 4,axes 0 false k=k := by intro k; simp [axes]
    simp_rw [ht]
    rw [he]
    rw [hh]
    have hhx : (point N a u).x=chart (O.offset v) := by rw [← he]; exact xeq' v
    have hhl : a.j=O.label v := by change (point N a u).j=O.label v; rw [← he]; exact label v
    rw [hhx,hhl]
    ring
  let F := Bounds.frame O.sheets (axes O.base O.reflect j)
  let R : V → ℝ := if useQ then (fun v => O.sheets.q v/(H:ℝ)^2) else fun _ => 1
  have hc0 : avg (fun v => R v*massTilt j (theta:ℝ) O.X)-
      Auxiliary.auxiliary F (fun v => chart (O.sheets.u v))≤OrderedBudget.opposite O := by
    have hh : avg (fun v => R v*Incident.tilted F (OrderedBudget.edge O j)
        (O.X 3-O.X 0-theta))-Auxiliary.auxiliary F (fun v => chart (O.sheets.u v))≤F.O := by
      cases useQ
      · simpa only [R,Bool.false_eq_true,↓reduceIte,one_mul,F] using Budget.auxiliary_one hd O.sheets (axes O.base O.reflect j) (OrderedBudget.edge O j) (O.X 3-O.X 0-theta)
      · exact Budget.auxiliary_q hd O.sheets (axes O.base O.reflect j) (OrderedBudget.edge O j) (O.X 3-O.X 0-theta) hHr hz
    dsimp only [F] at hh
    simpa only [OrderedBudget.tilted_eq,OrderedBudget.frame_opposite] using hh
  rw [OrderedBudget.auxiliary_eq] at hc0
  have hscaled := mul_le_mul_of_nonneg_left hc0 hS'
  have hz0 (X : Fin 4 → ℝ) (z F : ℝ) : qextra zero X z F=0 := by simp [qextra,zero]
  have hex (v : V) :
      qextra (if useQ then zero else scaled S (tilt theta)) O.X O.sheets.z (Middle.debit j (Exterior.abc O))+
      O.sheets.q v*qextra (if useQ then scaled (S/H^2) (tilt theta) else zero) O.X O.sheets.z (Middle.debit j (Exterior.abc O))=
      (S:ℝ)*(R v*massTilt j theta O.X) := by
    cases useQ <;> simp only [Bool.false_eq_true,↓reduceIte,hz0,scaled_eval,
      show Middle.debit j (Exterior.abc O)=Middle.debit j (O.X 1,O.X 2,O.X 3) from rfl,
      tilt_eval theta j hj O.X O.mass_one O.sheets.z,zero_add,mul_zero,add_zero]
    all_goals dsimp only [R]; norm_num only [Bool.false_eq_true,↓reduceIte,Rat.cast_intCast,Rat.cast_div,Rat.cast_pow]; ring
  have he (v : V) :
      (∑ k,(f v).r.a (axes 0 false k)*O.X k)-(f v).r.d*O.sheets.z+
      qextra (if useQ then zero else scaled S (tilt theta)) O.X O.sheets.z (Middle.debit j (Exterior.abc O))+
      O.sheets.q v*qextra (if useQ then scaled (S/H^2) (tilt theta) else zero) O.X O.sheets.z (Middle.debit j (Exterior.abc O))=
      (S:ℝ)*(R v*massTilt j theta O.X-
        (1/2)*(1-O.X (j+2))*(1-(if O.label v=j+2 then 1 else 0))*chart (O.offset v)^2) := by
    rw [add_assoc,hex,hp]; ring
  simp_rw [he]
  rw [avg_mul,avg_sub]
  norm_num only [Rat.cast_mul,Rat.cast_neg,Rat.cast_ofNat,Rat.cast_intCast]
  linarith only [hscaled]
end
end Kuramoto.Middle.LowAux
