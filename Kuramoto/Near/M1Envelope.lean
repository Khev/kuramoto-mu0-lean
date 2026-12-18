import Kuramoto.Near.M1Fields
set_option maxHeartbeats 0
set_option maxRecDepth 50000
namespace Kuramoto.Near.Central.Certificate
open Mu0 RPoly Finset
noncomputable section

def localPay (d : Fin 15) (p : Fin 42) (u : ℝ) (j : Fin 4) (q : ℝ) :=
  m*localBeta d p u-((packets p).bill 0 u d).eval (corner j)+
    1/10^12*(ev (packets p).radius u)^2+localDelta d p u*q

def localCap (d : Fin 15) (p r : Fin 42) (u v : ℝ) :=
  localPay d p u (segments r).j (q (ev (packets r).radius v))+
  localPay d r v (segments p).j (q (ev (packets p).radius u))+
  4*(pvalue (localX p u)*pvalue (localX r v))-
  4*inn (localY d p u) (localY d r v)-
  Gram.form (freeGram d) (localY d p u) (localY d r v)

def localKernel (d : Fin 15) (p r : Fin 42) (u v : ℝ) :=
  let l := localAtom d p u
  let a := localAtom d r v
  localBeta d p u+localBeta d r v+
  (localTorque d p u-localTorque d r v)*(l.c*a.s-l.s*a.c)+
  (∑ k, (localVector d p u k-localVector d r v k)^2)*(l.c*a.c+l.s*a.s)

def localOpp (p r : Fin 42) : ℝ := Bounds.opp (segments p).j (segments r).j

def PairEnvelopes : Prop := ∀ (d : Fin 15) (p r : Fin 42), ∀ u ∈ UnitI, ∀ v ∈ UnitI,
  0 ≤ localCap d p r u v ∧ localKernel d p r u v+14/10000*localOpp p r ≤ localCap d p r u v

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
  (O : OrderedSheets s.θ) (sel : Selection segments packets O)

lemma actual_pay (d : Fin 15) (a b : V) :
    (actualField O sel d).pay O a b =
      localPay d (sel.piece a) (sel.coordinate a) (segments (sel.piece b)).j
        (q (ev (packets (sel.piece b)).radius (sel.coordinate b))) := by
  have hq := q_radius O b
  rw [← sel.radius b] at hq
  unfold Field.pay actualField localPay localDelta
  dsimp only
  rw [hq,sel.label,← sel.radius a]
  unfold Packet.bill Cost.bill Bill.eval
  dsimp only
  ring

lemma actual_cap (d : Fin 15) (a b : V) :
    (actualField O sel d).cap O a b =
      localCap d (sel.piece a) (sel.piece b) (sel.coordinate a) (sel.coordinate b) := by
  have hp (a : V) : O.sheets.p a = orientation O.reflect*
      pvalue (localX (sel.piece a) (sel.coordinate a)) := by
    rw [localX,sel.signed,ordered_p]
  unfold Field.cap localCap
  rw [actual_pay O sel,actual_pay O sel,hp,hp,orientation_mul]
  change _-4*inn (physical O _) (physical O _)-inn (Gram.euclidean (freeGram d) _)
    (Gram.euclidean (freeGram d) _) = _
  rw [physical_inner]
  congr 1
  exact (Gram.product (freeGram_checked d) _ _).symm

lemma actual_kernel (d : Fin 15) (a b : V) :
    kernel s (actualField O sel d).β (actualField O sel d).τ (actualField O sel d).v a b =
      localKernel d (sel.piece a) (sel.piece b) (sel.coordinate a) (sel.coordinate b) := by
  let f := fun a => localAtom d (sel.piece a) (sel.coordinate a)
  have hr : Represents O.sheets O.base (fun a => Cone.flip O.reflect (f a)) :=
    ordered_rep O f (fun a => sel.label a) (fun a => sel.signed a)
  have he := hr.diff a b
  unfold kernel localKernel
  rw [he.1,he.2]
  dsimp only [actualField]
  cases h : O.reflect
  · simp only [Cone.flip,h,Bool.false_eq_true,ite_false,orientation,one_mul]
    rfl
  · simp only [Cone.flip,h,ite_true,orientation,neg_mul,one_mul]
    rw [(Cone.mirrored (f a)).1,(Cone.mirrored (f b)).1,
      (Cone.mirrored (f a)).2.1,(Cone.mirrored (f b)).2.1]
    change _ = _
    dsimp only [f,localAtom]
    ring

lemma actual_opp (a b : V) : oi O a b = localOpp (sel.piece a) (sel.piece b) := by
  unfold oi localOpp
  rw [sel.label,sel.label,← O.label_transport a,← O.label_transport b]
  generalize O.label a = i, O.label b = j
  generalize O.base = k
  cases h : O.reflect <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [axes,Bounds.opp,Fin.add_def,Fin.sub_def] <;> decide

/-- Both concrete pair envelopes complete the original unchanged Fits interface. -/
theorem fields_of_pairEnvelopes (h : PairEnvelopes) : Fields packets := by
  intro V _ _ s hd O hp hh hs
  obtain ⟨sel⟩ := choose_chart O
  refine ⟨actualField O sel,fun d => ?_,⟨actual_realization O sel⟩⟩
  have hf := actual_preFits O sel d
  refine ⟨hf.degree,hf.deriv,hf.error,?_,?_⟩
  · intro a b
    rw [actual_cap O sel]
    exact (h d _ _ _ (sel.unit a) _ (sel.unit b)).1
  · intro a b
    rw [actual_cap O sel,actual_kernel O sel,actual_opp O sel]
    exact (h d _ _ _ (sel.unit a) _ (sel.unit b)).2
end
end Kuramoto.Near.Central.Certificate
