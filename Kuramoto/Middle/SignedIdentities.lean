import Kuramoto.Middle.SignedTransport
/-! Zero-mean mass, width and torque identities on the actual finite law.
The signed reserve may be distributed as res*q or res*z by this theorem. -/
namespace Kuramoto.Middle.SignedIdentities
open Kuramoto.Near Mu0 Finset
noncomputable section
variable {V : Type} [Fintype V] [Nonempty V] {θ : V → ℝ}

def correction (O : OrderedSheets θ) (ids : Fin 5 → ℝ) (u : V) :=
  ids 0*((if O.label u=1 then 1 else 0)-O.X 1)+
  ids 1*((if O.label u=2 then 1 else 0)-O.X 2)+
  ids 2*((if O.label u=3 then 1 else 0)-O.X 3)+
  ids 3*((1-Real.cos (4*O.offset u))/8-O.sheets.z)+
  ids 4*(Real.sin (4*O.offset u)/4)

lemma correction_mean (O : OrderedSheets θ) (ids : Fin 5 → ℝ) :
    avg (correction O ids)=0 := by
  unfold correction
  simp only [avg_add,avg_mul,avg_sub,avg_const,← O.mass_indicator,O.mean_q,O.mean_p,
    sub_self,mul_zero,add_zero]

lemma with_correction (O : OrderedSheets θ) (ids : Fin 5 → ℝ) (g : V → ℝ)
    (hg : avg g≤0) : avg (fun u => g u+correction O ids u)≤0 := by
  rw [avg_add,correction_mean,add_zero]
  exact hg

lemma reserve_identity (O : OrderedSheets θ) (c : ℝ) :
    avg (fun u => c*((1-Real.cos (4*O.offset u))/8-O.sheets.z))=0 := by
  rw [avg_mul,avg_sub,O.mean_q,avg_const,sub_self,mul_zero]

variable {s : Far.St V}

theorem weighted_safe {I : Type} [Fintype I]
    (f : I → SignedTransport.Field) (h : ∀ i, SignedTransport.Good (f i))
    (w : I → ℝ) (hw : ∀ i, 0≤w i) (t : I → Fin 4) (r : I → Bool)
    (hd : DegreeGE s m) (O : OrderedSheets s.θ) (ids : Fin 5 → ℝ) :
    avg (fun u => (∑ i, w i*((∑ j,
      (SignedTransport.obs (f i) O (t i) (r i) u).r.a (axes (t i) (r i) j)*O.X j)-
      (SignedTransport.obs (f i) O (t i) (r i) u).r.d*O.sheets.z))+
      correction O ids u)≤0 := by
  apply with_correction
  rw [avg_sum]
  apply sum_nonpos; intro i _
  rw [avg_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (hw i) (SignedTransport.safe (h i) hd O (t i) (r i))
end
end Kuramoto.Middle.SignedIdentities
