import LeanFar.Coordinates

/-! PROVED: rational amplitude certificates from squared base caps and a
four-step error cap. All signed integer frequencies and repeated marks work. -/
namespace Kuramoto.Mu0.LeanFar
variable {V : Type} [Fintype V] [Nonempty V] (s : Far.St V)

lemma norm_le_of_invariant {k : Int} {B : ℝ} (hB : 0 ≤ B)
    (h : invariant s k ≤ B^2) : ‖s.rho k‖ ≤ B := by
  dsimp [invariant] at h
  nlinarith [norm_nonneg (s.rho k)]

lemma sqrt_defect_le {eps : ℝ} (he : 0 ≤ eps) (h : D4 s.θ ≤ eps^2) :
    Real.sqrt (D4 s.θ) ≤ eps := by
  have hs := Real.sq_sqrt (P2.D4_bounds s.θ).1
  nlinarith [Real.sqrt_nonneg (D4 s.θ)]

noncomputable def baseAmplitude (A1 A2 : ℝ) (a : Int) : ℝ :=
  if a = 0 then 1 else if a.natAbs = 1 then A1 else A2

lemma baseAmplitude_bound {A1 A2 : ℝ} (h1 : ‖s.rho 1‖ ≤ A1) (h2 : ‖s.rho 2‖ ≤ A2)
    (a : Int) (ha : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2) :
    ‖s.rho a‖ ≤ baseAmplitude A1 A2 a := by
  rcases ha with rfl | rfl | rfl | rfl | rfl
  · simpa [baseAmplitude,norm_rho_neg] using h2
  · simpa [baseAmplitude,norm_rho_neg] using h1
  · simp [baseAmplitude,s.rho_zero]
  · simpa [baseAmplitude] using h1
  · simpa [baseAmplitude] using h2

lemma signed_anchor_cap {A1 A2 eps : ℝ}
    (h1 : ‖s.rho 1‖ ≤ A1) (h2 : ‖s.rho 2‖ ≤ A2)
    (he : Real.sqrt (D4 s.θ) ≤ eps) (a t : Int)
    (ha : a = -2 ∨ a = -1 ∨ a = 0 ∨ a = 1 ∨ a = 2) :
    ‖s.rho (a+4*t)‖ ≤ baseAmplitude A1 A2 a+(t.natAbs:ℝ)*eps :=
  anchor_bound s a t (baseAmplitude_bound s h1 h2 a ha) he

def RawCoord.freeMarks : RawCoord → List Int
  | .vertex ks => ks
  | .edge _ _ ks => ks

lemma FiberKey.valid_of_amplitudes (k : FiberKey) (cap : Int → ℚ)
    (hpos : 0 < k.amplitude)
    (hprod : (k.free.freeMarks.map cap).prod = k.amplitude)
    (hcap : ∀ m ∈ k.free.freeMarks, ‖s.rho m‖ ≤ (cap m:ℝ))
    (haxes : ∀ a ∈ k.axes, a.Valid s) : k.Valid s := by
  refine ⟨hpos,?_,haxes⟩
  have hm := rawCoord_amplitude s k.free (fun m => (cap m:ℝ)) hcap
  have hp : (k.free.freeMarks.map fun m => (cap m:ℝ)).prod = (k.amplitude:ℝ) := by
    rw [← hprod]
    simp only [Rat.cast_list_prod,List.map_map,Function.comp_def]
  cases h : k.free <;> simp only [h,RawCoord.freeMarks] at hp hm ⊢
  · exact hm.trans_eq hp
  · exact hm.trans_eq hp

#print axioms FiberKey.valid_of_amplitudes
#print axioms signed_anchor_cap
end Kuramoto.Mu0.LeanFar
