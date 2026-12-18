import Kuramoto.Near.M1Geometry
namespace Kuramoto.Near.Central.Certificate
open Mu0 RPoly
structure Segment where
  j : Fin 4
  negative : Bool
  lo : ℚ
  hi : ℚ
  deriving Inhabited

def chainCheck (ps : Fin 42 → Segment) (j : Fin 4) (sg : Bool) : ℚ → List (Fin 42) → Bool
  | a, [] => decide (829/1000 ≤ a)
  | a, p::rest => decide ((ps p).j=j ∧ (ps p).negative=sg ∧ (ps p).lo=a ∧ a<(ps p).hi) &&
      chainCheck ps j sg (ps p).hi rest

noncomputable section
lemma chain_sound {ps : Fin 42 → Segment} {j : Fin 4} {sg : Bool} {a : ℚ}
    {ls : List (Fin 42)} (h : chainCheck ps j sg a ls = true)
    {x : ℝ} (hx : (a:ℝ) ≤ x) (hy : x < 829/1000) :
    ∃ (p : Fin 42) (u : ℝ), u ∈ UnitI ∧ (ps p).j=j ∧ (ps p).negative=sg ∧
      (ps p).lo+u*((ps p).hi-(ps p).lo)=x := by
  induction ls generalizing a with
  | nil =>
    simp only [chainCheck,decide_eq_true_eq] at h
    have hh : (829:ℚ) ≤ 1000*a := by linarith
    have he : (829:ℝ) ≤ 1000*(a:ℝ) := by exact_mod_cast hh
    linarith
  | cons p rest ih =>
    simp only [chainCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨hj,hs,ha,hab⟩ := h.1
    rcases le_total ((ps p).hi:ℝ) x with he|he
    · exact ih h.2 he
    have hd : (0:ℝ) < (ps p).hi-a := by exact_mod_cast sub_pos.mpr hab
    refine ⟨p,(x-a)/((ps p).hi-a),⟨div_nonneg (by linarith) hd.le,
      (div_le_one hd).mpr (by linarith)⟩,hj,hs,?_⟩
    rw [ha]
    field_simp; ring

variable {V : Type} [Fintype V] {θ : V → ℝ}
structure Selection (ps : Fin 42 → Segment) (packets : Fin 42 → Packet)
    (O : OrderedSheets θ) where
  piece : V → Fin 42
  coordinate : V → ℝ
  unit : ∀ a, coordinate a ∈ UnitI
  label : ∀ a, (ps (piece a)).j=O.label a
  signed : ∀ a, orientation (ps (piece a)).negative*ev (packets (piece a)).radius (coordinate a) =
    chart (O.offset a)
  radius : ∀ a, ev (packets (piece a)).radius (coordinate a) = X O.sheets a

theorem selection {ps : Fin 42 → Segment} {packets : Fin 42 → Packet}
    (chains : Fin 4 → Bool → List (Fin 42))
    (hc : ∀ j sg, chainCheck ps j sg 0 (chains j sg) = true)
    (hr : ∀ p, (packets p).radius = [(ps p).lo,(ps p).hi-(ps p).lo])
    (O : OrderedSheets θ) : Nonempty (Selection ps packets O) := by
  have hh (a : V) : ∃ (p : Fin 42) (u : ℝ), u ∈ UnitI ∧ (ps p).j=O.label a ∧
      orientation (ps p).negative*ev (packets p).radius u=chart (O.offset a) ∧
      ev (packets p).radius u=X O.sheets a := by
    let x := chart (O.offset a)
    have hb := chart_bound (O.offset_abs a)
    have go (sg : Bool) (he : orientation sg*|x|=x) :=
      chain_sound (hc (O.label a) sg) (by simpa using abs_nonneg x) hb
    rcases le_total 0 x with hx|hx
    · obtain ⟨p,u,hu,hj,hs,he⟩ := go false (by simp [orientation,abs_of_nonneg hx])
      have er : ev (packets p).radius u=|x| := by
        rw [hr]; simpa [ev] using he
      exact ⟨p,u,hu,hj,by rw [er,hs];simp [orientation,abs_of_nonneg hx];rfl,
        er.trans (ordered_radius O a)⟩
    · obtain ⟨p,u,hu,hj,hs,he⟩ := go true (by simp [orientation,abs_of_nonpos hx])
      have er : ev (packets p).radius u=|x| := by
        rw [hr]; simpa [ev] using he
      exact ⟨p,u,hu,hj,by rw [er,hs];simp [orientation,abs_of_nonpos hx];rfl,
        er.trans (ordered_radius O a)⟩
  choose p u hu hj hs hr using hh
  exact ⟨⟨p,u,hu,hj,hs,hr⟩⟩
end
end Kuramoto.Near.Central.Certificate
