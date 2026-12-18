import Kuramoto.Middle.LowLayout
import Kuramoto.Middle.LowMoments
import Kuramoto.Middle.PrismPacket
import Kuramoto.Middle.PolygonPacket
/-! Finite paid source blocks with closed angular coverage and actual means. -/
namespace Kuramoto.Middle.LowPacket
open Kuramoto.Near Mu0 Finset SignedScalar
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000

structure Block {j : Fin 4} {H : ℚ} {b : Poly.Box} (R : Fin b.vs.length → LowLayout.Recipe j H)
    (ms : Bool → Fin b.vs.length → LowScalar.Moment) where
  lo : ℚ
  hi : ℚ
  lt : lo < hi
  src : Fin 8 → Source
  rows : Fin 8 → Fin b.vs.length → LowScalar.Row
  den : ∀ c, 0 < (src c).den
  label : ∀ c, (src c).label=PrismAssembly.caseLabel c
  sign : ∀ c, (src c).sg=PrismAssembly.caseSign c
  left : ∀ c, ((src c).zl:ℚ)/(src c).zden=lo
  right : ∀ c, ((src c).zr:ℚ)/(src c).zden=hi
  layout : ∀ c i, LowLayout.Layout (R i) (src c) (rows c i)
  fee : ∀ c i, 0 ≤ (rows c i).plain 6 ∧ 0 ≤ (rows c i).qcoeff 6
  positive : ∀ c i k e, ∀ u ∈ UnitI,
    0 < (rows c i).value (src c) (ms e k) u+(rows c k).value (src c) (ms e i) u

variable {j : Fin 4} {H : ℚ} {b : Poly.Box} {R : Fin b.vs.length → LowLayout.Recipe j H}
    {ms : Bool → Fin b.vs.length → LowScalar.Moment}
lemma Block.coordinate (B : Block R ms) (c : Fin 8) (u : ℝ) :
    (B.src c).z u=(1-u)*(B.lo:ℝ)+u*(B.hi:ℝ) := by
  have hl := congrArg (fun q : ℚ => (q:ℝ)) (B.left c)
  have hr := congrArg (fun q : ℚ => (q:ℝ)) (B.right c)
  push_cast at hl hr
  unfold Source.z
  linear_combination (1-u)*hl+u*hr

def spans : ℚ → ℚ → List (Block R ms) → Prop
  | l,h,[] => l=h
  | l,h,B::bs => B.lo=l ∧ spans B.hi h bs
lemma cover {bs : List (Block R ms)} {l h : ℚ} (hh : spans l h bs)
    {x : ℝ} (hl : (l:ℝ) ≤ x) (hx : x < (h:ℝ)) :
    ∃ B ∈ bs, x ∈ Set.Icc (B.lo:ℝ) (B.hi:ℝ) := by
  induction bs generalizing l with
  | nil => simp only [spans] at hh; subst l; linarith
  | cons B bs ih =>
    obtain ⟨he,ht⟩ := hh
    by_cases hb : x ≤ (B.hi:ℝ)
    · exact ⟨B,by simp,by simpa [he] using And.intro hl hb⟩
    · obtain ⟨C,hC,hxC⟩ := ih ht (le_of_lt (lt_of_not_ge hb))
      exact ⟨C,List.mem_cons_of_mem _ hC,hxC⟩

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
theorem exclude (hj : j=1 ∨ j=2) (O : OrderedSheets s.θ) (hd : DegreeGE s m)
    (hp : 0 < O.sheets.width) (hb : b.Contains (Exterior.abc O) O.sheets.width)
    (hz : O.sheets.z≤(H:ℝ)^2)
    (matched : LowMoments.check b j ms=true)
    (common : ∀ e i k,(ms e i).affine.one=(ms e k).affine.one)
    (bs : List (Block R ms)) (hcover : spans 0 (829/1000) bs) : False := by
  have select (v : V) : ∃ (B : Block R ms) (c : Fin 8) (u : ℝ),
      u ∈ UnitI ∧ (B.src c).label=O.label v ∧
      ((B.src c).sg:ℝ)*(B.src c).z u=chart (O.offset v) := by
    have bound := chart_bound (O.offset_abs v)
    obtain ⟨B,_,hb⟩ := cover (x:=|chart (O.offset v)|) hcover
      (by simpa using abs_nonneg (chart (O.offset v))) (by norm_num; linarith)
    obtain ⟨c,hc,he⟩ := PrismAssembly.case_cover (O.label v) (chart (O.offset v))
    obtain ⟨u,hu,hx⟩ := PrismAssembly.interval_parameter (by exact_mod_cast B.lt) hb
    refine ⟨B,c,u,hu,by rw [B.label,hc],?_⟩
    rw [B.sign,B.coordinate,← hx]
    exact he
  choose B c u hu hl hx using select
  let src := fun v => (B v).src (c v)
  let rs := fun v => (B v).rows (c v)
  have identities (v : V) :
      (src v).qq (u v)=(1-Real.cos (4*O.offset v))/8 ∧
      ((src v).sg:ℝ)*(src v).p (u v)=Real.sin (4*O.offset v)/4 := by
    apply PrismAssembly.chart_identities (src v) (O.offset_abs v) _ (hx v)
    change ((B v).src (c v)).sg=1 ∨ ((B v).src (c v)).sg= -1
    rw [(B v).sign]
    generalize c v=k
    fin_cases k <;> decide
  have hqa (v : V) : (src v).qq (u v)=O.sheets.q v := by
    have hh := (identities v).1
    rw [show O.offset v = if O.reflect then -O.sheets.u v else O.sheets.u v by rfl] at hh
    cases hr : O.reflect <;> simp [hr] at hh
    all_goals rw [hh]; unfold FullSheets.q; ring_nf
  apply LowAssembly.exclude O hp j b hb src rs u ms
    (fun v i => by
      have h1 : (0:ℝ)≤(rs v i).plain 6 := by exact_mod_cast ((B v).fee (c v) i).1
      have h2 : (0:ℝ)≤(rs v i).qcoeff 6 := by exact_mod_cast ((B v).fee (c v) i).2
      unfold LowAssembly.fee
      rw [hqa]
      exact add_nonneg h1 (mul_nonneg (O.sheets.q_nonneg v) h2)) _ (LowMoments.sound b j ms matched) common
    (fun v i k e => (B v).positive (c v) i k e (u v) (hu v))
  intro i
  exact LowLayout.recipe_safe (R i) O hd src (fun v => rs v i) u
    (fun v => (B v).layout (c v) i) (fun v => (B v).den (c v)) hu hl hx
    (fun v => (identities v).1) (fun v => (identities v).2) hqa hz
end
end Kuramoto.Middle.LowPacket
