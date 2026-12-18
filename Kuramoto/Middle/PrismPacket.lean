import Kuramoto.Middle.PrismLayout
/-! Finite source blocks, including all signs and closed chart boundaries. -/
namespace Kuramoto.Middle.PrismAssembly
open Kuramoto.Near Mu0 Finset SignedScalar

def caseLabel : Fin 8 → Fin 4 := ![0,0,1,3,2,2,3,1]
def caseSign : Fin 8 → ℤ := ![1,-1,1,-1,1,-1,1,-1]

structure Block (R : Fin 3 → Recipe) (ms : Bool → Bool → Fin 3 → Moment) where
  lo : ℚ
  hi : ℚ
  lt : lo<hi
  src : Fin 8 → Source
  rows : Fin 8 → Fin 3 → SignedScalar.Row
  den : ∀ c, 0<(src c).den
  zden : ∀ c, 0<(src c).zden
  label : ∀ c, (src c).label=caseLabel c
  sign : ∀ c, (src c).sg=caseSign c
  left : ∀ c, ((src c).zl:ℚ)/(src c).zden=lo
  right : ∀ c, ((src c).zr:ℚ)/(src c).zden=hi
  layout : ∀ c i, Layout (R i) (src c) (rows c i)
  positive : ∀ c i j r e, ∀ u ∈ UnitI,
    0<(rows c i).value (src c) (ms r e j) u+(rows c j).value (src c) (ms r e i) u

noncomputable section
lemma case_cover (j : Fin 4) (x : ℝ) :
    ∃ c : Fin 8, caseLabel c=j ∧ (caseSign c:ℝ)*|x|=x := by
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx]
    fin_cases j
    · exact ⟨0,rfl,by norm_num [caseSign]⟩
    · exact ⟨2,rfl,by norm_num [caseSign]⟩
    · exact ⟨4,rfl,by norm_num [caseSign]⟩
    · exact ⟨6,rfl,by norm_num [caseSign]⟩
  · rw [abs_of_nonpos hx]
    fin_cases j
    · exact ⟨1,rfl,by norm_num [caseSign]⟩
    · exact ⟨7,rfl,by norm_num [caseSign]⟩
    · exact ⟨5,rfl,by norm_num [caseSign]⟩
    · exact ⟨3,rfl,by norm_num [caseSign]⟩

lemma Block.coordinate {R : Fin 3 → Recipe} {ms : Bool → Bool → Fin 3 → Moment}
    (B : Block R ms) (c : Fin 8) (u : ℝ) :
    (B.src c).z u=(1-u)*(B.lo:ℝ)+u*(B.hi:ℝ) := by
  have hl := congrArg (fun q : ℚ => (q:ℝ)) (B.left c)
  have hr := congrArg (fun q : ℚ => (q:ℝ)) (B.right c)
  push_cast at hl hr
  unfold Source.z
  linear_combination (1-u)*hl+u*hr

lemma chart_identities (s : Source) {t u : ℝ} (ht : |t| ≤ Real.pi/4)
    (hs : s.sg=1 ∨ s.sg= -1) (hx : (s.sg:ℝ)*s.z u=chart t) :
    s.qq u=(1-Real.cos (4*t))/8 ∧ (s.sg:ℝ)*s.p u=Real.sin (4*t)/4 := by
  have hq : (1-Real.cos (4*t))/8=(Real.sin t)^2*(Real.cos t)^2 := by
    have a := Real.cos_two_mul (2*t)
    have b := Real.sin_two_mul t
    have c := Real.sin_sq_add_cos_sq (2*t)
    rw [show 2*(2*t)=4*t by ring] at a
    nlinarith only [a,c,congrArg (fun x : ℝ => x^2) b]
  rw [hq,chart_q ht,chart_p ht]
  unfold Source.qq Source.p chartC chartD
  rcases hs with hs|hs
  · simp only [hs,Int.cast_one,one_mul] at hx ⊢
    rw [hx]
    constructor <;> ring
  · simp only [hs,Int.cast_neg,Int.cast_one,neg_one_mul] at hx ⊢
    rw [← hx]
    constructor <;> ring

/-- Checked contiguous blocks cover their entire closed rational interval. -/
def spansBlocks {R : Fin 3 → Recipe} {ms : Bool → Bool → Fin 3 → Moment}
    : ℚ → ℚ → List (Block R ms) → Prop
  | l,h,[] => l=h
  | l,h,B::bs => B.lo=l ∧ spansBlocks B.hi h bs

lemma blocks_cover {R : Fin 3 → Recipe} {ms : Bool → Bool → Fin 3 → Moment}
    {bs : List (Block R ms)} {l h : ℚ} (hh : spansBlocks l h bs)
    {x : ℝ} (hl : (l:ℝ) ≤ x) (hx : x<(h:ℝ)) :
    ∃ B ∈ bs, x ∈ Set.Icc (B.lo:ℝ) (B.hi:ℝ) := by
  induction bs generalizing l with
  | nil => simp only [spansBlocks] at hh; subst l; linarith
  | cons B bs ih =>
    obtain ⟨he,ht⟩ := hh
    by_cases hb : x ≤ (B.hi:ℝ)
    · exact ⟨B,by simp,by simpa [he] using And.intro hl hb⟩
    · obtain ⟨C,hC,hxC⟩ := ih ht (le_of_lt (lt_of_not_ge hb))
      exact ⟨C,List.mem_cons_of_mem _ hC,hxC⟩
variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}

/-- A complete finite-law exclusion from fixed recipes and a checked source cover. -/
theorem packet_exclude (R : Fin 3 → Recipe) (ms : Bool → Bool → Fin 3 → Moment)
    (T : PrismGeometry.Triangle) (matched : W11MomentMatch.check ms T=true)
    (common : ∀ r e i j, (ms r e i).one=(ms r e j).one)
    (bs : List (Block R ms)) (cover : spansBlocks 0 (83/100) bs)
    (O : OrderedSheets s.θ) (hd : DegreeGE s m) (d : ℝ)
    (hdelta : 0<d)
    (shape : PrismGeometry.Mem T (fun j => (O.X j-1/4)/d))
    (hdomain : d ∈ Set.Icc (2341/200000:ℝ) (1189/100000))
    (hz : O.sheets.z ∈ Set.Icc ((47/1000:ℝ)^2) ((7/125:ℝ)^2)) : False := by
  have select (v : V) : ∃ (B : Block R ms) (c : Fin 8) (u : ℝ),
      u ∈ UnitI ∧ (B.src c).label=O.label v ∧
      ((B.src c).sg:ℝ)*(B.src c).z u=chart (O.offset v) := by
    have bound := chart_bound (O.offset_abs v)
    obtain ⟨B,_,hb⟩ := blocks_cover (x:=|chart (O.offset v)|) cover
      (by simpa using abs_nonneg (chart (O.offset v))) (by norm_num; linarith)
    obtain ⟨c,hc,he⟩ := case_cover (O.label v) (chart (O.offset v))
    obtain ⟨u,hu,hx⟩ := interval_parameter (by exact_mod_cast B.lt) hb
    refine ⟨B,c,u,hu,by rw [B.label,hc],?_⟩
    rw [B.sign,B.coordinate,← hx]
    exact he
  choose B c u hu hj hx using select
  let src := fun v => (B v).src (c v)
  let rows := fun i v => (B v).rows (c v) i
  have identities (v : V) :
      (src v).qq (u v)=(1-Real.cos (4*O.offset v))/8 ∧
      ((src v).sg:ℝ)*(src v).p (u v)=Real.sin (4*O.offset v)/4 := by
    apply chart_identities (src v) (O.offset_abs v) _ (hx v)
    change ((B v).src (c v)).sg=1 ∨ ((B v).src (c v)).sg= -1
    rw [(B v).sign]
    generalize c v=k
    fin_cases k <;> decide
  have safe (i : Fin 3) := recipe_safe (R i) O hd src (rows i) u
    (fun v => (B v).layout (c v) i) (fun v => (B v).den (c v)) hu hj hx
    (fun v => (identities v).1) (fun v => (identities v).2)
  obtain ⟨w,hw,hw1,hwX⟩ := shape
  have mass (j : Fin 4) : O.X j=∑ i,w i*vertex T d i j := by
    have he := hwX j
    rw [div_eq_iff (ne_of_gt hdelta)] at he
    simp only [vertex,mul_add,sum_add_distrib,← sum_mul,hw1,one_mul]
    rw [show (∑ i,w i*(d*(T i j:ℝ)))=d*∑ i,w i*(T i j:ℝ) by
      rw [mul_sum]; apply sum_congr rfl; intro i _; ring]
    linarith
  let G := fun i j => avg (fun v => eval (rows i v) (src v) (vertex T d j) O.sheets.z (u v))
  apply polar_impossible w G hw hw1
  · intro i j
    rw [← avg_add]
    apply Kuramoto.Near.avg_strict
    intro v
    exact slab_pair T (src v) ((B v).rows (c v))
      (endpoint_pair T ms matched common (src v) ((B v).rows (c v)) ((B v).positive (c v)))
      hdomain hz i j (u v) (hu v)
  · intro i
    have he (v : V) := eval_combo (rows i v) (src v) w hw1 (vertex T d) O.sheets.z (u v)
    have mx : (fun j => ∑ i,w i*vertex T d i j)=O.X := by funext j; exact (mass j).symm
    rw [mx] at he
    have si := safe i
    simp_rw [he] at si
    rw [avg_sum] at si
    simp_rw [avg_mul] at si
    exact si

end
end Kuramoto.Middle.PrismAssembly
