import Kuramoto.Middle.PolygonScalar
/-! Finite source blocks, including all signs and closed chart boundaries. -/
namespace Kuramoto.Middle.PolygonAssembly
open Kuramoto.Near Mu0 Finset SignedScalar
open PrismAssembly

def caseLabel : Fin 8 → Fin 4 := ![0,0,1,3,2,2,3,1]
def caseSign : Fin 8 → ℤ := ![1,-1,1,-1,1,-1,1,-1]

structure Block {n : ℕ} (R : Bool → Fin n → Recipe) (ms : Bool → Fin n → Moment) where
  lo : ℚ
  hi : ℚ
  lt : lo<hi
  src : Fin 8 → Source
  rows : Fin 8 → Bool → Fin n → SignedScalar.Row
  den : ∀ c, 0<(src c).den
  zden : ∀ c, 0<(src c).zden
  label : ∀ c, (src c).label=caseLabel c
  sign : ∀ c, (src c).sg=caseSign c
  left : ∀ c, ((src c).zl:ℚ)/(src c).zden=lo
  right : ∀ c, ((src c).zr:ℚ)/(src c).zden=hi
  layout : ∀ c e i, Nonempty (Layout (R e i) (src c) (rows c e i))
  sameTerms : ∀ c i, (rows c false i).terms=(rows c true i).terms
  sameWidth : ∀ c i, (rows c false i).ids 3=(rows c true i).ids 3
  positive : ∀ c i j e, ∀ u ∈ UnitI,
    0<(rows c e i).value (src c) (ms e j) u+(rows c e j).value (src c) (ms e i) u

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

lemma Block.coordinate {n : ℕ} {R : Bool → Fin n → Recipe} {ms : Bool → Fin n → Moment}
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
def spansBlocks {n : ℕ} {R : Bool → Fin n → Recipe} {ms : Bool → Fin n → Moment}
    : ℚ → ℚ → List (Block R ms) → Prop
  | l,h,[] => l=h
  | l,h,B::bs => B.lo=l ∧ spansBlocks B.hi h bs

lemma blocks_cover {n : ℕ} {R : Bool → Fin n → Recipe} {ms : Bool → Fin n → Moment}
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

/-- Exclude a closed polyhedral mass cell using the exact sampled prices. -/
theorem polygon_exclude (box : Poly.Box)
    (R : Bool → Fin box.vs.length → Recipe)
    (ms : Bool → Fin box.vs.length → Moment)
    (matched : checkMoments box ms=true)
    (common : ∀ e i j, (ms e i).one=(ms e j).one)
    (bs : List (Block R ms)) (cover : spansBlocks 0 (829/1000) bs)
    (O : OrderedSheets s.θ) (hd : DegreeGE s m)
    (shape : box.Contains (Exterior.abc O) O.sheets.width) : False := by
  obtain ⟨a,ha0,ha1,hz⟩ := Middle.interpolate shape
  rw [O.sheets.width_sq] at hz
  have ha : a ∈ UnitI := ⟨ha0,ha1⟩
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
  let rows := fun e i v => (B v).rows (c v) e i
  have identities (v : V) :
      (src v).qq (u v)=(1-Real.cos (4*O.offset v))/8 ∧
      ((src v).sg:ℝ)*(src v).p (u v)=Real.sin (4*O.offset v)/4 := by
    apply chart_identities (src v) (O.offset_abs v) _ (hx v)
    change ((B v).src (c v)).sg=1 ∨ ((B v).src (c v)).sg= -1
    rw [(B v).sign]
    generalize c v=k
    fin_cases k <;> decide
  have safe (e : Bool) (i : Fin box.vs.length) := recipe_safe (R e i) O hd src (rows e i) u
    (fun v => Classical.choice ((B v).layout (c v) e i)) (fun v => (B v).den (c v)) hu hj hx
    (fun v => (identities v).1) (fun v => (identities v).2)
  let g := fun i X v =>
    (1-a)*eval (rows false i v) (src v) X (Middle.lo box) (u v)+
      a*eval (rows true i v) (src v) X (Middle.hi box) (u v)
  have safe_g (i : Fin box.vs.length) : avg (g i O.X)≤0 := by
    have he (v : V) := eval_endpoints (rows false i v) (rows true i v) (src v) O.X
      ((B v).sameTerms (c v) i) ((B v).sameWidth (c v) i)
      (Middle.lo box) (Middle.hi box) O.sheets.z a (u v) hz
    simp_rw [g,he,avg_add,avg_mul]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha1) (safe false i))
      (mul_nonpos_of_nonneg_of_nonpos ha0 (safe true i))
  have heq : Poly.Point.atVec '' {v | v ∈ box.vs}=Set.range (Middle.vertex box) := by
    ext x; simp only [Set.mem_image,Set.mem_ofPred_eq,Set.mem_range]
    constructor
    · rintro ⟨p,hp,rfl⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,List.get_mem _ i,rfl⟩
  have hshape := shape.2.2
  unfold Poly.hull at hshape
  rw [heq] at hshape
  obtain ⟨w,hw,hw1,hwX⟩ := Exterior.coordinates (Middle.vertex box) hshape
  have mass (j : Fin 4) : O.X j=∑ i,w i*massR box i j := by
    have h1 := congrArg Prod.fst hwX
    have h2 := congrArg (fun x : Poly.Vec => x.2.1) hwX
    have h3 := congrArg (fun x : Poly.Vec => x.2.2) hwX
    simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
      Exterior.abc] at h1 h2 h3
    have hm := O.mass_one
    rw [Fin.sum_univ_four] at hm
    fin_cases j <;> simp only [massR] <;> norm_num
    · simp_rw [mul_sub,sum_sub_distrib,mul_one,hw1]
      linarith only [h1,h2,h3,hm]
    · exact h1
    · exact h2
    · exact h3
  let G := fun i j => avg (g i (massR box j))
  apply polar_impossible w G hw hw1
  · intro i j
    rw [← avg_add]
    apply Kuramoto.Near.avg_strict
    intro v
    have ep (e : Bool) := endpoint_pair ms matched common (src v) ((B v).rows (c v))
      ((B v).positive (c v)) i j e (u v) (hu v)
    have hp := convex_pos ha (ep false) (ep true)
    simp only [Bool.false_eq_true,ite_false,ite_true] at hp
    dsimp only [g,rows]
    nlinarith only [hp]
  · intro i
    have he (v : V) : g i O.X v=∑ j,w j*g i (massR box j) v := by
      have mx : (fun k => ∑ j,w j*massR box j k)=O.X := by funext k; exact (mass k).symm
      have h0 := eval_combo (rows false i v) (src v) w hw1 (massR box) (Middle.lo box) (u v)
      have h1 := eval_combo (rows true i v) (src v) w hw1 (massR box) (Middle.hi box) (u v)
      rw [mx] at h0 h1
      dsimp only [g]
      rw [h0,h1,mul_sum,mul_sum,← sum_add_distrib]
      apply sum_congr rfl; intro j _; ring
    have si := safe_g i
    change avg (fun v => g i O.X v)≤0 at si
    simp_rw [he] at si
    rw [avg_sum] at si
    simp_rw [avg_mul] at si
    exact si
end
end Kuramoto.Middle.PolygonAssembly
