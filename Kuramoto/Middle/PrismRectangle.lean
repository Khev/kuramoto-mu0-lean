import Kuramoto.Middle.PrismPacket
/-! Reuse the signed sampler and affine-price interfaces on arbitrary prisms. -/
namespace Kuramoto.Middle.PrismAssembly
open Kuramoto.Near Mu0 Finset SignedScalar
structure Rectangle where
  rlo : ℚ
  rhi : ℚ
  hlo : ℚ
  hhi : ℚ
  rlt : rlo < rhi
  hnonneg : 0 ≤ hlo
  hlt : hlo < hhi

def Rectangle.radius (D : Rectangle) (r : Bool) : ℚ := if r then D.rhi else D.rlo
def Rectangle.width (D : Rectangle) (e : Bool) : ℚ := if e then D.hhi else D.hlo

def checkMoments (D : Rectangle) (ms : Bool → Bool → Fin 3 → Moment) (T : PrismGeometry.Triangle) : Bool :=
  [false,true].all fun r => [false,true].all fun e =>
    ([0,1,2] : List (Fin 3)).all fun i =>
      decide (0 < (ms r e i).one) &&
      ([0,1,2,3] : List (Fin 4)).all (fun j => decide
        (((ms r e i).x j:ℚ)/(ms r e i).one=1/4+D.radius r*T i j)) &&
      decide (((ms r e i).z:ℚ)/(ms r e i).one=(D.width e)^2)
noncomputable section
theorem moments_sound {D : Rectangle} {ms : Bool → Bool → Fin 3 → Moment} {T : PrismGeometry.Triangle}
    (h : checkMoments D ms T=true) (r e : Bool) (i : Fin 3) :
    0<(ms r e i).one ∧
    (∀ j, ((ms r e i).x j:ℝ)/(ms r e i).one=1/4+(D.radius r:ℝ)*(T i j:ℝ)) ∧
    ((ms r e i).z:ℝ)/(ms r e i).one=(D.width e:ℝ)^2 := by
  have hb (b : Bool) : b ∈ [false,true] := by cases b <;> simp
  have hi : i ∈ ([0,1,2] : List (Fin 3)) := by fin_cases i <;> decide
  have hh := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h r (hb r)) e (hb e)) i hi
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
  refine ⟨hh.1.1,?_,?_⟩
  · intro j
    have hj : j ∈ ([0,1,2,3] : List (Fin 4)) := by fin_cases j <;> decide
    have he := of_decide_eq_true (List.all_eq_true.mp hh.1.2 j hj)
    have hc := congrArg (fun q : ℚ => (q:ℝ)) he
    simp only [Rat.cast_divInt,Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast] at hc
    norm_num at hc ⊢
    exact hc
  · have hc := congrArg (fun q : ℚ => (q:ℝ)) hh.2
    simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_pow] using hc
lemma endpoint_pair_rect (D : Rectangle) (T : PrismGeometry.Triangle) (ms : Bool → Bool → Fin 3 → Moment)
    (matched : checkMoments D ms T=true)
    (common : ∀ r e i j, (ms r e i).one=(ms r e j).one)
    (s : Source) (rs : Fin 3 → SignedScalar.Row)
    (positive : ∀ i j r e, ∀ u ∈ UnitI,
      0<(rs i).value s (ms r e j) u+(rs j).value s (ms r e i) u)
    (i j : Fin 3) (r e : Bool) (u : ℝ) (hu : u ∈ UnitI) :
    0<eval (rs i) s (vertex T (D.radius r:ℝ) j)
        ((D.width e:ℝ)^2) u+
      eval (rs j) s (vertex T (D.radius r:ℝ) i)
        ((D.width e:ℝ)^2) u := by
  obtain ⟨hi,hxi,hzi⟩ := moments_sound matched r e i
  obtain ⟨hj,hxj,hzj⟩ := moments_sound matched r e j
  have hp := positive i j r e u hu
  rw [moment_eval _ _ _ _ (ne_of_gt hj),moment_eval _ _ _ _ (ne_of_gt hi)] at hp
  simp_rw [hxi,hxj] at hp
  rw [hzi,hzj,common r e j i,← mul_add] at hp
  exact pos_of_mul_pos_right hp (by exact_mod_cast hi.le)

lemma slab_pair_rect (D : Rectangle) (T : PrismGeometry.Triangle) (s : Source) (rs : Fin 3 → SignedScalar.Row)
    (endpoints : ∀ i j r e, ∀ u ∈ UnitI,
      0<eval (rs i) s (vertex T (D.radius r:ℝ) j)
          ((D.width e:ℝ)^2) u+
        eval (rs j) s (vertex T (D.radius r:ℝ) i)
          ((D.width e:ℝ)^2) u)
    {d z : ℝ} (hd : d ∈ Set.Icc (D.rlo:ℝ) (D.rhi:ℝ))
    (hz : z ∈ Set.Icc ((D.hlo:ℝ)^2) ((D.hhi:ℝ)^2))
    (i j : Fin 3) (u : ℝ) (hu : u ∈ UnitI) :
    0<eval (rs i) s (vertex T d j) z u+eval (rs j) s (vertex T d i) z u := by
  obtain ⟨a,ha,he⟩ := interval_parameter (by exact_mod_cast D.rlt) hd
  obtain ⟨b,hb,hz'⟩ := interval_parameter
    (by
      have h0 : (0:ℝ) ≤ D.hlo := by exact_mod_cast D.hnonneg
      have h1 : (D.hlo:ℝ) < D.hhi := by exact_mod_cast D.hlt
      nlinarith) hz
  have shape (k : Fin 3) : vertex T d k=fun q =>
      (1-a)*vertex T (D.rlo:ℝ) k q+a*vertex T (D.rhi:ℝ) k q := by
    funext q; unfold vertex; rw [he]; ring
  have go (r : Bool) :
      0<eval (rs i) s (vertex T (D.radius r:ℝ) j) z u+
        eval (rs j) s (vertex T (D.radius r:ℝ) i) z u := by
    have ei := eval_mix (rs i) s (vertex T (D.radius r:ℝ) j)
      (vertex T (D.radius r:ℝ) j)
      ((D.hlo:ℝ)^2) ((D.hhi:ℝ)^2) b u
    have ej := eval_mix (rs j) s (vertex T (D.radius r:ℝ) i)
      (vertex T (D.radius r:ℝ) i)
      ((D.hlo:ℝ)^2) ((D.hhi:ℝ)^2) b u
    simp only [show (fun q => (1-b)*vertex T (D.radius r:ℝ) j q+
      b*vertex T (D.radius r:ℝ) j q)=vertex T (D.radius r:ℝ) j by funext; ring,
      show (fun q => (1-b)*vertex T (D.radius r:ℝ) i q+
      b*vertex T (D.radius r:ℝ) i q)=vertex T (D.radius r:ℝ) i by funext; ring,
      ← hz'] at ei ej
    rw [ei,ej]
    have p := convex_pos hb (endpoints i j r false u hu) (endpoints i j r true u hu)
    simp [Rectangle.width] at p
    nlinarith only [p]
  have ei := eval_mix (rs i) s (vertex T (D.rlo:ℝ) j)
    (vertex T (D.rhi:ℝ) j) z z a u
  have ej := eval_mix (rs j) s (vertex T (D.rlo:ℝ) i)
    (vertex T (D.rhi:ℝ) i) z z a u
  rw [← shape j,show (1-a)*z+a*z=z by ring] at ei
  rw [← shape i,show (1-a)*z+a*z=z by ring] at ej
  rw [ei,ej]
  have p := convex_pos ha (go false) (go true)
  simp [Rectangle.radius] at p
  nlinarith only [p]

variable {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}

/-- A complete finite-law exclusion from fixed recipes and a checked source cover. -/
theorem packet_exclude_rect (D : Rectangle) (R : Fin 3 → Recipe) (ms : Bool → Bool → Fin 3 → Moment)
    (T : PrismGeometry.Triangle) (matched : checkMoments D ms T=true)
    (common : ∀ r e i j, (ms r e i).one=(ms r e j).one)
    (bs : List (Block R ms)) (cover : spansBlocks 0 (83/100) bs)
    (O : OrderedSheets s.θ) (hd : DegreeGE s m) (d : ℝ)
    (hdelta : 0<d)
    (shape : PrismGeometry.Mem T (fun j => (O.X j-1/4)/d))
    (hdomain : d ∈ Set.Icc (D.rlo:ℝ) (D.rhi:ℝ))
    (hz : O.sheets.z ∈ Set.Icc ((D.hlo:ℝ)^2) ((D.hhi:ℝ)^2)) : False := by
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
    exact slab_pair_rect D T (src v) ((B v).rows (c v))
      (endpoint_pair_rect D T ms matched common (src v) ((B v).rows (c v)) ((B v).positive (c v)))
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
