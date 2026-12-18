import Kuramoto.Middle.SignedScalar
import Kuramoto.Middle.SignedIdentities
import Kuramoto.Middle.W11MomentMatch
/-! Real affine prices and closed endpoint interpolation for signed prisms. -/
namespace Kuramoto.Middle.PrismAssembly
open Kuramoto.Near Mu0 Finset SignedScalar
noncomputable section

def eval (r : SignedScalar.Row) (s : Source) (X : Fin 4 → ℝ) (z : ℝ) (u : ℝ) : ℝ :=
  (r.terms.map (fun t => (t.weight:ℝ)*
    ((∑ j, (t.at s u).r.a (t.perm j)*X j)-(t.at s u).r.d*z))).sum +
  (if s.label=0 then 0 else (r.ids ⟨s.label.val-1,by omega⟩:ℝ)) -
  ((r.ids 0:ℝ)*X 1+(r.ids 1:ℝ)*X 2+(r.ids 2:ℝ)*X 3+(r.ids 3:ℝ)*z)+
  (r.ids 3:ℝ)*s.qq u+(r.ids 4:ℝ)*(s.sg:ℝ)*s.p u

lemma moment_eval (r : SignedScalar.Row) (s : Source) (m : Moment) (u : ℝ)
    (hm : m.one ≠ 0) :
    r.value s m u=(m.one:ℝ)*eval r s (fun j => (m.x j:ℝ)/m.one) ((m.z:ℝ)/m.one) u := by
  have h : (m.one:ℝ) ≠ 0 := by exact_mod_cast hm
  have ht : (r.terms.map (fun t => (t.weight:ℝ)*t.value s m u)).sum =
    (m.one:ℝ)*(r.terms.map (fun t => (t.weight:ℝ)*
      ((∑ j, (t.at s u).r.a (t.perm j)*((m.x j:ℝ)/m.one))-
        (t.at s u).r.d*((m.z:ℝ)/m.one)))).sum := by
    rw [← SignedScalar.list_factor]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    unfold Term.value
    simp_rw [Fin.sum_univ_four]
    field_simp
    <;> ring
  unfold Row.value eval
  rw [ht]
  generalize (List.map (fun t => (t.weight:ℝ)*
    ((∑ j,(t.at s u).r.a (t.perm j)*((m.x j:ℝ)/m.one))-
      (t.at s u).r.d*((m.z:ℝ)/m.one))) r.terms).sum = C
  unfold idConst
  push_cast
  split <;> field_simp <;> ring

lemma eval_mix (r : SignedScalar.Row) (s : Source) (X Y : Fin 4 → ℝ) (z v a u : ℝ) :
    eval r s (fun j => (1-a)*X j+a*Y j) ((1-a)*z+a*v) u =
      (1-a)*eval r s X z u+a*eval r s Y v u := by
  have ht : (r.terms.map (fun t => (t.weight:ℝ)*
      ((∑ j,(t.at s u).r.a (t.perm j)*((1-a)*X j+a*Y j))-
        (t.at s u).r.d*((1-a)*z+a*v)))).sum =
    (1-a)*(r.terms.map (fun t => (t.weight:ℝ)*
      ((∑ j,(t.at s u).r.a (t.perm j)*X j)-(t.at s u).r.d*z))).sum+
    a*(r.terms.map (fun t => (t.weight:ℝ)*
      ((∑ j,(t.at s u).r.a (t.perm j)*Y j)-(t.at s u).r.d*v))).sum := by
    rw [← SignedScalar.list_factor,← SignedScalar.list_factor,← List.sum_map_add]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    simp only [Fin.sum_univ_four]
    ring
  unfold eval
  rw [ht]
  ring

lemma eval_combo (r : SignedScalar.Row) (s : Source) (w : Fin 3 → ℝ)
    (hw : ∑ i,w i=1) (X : Fin 3 → Fin 4 → ℝ) (z : ℝ) (u : ℝ) :
    eval r s (fun j => ∑ i,w i*X i j) z u = ∑ i,w i*eval r s (X i) z u := by
  have ht : (r.terms.map (fun t => (t.weight:ℝ)*
      ((∑ j,(t.at s u).r.a (t.perm j)*(∑ i,w i*X i j))-(t.at s u).r.d*z))).sum =
      ∑ i,w i*(r.terms.map (fun t => (t.weight:ℝ)*
        ((∑ j,(t.at s u).r.a (t.perm j)*X i j)-(t.at s u).r.d*z))).sum := by
    simp only [Fin.sum_univ_three] at hw ⊢
    induction r.terms with
    | nil => simp
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons] at *
      rw [ih]
      simp only [Fin.sum_univ_four]
      linear_combination (t.weight:ℝ)*(t.at s u).r.d*z*hw
  unfold eval
  rw [ht]
  simp only [Fin.sum_univ_three] at hw ⊢
  linear_combination -
    ((if s.label=0 then 0 else (r.ids ⟨s.label.val-1,by omega⟩:ℝ))-
      (r.ids 3:ℝ)*z+(r.ids 3:ℝ)*s.qq u+(r.ids 4:ℝ)*(s.sg:ℝ)*s.p u)*hw


lemma convex_pos {a x y : ℝ} (ha : a ∈ UnitI) (hx : 0<x) (hy : 0<y) :
    0<(1-a)*x+a*y := by
  by_cases h : a=1
  · simp [h,hy]
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (sub_pos.mpr (lt_of_le_of_ne ha.2 h)) hx)
      (mul_nonneg ha.1 hy.le)

lemma interval_parameter {l h x : ℝ} (hlh : l<h) (hx : x ∈ Set.Icc l h) :
    ∃ a ∈ UnitI, x=(1-a)*l+a*h := by
  refine ⟨(x-l)/(h-l),⟨div_nonneg (sub_nonneg.mpr hx.1) (by linarith),
    (div_le_one (by linarith)).mpr (by linarith [hx.2])⟩,?_⟩
  field_simp
  <;> ring

def vertex (T : PrismGeometry.Triangle) (d : ℝ) (i : Fin 3) (j : Fin 4) : ℝ :=
  1/4+d*(T i j:ℝ)

lemma endpoint_pair (T : PrismGeometry.Triangle) (ms : Bool → Bool → Fin 3 → Moment)
    (matched : W11MomentMatch.check ms T=true)
    (common : ∀ r e i j, (ms r e i).one=(ms r e j).one)
    (s : Source) (rs : Fin 3 → SignedScalar.Row)
    (positive : ∀ i j r e, ∀ u ∈ UnitI,
      0<(rs i).value s (ms r e j) u+(rs j).value s (ms r e i) u)
    (i j : Fin 3) (r e : Bool) (u : ℝ) (hu : u ∈ UnitI) :
    0<eval (rs i) s (vertex T (W11MomentMatch.radius r:ℝ) j)
        ((W11MomentMatch.width e:ℝ)^2) u+
      eval (rs j) s (vertex T (W11MomentMatch.radius r:ℝ) i)
        ((W11MomentMatch.width e:ℝ)^2) u := by
  obtain ⟨hi,hxi,hzi⟩ := W11MomentMatch.sound matched r e i
  obtain ⟨hj,hxj,hzj⟩ := W11MomentMatch.sound matched r e j
  have hp := positive i j r e u hu
  rw [moment_eval _ _ _ _ (ne_of_gt hj),moment_eval _ _ _ _ (ne_of_gt hi)] at hp
  simp_rw [hxi,hxj] at hp
  rw [hzi,hzj,common r e j i,← mul_add] at hp
  exact pos_of_mul_pos_right hp (by exact_mod_cast hi.le)

lemma slab_pair (T : PrismGeometry.Triangle) (s : Source) (rs : Fin 3 → SignedScalar.Row)
    (endpoints : ∀ i j r e, ∀ u ∈ UnitI,
      0<eval (rs i) s (vertex T (W11MomentMatch.radius r:ℝ) j)
          ((W11MomentMatch.width e:ℝ)^2) u+
        eval (rs j) s (vertex T (W11MomentMatch.radius r:ℝ) i)
          ((W11MomentMatch.width e:ℝ)^2) u)
    {d z : ℝ} (hd : d ∈ Set.Icc (2341/200000:ℝ) (1189/100000))
    (hz : z ∈ Set.Icc ((47/1000:ℝ)^2) ((7/125:ℝ)^2))
    (i j : Fin 3) (u : ℝ) (hu : u ∈ UnitI) :
    0<eval (rs i) s (vertex T d j) z u+eval (rs j) s (vertex T d i) z u := by
  obtain ⟨a,ha,he⟩ := interval_parameter (by norm_num : (2341/200000:ℝ)<1189/100000) hd
  obtain ⟨b,hb,hz'⟩ := interval_parameter
    (by norm_num : (47/1000:ℝ)^2<(7/125:ℝ)^2) hz
  have shape (k : Fin 3) : vertex T d k=fun q =>
      (1-a)*vertex T (2341/200000:ℝ) k q+a*vertex T (1189/100000:ℝ) k q := by
    funext q; unfold vertex; rw [he]; ring
  have go (r : Bool) :
      0<eval (rs i) s (vertex T (W11MomentMatch.radius r:ℝ) j) z u+
        eval (rs j) s (vertex T (W11MomentMatch.radius r:ℝ) i) z u := by
    have ei := eval_mix (rs i) s (vertex T (W11MomentMatch.radius r:ℝ) j)
      (vertex T (W11MomentMatch.radius r:ℝ) j)
      ((47/1000:ℝ)^2) ((7/125:ℝ)^2) b u
    have ej := eval_mix (rs j) s (vertex T (W11MomentMatch.radius r:ℝ) i)
      (vertex T (W11MomentMatch.radius r:ℝ) i)
      ((47/1000:ℝ)^2) ((7/125:ℝ)^2) b u
    simp only [show (fun q => (1-b)*vertex T (W11MomentMatch.radius r:ℝ) j q+
      b*vertex T (W11MomentMatch.radius r:ℝ) j q)=vertex T (W11MomentMatch.radius r:ℝ) j by funext; ring,
      show (fun q => (1-b)*vertex T (W11MomentMatch.radius r:ℝ) i q+
      b*vertex T (W11MomentMatch.radius r:ℝ) i q)=vertex T (W11MomentMatch.radius r:ℝ) i by funext; ring,
      ← hz'] at ei ej
    rw [ei,ej]
    have p := convex_pos hb (endpoints i j r false u hu) (endpoints i j r true u hu)
    norm_num [W11MomentMatch.width] at p
    nlinarith only [p]
  have ei := eval_mix (rs i) s (vertex T (2341/200000:ℝ) j)
    (vertex T (1189/100000:ℝ) j) z z a u
  have ej := eval_mix (rs j) s (vertex T (2341/200000:ℝ) i)
    (vertex T (1189/100000:ℝ) i) z z a u
  rw [← shape j,show (1-a)*z+a*z=z by ring] at ei
  rw [← shape i,show (1-a)*z+a*z=z by ring] at ej
  rw [ei,ej]
  have p := convex_pos ha (go false) (go true)
  norm_num [W11MomentMatch.radius] at p
  nlinarith only [p]

lemma polar_impossible {I : Type} [Fintype I] (t : I → ℝ) (G : I → I → ℝ)
    (h0 : ∀ i, 0 ≤ t i) (h1 : ∑ i,t i=1)
    (hp : ∀ i j, 0<G i j+G j i) (hg : ∀ i, ∑ j,t j*G i j ≤ 0) : False := by
  have hz : ∃ i, 0<t i := by
    by_contra! hn
    have : ∑ i,t i ≤ 0 := sum_nonpos (fun i _ => hn i)
    linarith
  obtain ⟨u,hu⟩ := hz
  have hn : ∑ i,∑ j,t i*t j*G i j ≤ 0 := by
    simp only [mul_assoc,← mul_sum]
    exact sum_nonpos fun i _ => mul_nonpos_of_nonneg_of_nonpos (h0 i) (hg i)
  have hm : 0<∑ i,∑ j,t i*t j*(G i j+G j i) := by
    have ha (i j) := mul_nonneg (mul_nonneg (h0 i) (h0 j)) (hp i j).le
    apply sum_pos' (fun i _ => sum_nonneg fun j _ => ha i j)
    exact ⟨u,mem_univ _,sum_pos' (fun j _ => ha u j)
      ⟨u,mem_univ _,mul_pos (mul_pos hu hu) (hp u u)⟩⟩
  rw [Kernel.polarization_identity] at hn
  linarith
end
end Kuramoto.Middle.PrismAssembly
