import Kuramoto.Near.M1Origin
import Kuramoto.Near.ConePair
/-! PROVED. A packed weak-origin checker that restores a semidefinite leading
quadratic. Every accepted remainder is checked with the guarded packed signs. -/
namespace Kuramoto.Near.Central.Certificate.WeakPack
open Kuramoto.Near
open Kuramoto.Near.Cone (powP deg_mul)
set_option maxHeartbeats 0
open scoped BigOperators

lemma homogeneous_quadratic {a b c u v : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (h : 0 ≤ b ∨ b^2 ≤ 4*a*c) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ a*u^2+b*u*v+c*v^2 := by
  rcases h with hb|hd
  · positivity
  · by_cases hz : c = 0
    · rw [hz] at hd ⊢
      have hb : b=0 := by nlinarith only [hd,sq_nonneg b]
      simp only [hb,zero_mul,mul_zero,add_zero]
      positivity
    · have hp : 0 < c := lt_of_le_of_ne hc (Ne.symm hz)
      have he : 0 ≤ 4*c*(a*u^2+b*u*v+c*v^2) := by
        nlinarith only [sq_nonneg (2*c*v+b*u),
          mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg u)]
      exact nonneg_of_mul_nonneg_right he (by positivity : 0 < 4*c)

def leading (w : ℕ) (a b c : ℤ) : Pack :=
  let x := packedAxis w 1
  let u := packedAxis w 0
  let y := packedAxis w 37
  let v := packedAxis w 0
  (sq x * powP u 34) *
    ((sq v*K a + v*y*K b + sq y*K c) * powP (v+y) 16)

def accept (w : ℕ) (p : Pack) (a b c : ℤ) : Bool :=
  Origin.quadraticCheck a b c && Cone.Hom.accept w 703 (p-leading w a b c)

noncomputable section
variable {w : ℕ} {x y z : ℝ} {p : Pack} {a b c : ℤ}
lemma leadingRep : Cone.Hom w x y 36 18 (leading w a b c)
    (x^2*(1-x)^34*((a:ℝ)*(1-y)^2+b*(1-y)*y+c*y^2)) := by
  have hx : Cone.Hom w x y 1 0 (packedAxis w 1) x := by
    simpa [packedAxis,Cone.slot,Cone.wt] using
      Cone.Hom.mono (w:=w) (x:=x) (y:=y) 1 1 0 (le_refl 1) (by decide : 0 ≤ 0)
  have hu : Cone.Hom w x y 1 0 (packedAxis w 0) (1-x) := by
    simpa [packedAxis,Cone.slot,Cone.wt] using
      Cone.Hom.mono (w:=w) (x:=x) (y:=y) 1 0 0 (by decide : 0 ≤ 1) (le_refl 0)
  have hy : Cone.Hom w x y 0 1 (packedAxis w 37) y := by
    simpa [packedAxis,Cone.slot,Cone.wt] using
      Cone.Hom.mono (w:=w) (x:=x) (y:=y) 1 0 1 (by decide : 0 ≤ 0) (le_refl 1)
  have hv : Cone.Hom w x y 0 1 (packedAxis w 0) (1-y) := by
    simpa [packedAxis,Cone.slot,Cone.wt] using
      Cone.Hom.mono (w:=w) (x:=x) (y:=y) 1 0 0 (le_refl 0) (by decide : 0 ≤ 1)
  have ht := (hv.add hy).changeVal (b:=1) (by ring)
  have hq := ((hv.squared.scale a).add ((hv.mul hy).scale b)).add (hy.squared.scale c)
  have h := (hx.squared.mul (hu.power 34)).mul (hq.mul (ht.power 16))
  simp only [deg_mul,dbl,quad] at h
  apply h.changeVal
  ring

theorem sound (hp : Cone.Hom w x y 36 18 p z) (hx : x ∈ UnitI) (hy : y ∈ UnitI)
    (h : accept w p a b c = true) : 0 ≤ z := by
  simp only [accept,Bool.and_eq_true] at h
  have hq := of_decide_eq_true h.1
  have ha : (0:ℝ) ≤ a := by exact_mod_cast hq.1
  have hc : (0:ℝ) ≤ c := by exact_mod_cast hq.2.1
  have hab : (0:ℝ) ≤ b ∨ (b:ℝ)^2 ≤ 4*a*c := by
    rcases hq.2.2 with hb|hd
    · exact Or.inl (by exact_mod_cast hb)
    · right
      have he : (b:ℝ)*b ≤ 4*a*c := by exact_mod_cast hd
      nlinarith only [he]
  have hv := homogeneous_quadratic ha hc hab (sub_nonneg.mpr hy.2) hy.1
  have hl : 0 ≤ x^2*(1-x)^34*((a:ℝ)*(1-y)^2+b*(1-y)*y+c*y^2) := by
    have hu := sub_nonneg.mpr hx.2
    positivity
  have hr := (hp.sub leadingRep).sound (by decide : 36 < 37)
    (by decide : Cone.slot 36 18 < 703) hx hy h.2
  linarith only [hl,hr]
end
end Kuramoto.Near.Central.Certificate.WeakPack
