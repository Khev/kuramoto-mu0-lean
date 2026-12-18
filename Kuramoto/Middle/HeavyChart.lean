import Kuramoto.Middle.HomogeneousSafe
import Kuramoto.Middle.HeavyWeights
/-! PROVED common closed angular coordinates for homogeneous heavy packets. -/
namespace Kuramoto.Middle.HeavyChart
open Kuramoto.Near Mu0 Finset
noncomputable section

def left (k : Fin 5) : ℚ := ![0,3/50,9/50,2/5,13/20] k
def right (k : Fin 5) : ℚ := ![3/50,9/50,2/5,13/20,829/1000] k
def location (k : Fin 5) (u : ℝ) := (left k:ℝ)+((right k:ℝ)-left k)*u
def signed (b : Bool) (x : ℝ) := if b then -x else x

lemma signed_sq (b : Bool) (x : ℝ) : signed b x ^ 2 = x^2 := by
  cases b <;> simp [signed]
lemma signed_signed (a b : Bool) (x : ℝ) :
    signed (a ^^ b) x = signed a (signed b x) := by cases a <;> cases b <;> simp [signed]
lemma interval (k : Fin 5) : (left k:ℝ) < right k := by
  fin_cases k <;> norm_num [left,right]

lemma locate {x : ℝ} (hx : |x| < 829/1000) :
    ∃ (k : Fin 5) (b : Bool) (u : ℝ), u ∈ UnitI ∧ x = signed b (location k u) := by
  have choose_interval : ∃ k : Fin 5, (left k:ℝ) ≤ |x| ∧ |x| ≤ right k := by
    by_cases h0 : |x| ≤ 3/50
    · exact ⟨0,by simpa [left] using abs_nonneg x,by simpa [right] using h0⟩
    by_cases h1 : |x| ≤ 9/50
    · exact ⟨1,by norm_num [left]; linarith,by simpa [right] using h1⟩
    by_cases h2 : |x| ≤ 2/5
    · exact ⟨2,by norm_num [left]; linarith,by simpa [right] using h2⟩
    by_cases h3 : |x| ≤ 13/20
    · exact ⟨3,by norm_num [left]; linarith,by simpa [right] using h3⟩
    exact ⟨4,by norm_num [left]; linarith,by simpa [right] using hx.le⟩
  obtain ⟨k,hl,hr⟩ := choose_interval
  have hd := sub_pos.mpr (interval k)
  let u := (|x|-(left k:ℝ))/((right k:ℝ)-left k)
  have hu : u ∈ UnitI := ⟨div_nonneg (sub_nonneg.mpr hl) hd.le,
    (div_le_one hd).mpr (by linarith)⟩
  have he : location k u = |x| := by
    unfold location u; field_simp; ring
  by_cases hs : 0 ≤ x
  · exact ⟨k,false,u,hu,by simpa [signed,he,abs_of_nonneg hs]⟩
  · exact ⟨k,true,u,hu,by simp [signed,he,abs_of_neg (lt_of_not_ge hs)]⟩

structure Coordinate (x : ℝ) where
  k : Fin 5
  neg : Bool
  u : ℝ
  unit : u ∈ UnitI
  eq : x = signed neg (location k u)

def choose {x : ℝ} (hx : |x| < 829/1000) : Coordinate x := Classical.choice (by
  obtain ⟨k,b,u,hu,he⟩ := locate hx
  exact ⟨⟨k,b,u,hu,he⟩⟩)

def idx (j : Fin 4) (b : Bool) (k : Fin 5) : ℕ := j.val*10+(if b then 5 else 0)+k.val
def blank : Homogeneous.Piece :=
  ⟨0,0,0,⟨0,0,0⟩,⟨0,0,0⟩,fun _ => ⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩
def piece (ps : List Homogeneous.Piece) (j : Fin 4) (b : Bool) (k : Fin 5) :=
  ps.getD (idx j b k) blank

deriving instance DecidableEq for Homogeneous.Quad
deriving instance DecidableEq for Homogeneous.Piece

def qsign (b : Bool) (x : ℚ) := if b then -x else x
def layoutCheck (ps : List Homogeneous.Piece) : Bool := decide (
  ∀ (j : Fin 4) (b : Bool) (k : Fin 5),
    piece ps j b k ∈ ps ∧ (piece ps j b k).j=j ∧
    (piece ps j b k).lo=qsign b (left k) ∧
    (piece ps j b k).hi=qsign b (right k))

lemma layout (ps : List Homogeneous.Piece) (h : layoutCheck ps = true)
    (j : Fin 4) (b : Bool) (k : Fin 5) (u : ℝ) :
    piece ps j b k ∈ ps ∧ (piece ps j b k).j=j ∧
    (piece ps j b k).x u = signed b (location k u) := by
  obtain ⟨hm,hj,hl,hr⟩ := of_decide_eq_true h j b k
  refine ⟨hm,hj,?_⟩
  unfold Homogeneous.Piece.x
  rw [hl,hr]
  cases b <;> simp [qsign,signed,location] <;> ring
end
end Kuramoto.Middle.HeavyChart
