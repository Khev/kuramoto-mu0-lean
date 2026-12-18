import Kuramoto.Kernel.Tensor

/-! An executable rational tensor Bernstein checker with a proved soundness theorem.
The tree is untrusted data; signs, transforms and both subdivision branches are checked. -/
open Finset
namespace Kuramoto.Kernel.Bernstein

def ratCasteljau : ℕ → (ℕ → ℚ) → ℚ → ℚ
  | 0, b, _ => b 0
  | n+1, b, t => (1-t) * ratCasteljau n b t + t * ratCasteljau n (fun i => b (i+1)) t

theorem cast_ratCasteljau (n : ℕ) (b : ℕ → ℚ) (t : ℚ) :
    (ratCasteljau n b t : ℝ) = casteljau n (fun i => (b i : ℝ)) (t : ℝ) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih => simp only [ratCasteljau, Rat.cast_add, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_one, ih, casteljau]

def ratLeft (b : ℕ → ℚ) (i : ℕ) : ℚ := ratCasteljau i b (1/2)
def ratRight (n : ℕ) (b : ℕ → ℚ) (i : ℕ) : ℚ := ratLeft (fun k => b (n-k)) (n-i)

lemma cast_ratLeft (b : ℕ → ℚ) (i : ℕ) :
    (ratLeft b i : ℝ) = leftControls (fun k => (b k : ℝ)) (1/2) i := by
  unfold ratLeft leftControls; rw [cast_ratCasteljau]; norm_num
lemma cast_ratRight (n : ℕ) (b : ℕ → ℚ) (i : ℕ) :
    (ratRight n b i : ℝ) = rightControls n (fun k => (b k : ℝ)) (1/2) i := by
  unfold ratRight rightControls; rw [cast_ratLeft]; norm_num

inductive SignTree
  | leaf
  | splitX (left right : SignTree)
  | splitY (left right : SignTree)
  deriving Repr, DecidableEq

/-- Strict and weak conventions are retained, rather than silently interchanged. -/
def checkLeaf (strict : Bool) (n m : ℕ) (b : ℕ → ℕ → ℚ) : Bool :=
  decide (∀ i : Fin (n+1), ∀ j : Fin (m+1), if strict then 0 < b i j else 0 ≤ b i j)

def check (strict : Bool) (n m : ℕ) (b : ℕ → ℕ → ℚ) : SignTree → Bool
  | .leaf => checkLeaf strict n m b
  | .splitX l r =>
      check strict n m (fun i j => ratLeft (fun k => b k j) i) l &&
      check strict n m (fun i j => ratRight n (fun k => b k j) i) r
  | .splitY l r =>
      check strict n m (fun i j => ratLeft (b i) j) l &&
      check strict n m (fun i j => ratRight m (b i) j) r

noncomputable def Signed (strict : Bool) (z : ℝ) : Prop := if strict then 0 < z else 0 ≤ z

lemma checkLeaf_sound (strict : Bool) (n m : ℕ) (b : ℕ → ℕ → ℚ)
    (h : checkLeaf strict n m b = true) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    Signed strict (tensorEval n m (fun i j => (b i j : ℝ)) s t) := by
  have hq := of_decide_eq_true h
  cases strict with
  | false =>
    apply tensor_nonneg n m _ hs ht
    intro i hi j hj
    have hp := hq ⟨i, by omega⟩ ⟨j, by omega⟩
    exact_mod_cast hp
  | true =>
    apply tensor_pos n m _ hs ht
    intro i hi j hj
    have hp := hq ⟨i, by omega⟩ ⟨j, by omega⟩
    exact_mod_cast hp

lemma half_parameter_left {x : ℝ} (hx : x ∈ Set.Icc 0 1) (h : x ≤ 1/2) :
    2*x ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> linarith [hx.1]
lemma half_parameter_right {x : ℝ} (hx : x ∈ Set.Icc 0 1) (h : 1/2 ≤ x) :
    2*x-1 ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> linarith [hx.2]

/-- Every accepted finite tree proves the requested sign on the entire closed rectangle. -/
theorem check_sound (strict : Bool) (n m : ℕ) (b : ℕ → ℕ → ℚ) (tree : SignTree)
    (h : check strict n m b tree = true) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    Signed strict (tensorEval n m (fun i j => (b i j : ℝ)) s t) := by
  induction tree generalizing b s t with
  | leaf => exact checkLeaf_sound strict n m b h hs ht
  | splitX l r ihl ihr =>
    simp only [check, Bool.and_eq_true] at h
    by_cases hx : s ≤ 1/2
    · have hp := ihl _ h.1 (half_parameter_left hs hx) ht
      simp_rw [cast_ratLeft] at hp
      rw [tensor_left_x] at hp
      have he : (1/2 : ℝ)*(2*s) = s := by ring
      rwa [he] at hp
    · have hp := ihr _ h.2 (half_parameter_right hs (le_of_lt (lt_of_not_ge hx))) ht
      simp_rw [cast_ratRight] at hp
      rw [tensor_right_x] at hp
      have he : (1/2 : ℝ)+(1-1/2)*(2*s-1) = s := by ring
      rwa [he] at hp
  | splitY l r ihl ihr =>
    simp only [check, Bool.and_eq_true] at h
    by_cases hx : t ≤ 1/2
    · have hp := ihl _ h.1 hs (half_parameter_left ht hx)
      simp_rw [cast_ratLeft] at hp
      rw [tensor_left_y] at hp
      have he : (1/2 : ℝ)*(2*t) = t := by ring
      rwa [he] at hp
    · have hp := ihr _ h.2 hs (half_parameter_right ht (le_of_lt (lt_of_not_ge hx)))
      simp_rw [cast_ratRight] at hp
      rw [tensor_right_y] at hp
      have he : (1/2 : ℝ)+(1-1/2)*(2*t-1) = t := by ring
      rwa [he] at hp

/-- Executable rational counterpart of the exact conversion matrix. -/
def ratConvert (n : ℕ) (c : ℕ → ℚ) (i : ℕ) : ℚ :=
  ∑ k ∈ range (n+1), c k * (i.choose k : ℚ) / (n.choose k : ℚ)

def ratTensorConvert (n m : ℕ) (c : ℕ → ℕ → ℚ) (i j : ℕ) : ℚ :=
  ratConvert n (fun k => ratConvert m (c k) j) i

theorem cast_ratConvert (n : ℕ) (c : ℕ → ℚ) (i : ℕ) :
    (ratConvert n c i : ℝ) = convert n (fun k => (c k : ℝ)) i := by
  simp [ratConvert, convert]

theorem cast_ratTensorConvert (n m : ℕ) (c : ℕ → ℕ → ℚ) (i j : ℕ) :
    (ratTensorConvert n m c i j : ℝ) = tensorConvert n m (fun k l => (c k l : ℝ)) i j := by
  unfold ratTensorConvert tensorConvert
  rw [cast_ratConvert]
  congr 1
  funext k
  exact cast_ratConvert m (c k) j

/-- Reconstructing controls from monomial data and checking the tree proves the polynomial sign. -/
theorem check_polynomial_sound (strict : Bool) (n m : ℕ) (c : ℕ → ℕ → ℚ) (tree : SignTree)
    (h : check strict n m (ratTensorConvert n m c) tree = true) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    Signed strict (∑ k ∈ range (n+1), ∑ l ∈ range (m+1), (c k l : ℝ) * s^k * t^l) := by
  have hp := check_sound strict n m (ratTensorConvert n m c) tree h hs ht
  simp_rw [cast_ratTensorConvert] at hp
  rwa [tensor_conversion] at hp
end Kuramoto.Kernel.Bernstein
