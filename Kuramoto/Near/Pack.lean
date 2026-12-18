import Kuramoto.Near.Digits
/-! PROVED. Signed homogeneous polynomial arithmetic. The two powers are
    encoded by i + 17*j. Each endpoint, including the upper one, is retained. -/
namespace Kuramoto.Near
open Finset
structure Pack where
  z : ℤ
  mag : ℕ
def K (c : ℤ) : Pack := ⟨c,c.natAbs⟩
instance : Add Pack := ⟨fun a b => ⟨a.z+b.z, a.mag+b.mag⟩⟩
instance : Neg Pack := ⟨fun a => ⟨-a.z, a.mag⟩⟩
instance : Sub Pack := ⟨fun a b => a + -b⟩
instance : Mul Pack := ⟨fun a b => ⟨a.z*b.z, a.mag*b.mag⟩⟩
def radix (w : ℕ) : ℤ := 2^(w+1)
def slot (i j : ℕ) : ℕ := i+17*j
noncomputable def wt (x y : ℝ) (n m i j : ℕ) :=
  x^i*(1-x)^(n-i)*y^j*(1-y)^(m-j)
def Hom (w : ℕ) (x y : ℝ) (n m : ℕ) (p : Pack) (r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (i j : I → ℕ) (a : I → ℤ),
    (∀ t, i t ≤ n ∧ j t ≤ m) ∧ (∑ t, (a t).natAbs) ≤ p.mag ∧
    p.z = ∑ t, a t * radix w ^ slot (i t) (j t) ∧
    r = ∑ t, (a t : ℝ) * wt x y n m (i t) (j t)
namespace Hom
variable {x y r s : ℝ} {w n m n' m' : ℕ} {p q : Pack}

lemma mono (c : ℤ) (i j : ℕ) (hi : i ≤ n) (hj : j ≤ m) :
    Hom w x y n m ⟨c * radix w ^ slot i j,c.natAbs⟩ ((c:ℝ)*wt x y n m i j) := by
  refine ⟨Unit,inferInstance,fun _ => i,fun _ => j,fun _ => c,fun _ => ⟨hi,hj⟩,?_⟩
  simp

lemma const (c : ℤ) : Hom w x y 0 0 (K c) (c:ℝ) := by
  simpa [slot,wt,K] using (mono (w:=w) (x:=x) (y:=y) c 0 0 le_rfl le_rfl)

lemma add (h : Hom w x y n m p r) (g : Hom w x y n m q s) :
    Hom w x y n m (p+q) (r+s) := by
  obtain ⟨I,fi,i,j,a,hd,hm,hz,hr⟩ := h
  obtain ⟨J,fj,k,l,b,he,ho,hu,hs⟩ := g
  refine ⟨I ⊕ J,inferInstance,Sum.elim i k,Sum.elim j l,Sum.elim a b,?_,?_,?_,?_⟩
  · rintro (t|t); exact hd t; exact he t
  · rw [Fintype.sum_sum_type]; exact Nat.add_le_add hm ho
  · change p.z+q.z = _; rw [Fintype.sum_sum_type,hz,hu]; rfl
  · rw [Fintype.sum_sum_type, hr, hs]; rfl

lemma neg (h : Hom w x y n m p r) : Hom w x y n m (-p) (-r) := by
  obtain ⟨I,fi,i,j,a,hd,hm,hz,hr⟩ := h
  refine ⟨I,fi,i,j,fun t => -a t,hd,?_,?_,?_⟩
  · simp only [Int.natAbs_neg]; exact hm
  · change -p.z = _
    simp [hz]
  · simp [hr]

lemma sub (h : Hom w x y n m p r) (g : Hom w x y n m q s) :
    Hom w x y n m (p-q) (r-s) := by
  rw [sub_eq_add_neg]; exact h.add g.neg

lemma mul (h : Hom w x y n m p r) (g : Hom w x y n' m' q s) :
    Hom w x y (n+n') (m+m') (p*q) (r*s) := by
  obtain ⟨I,fi,i,j,a,hd,hm,hz,hr⟩ := h
  obtain ⟨J,fj,k,l,b,he,ho,hu,hs⟩ := g
  refine ⟨I × J,inferInstance,fun t => i t.1+k t.2,fun t => j t.1+l t.2,
    fun t => a t.1*b t.2,?_,?_,?_,?_⟩
  · exact fun t => ⟨Nat.add_le_add (hd _).1 (he _).1,Nat.add_le_add (hd _).2 (he _).2⟩
  · simp only [Fintype.sum_prod_type, Int.natAbs_mul, ← mul_sum, ← sum_mul]
    exact Nat.mul_le_mul hm ho
  · change p.z*q.z = _
    rw [hz,hu,Fintype.sum_prod_type, sum_mul]
    apply sum_congr rfl; intro u _
    rw [mul_sum]; apply sum_congr rfl; intro v _
    rw [show slot (i u+k v) (j u+l v) = slot (i u) (j u) + slot (k v) (l v) by unfold slot; omega, pow_add]
    ring
  · rw [hr,hs,Fintype.sum_prod_type,sum_mul]
    apply sum_congr rfl; intro u _
    rw [mul_sum]; apply sum_congr rfl; intro v _
    have := hd u
    have := he v
    simp only [wt, Int.cast_mul, show n+n'-(i u+k v) = (n-i u)+(n'-k v) by omega,
      show m+m'-(j u+l v) = (m-j u)+(m'-l v) by omega, pow_add]
    ring

lemma scale (c : ℤ) (h : Hom w x y n m p r) : Hom w x y n m (p*K c) (r*c) :=
  h.mul (const _)

lemma zero (w : ℕ) (x y : ℝ) (n m : ℕ) : Hom w x y n m (K 0) 0 := by
  simpa [K] using (mono (w:=w) (x:=x) (y:=y) 0 0 0 (Nat.zero_le n) (Nat.zero_le m))

def accept (w N : ℕ) (p : Pack) : Bool := decide (p.mag < 2^w) && signs w N p.z

theorem sound {N : ℕ} (h : Hom w x y n m p r) (hn : n < 17) (hN : slot n m < N)
    (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (hok : accept w N p = true) : 0 ≤ r := by
  obtain ⟨I,fi,i,j,a,hd,hm,hz,hr⟩ := h
  simp only [accept, Bool.and_eq_true, decide_eq_true_eq] at hok
  let f (t : I) := slot (i t) (j t)
  have hf (t : I) (_ : t ∈ univ) : f t ∈ range N := by
    have := hd t
    simp only [mem_range, f, slot] at *
    omega
  let c (k : ℕ) := ∑ t ∈ univ with f t = k, a t
  have hc (k) (_ : k < N) : (c k).natAbs < 2^w :=
    lt_of_le_of_lt ((Int.natAbs_sum_le _ _).trans ((sum_le_sum_of_subset
      (filter_subset _ _)).trans hm)) hok.1
  have hz' : p.z = ∑ k ∈ range N, c k * (2^(w+1))^k := by
    rw [hz, ← sum_fiberwise_of_maps_to hf]
    apply sum_congr rfl; intro k _
    unfold c; rw [sum_mul]; apply sum_congr rfl; intro t ht
    change a t * radix w ^ f t = _
    rw [(mem_filter.mp ht).2]; rfl
  have hh := signs_sound c hc (hz' ▸ hok.2)
  have hwt (t) : wt x y n m (i t) (j t) = wt x y n m (f t % 17) (f t / 17) := by
    have := hd t
    unfold f slot
    congr 1 <;> omega
  rw [hr, ← sum_fiberwise_of_maps_to hf]
  apply sum_nonneg; intro k hk
  have e : (∑ t ∈ univ with f t = k, (a t : ℝ)*wt x y n m (i t) (j t)) =
      (c k:ℝ)*wt x y n m (k%17) (k/17) := by
    unfold c; rw [Int.cast_sum,sum_mul]
    apply sum_congr rfl; intro t ht
    rw [hwt t,(mem_filter.mp ht).2]
  rw [e]
  have hx0 := hx.1
  have hy0 := hy.1
  have hx1 := sub_nonneg.mpr hx.2
  have hy1 := sub_nonneg.mpr hy.2
  exact mul_nonneg (by exact_mod_cast hh k (mem_range.mp hk)) (by unfold wt; positivity)
end Hom
end Kuramoto.Near
