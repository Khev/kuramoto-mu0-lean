import Kuramoto.Near.Pack
/-! PROVED. Batched linear control arithmetic. One guarded signed radix integer
checks a whole angular control vector; all scalar products retain their exact data. -/
namespace Kuramoto.Middle.Controls
open Kuramoto.Near Finset
deriving instance DecidableEq for Pack

def encode (w : ℕ) : List ℤ → Pack
  | [] => K 0
  | a::xs => let p := encode w xs; ⟨a+radix w*p.z,a.natAbs+p.mag⟩

lemma encode_mag (w : ℕ) (xs : List ℤ) :
    (encode w xs).mag = ∑ i ∈ range xs.length, (xs.getD i 0).natAbs := by
  induction xs with
  | nil => simp [encode,K]
  | cons a xs ih =>
    simp only [encode,List.length_cons,sum_range_succ',List.getD_cons_zero,
      List.getD_cons_succ,ih]
    omega

lemma encode_z (w : ℕ) (xs : List ℤ) :
    (encode w xs).z = ∑ i ∈ range xs.length, xs.getD i 0*radix w^i := by
  induction xs with
  | nil => simp [encode,K]
  | cons a xs ih =>
    simp only [encode,List.length_cons,sum_range_succ',List.getD_cons_zero,
      List.getD_cons_succ,ih,pow_zero,mul_one,pow_succ,mul_sum]
    rw [add_comm]
    congr 1
    apply sum_congr rfl; intro i _; ring

structure Rep (w n : ℕ) (p : Pack) (f : ℕ → ℤ) : Prop where
  mag : ∑ i ∈ range n, (f i).natAbs ≤ p.mag
  code : p.z = ∑ i ∈ range n, f i*radix w^i

lemma ofList (w : ℕ) (xs : List ℤ) : Rep w xs.length (encode w xs) (fun i => xs.getD i 0) :=
  ⟨(encode_mag w xs).ge,encode_z w xs⟩

variable {w n : ℕ} {p q : Pack} {f g : ℕ → ℤ}
lemma Rep.add (a : Rep w n p f) (b : Rep w n q g) :
    Rep w n (p+q) (fun i => f i+g i) := by
  constructor
  · apply (sum_le_sum fun i _ => Int.natAbs_add_le _ _).trans
    rw [sum_add_distrib]
    exact Nat.add_le_add a.mag b.mag
  · change p.z+q.z = _
    rw [a.code,b.code,← sum_add_distrib]
    apply sum_congr rfl; intro i _; ring

lemma Rep.neg (a : Rep w n p f) : Rep w n (-p) (fun i => -f i) := by
  constructor
  · change (∑ i ∈ range n, (-f i).natAbs) ≤ p.mag
    simpa using a.mag
  · change -p.z = _; rw [a.code]; simp

lemma Rep.sub (a : Rep w n p f) (b : Rep w n q g) :
    Rep w n (p-q) (fun i => f i-g i) := by
  change Rep w n (p + -q) (fun i => f i-g i)
  simpa only [sub_eq_add_neg] using a.add b.neg

lemma Rep.scale (a : Rep w n p f) (k : ℤ) :
    Rep w n (p*K k) (fun i => f i*k) := by
  constructor
  · simp only [Int.natAbs_mul,← sum_mul]
    exact Nat.mul_le_mul_right k.natAbs a.mag
  · change p.z*k = _
    rw [a.code,sum_mul]
    apply sum_congr rfl; intro i _; ring

def nonnegCheck (w n : ℕ) (p : Pack) : Bool := decide (p.mag < 2^w) && signs w n p.z

lemma Rep.sound (a : Rep w n p f) (h : nonnegCheck w n p = true) :
    ∀ i < n, 0 ≤ f i := by
  simp only [nonnegCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have hf (i) (hi : i < n) : (f i).natAbs < 2^w :=
    lt_of_le_of_lt ((single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans a.mag) h.1
  have hc : p.z = ∑ i ∈ range n, f i*(2^(w+1))^i := by simpa only [radix] using a.code
  exact signs_sound f hf (by rw [← hc]; exact h.2)

def ones (w n : ℕ) : Pack := encode w (List.replicate n 1)
lemma ones_rep (w n : ℕ) : Rep w n (ones w n) (fun _ => 1) := by
  constructor
  · change (∑ i ∈ range n, (1:ℤ).natAbs) ≤ (encode w (List.replicate n 1)).mag
    rw [encode_mag,List.length_replicate]
    apply le_of_eq
    apply sum_congr rfl; intro i hi
    simp [List.getD_replicate,mem_range.mp hi]
  · change (encode w (List.replicate n 1)).z = ∑ i ∈ range n, (1:ℤ)*radix w^i
    rw [encode_z,List.length_replicate]
    apply sum_congr rfl; intro i hi
    simp [List.getD_replicate,mem_range.mp hi]

def positiveCheck (w n : ℕ) (p : Pack) : Bool := nonnegCheck w n (p-ones w n)
lemma Rep.positive (a : Rep w n p f) (h : positiveCheck w n p = true) :
    ∀ i < n, 0 < f i := by
  have hg := (a.sub (ones_rep w n)).sound h
  intro i hi
  have := hg i hi
  omega
end Kuramoto.Middle.Controls
