import LeanFar.Cone
import Kuramoto.Far.Sound

/-! PROVED: grouped integer Gram contraction is nonnegative; no separate
numerical matrix-positivity oracle is required. Supports the LeanBench dot encoding. -/
open Finset
namespace LeanFar
open LeanBench LeanBench.Sound LeanBench.Trie

lemma dot_eq (u w : List ℤ) (n : ℕ) (hu : u.length ≤ n) :
    ((dot u w : ℤ) : ℝ) = ∑ t ∈ range n, (u.getD t 0 : ℝ) * (w.getD t 0 : ℝ) := by
  induction u generalizing w n with
  | nil => simp [dot]
  | cons a u ih =>
    cases w with
    | nil => simp [dot]
    | cons b w =>
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp at hu; omega⟩
      rw [Finset.sum_range_succ']
      simp only [dot, List.getD_cons_succ, List.getD_cons_zero]
      rw [← ih w m (by simpa using hu)]
      push_cast; ring

variable {F : Type}
noncomputable def grouped (H : F → F → ℝ) (col : F → List Int) : List F → ℝ
  | [] => 0
  | f :: gs => ((dot (col f) (col f) : ℤ) : ℝ) * H f f
      + (gs.map fun g => ((2 * dot (col f) (col g) : ℤ) : ℝ) * H f g).sum + grouped H col gs

lemma grouped_eq (H : F → F → ℝ) (col : F → List Int) (fs : List F) (n : ℕ)
    (h : ∀ f ∈ fs, (col f).length ≤ n) :
    grouped H col fs = ∑ t ∈ range n,
      Kuramoto.Far.qf H (fs.map fun f => (f, ((col f).getD t 0 : ℝ))) := by
  induction fs with
  | nil => simp [grouped, Kuramoto.Far.qf]
  | cons f gs ih =>
    have hf := h f (by simp)
    have row : ∀ gs : List F,
        (gs.map fun g => ((2 * dot (col f) (col g) : ℤ) : ℝ) * H f g).sum
        = ∑ t ∈ range n, 2 * ((gs.map fun f => (f, ((col f).getD t 0 : ℝ))).map
            fun x => ((col f).getD t 0 : ℝ) * x.2 * H f x.1).sum := by
      intro gs
      induction gs with
      | nil => simp
      | cons g gs ih =>
        simp only [List.map_cons,List.sum_cons,ih,mul_add,sum_add_distrib]
        congr 1
        push_cast
        rw [dot_eq _ _ n hf,mul_sum,sum_mul]
        refine sum_congr rfl fun t _ => ?_
        ring
    simp only [grouped,List.map_cons,Kuramoto.Far.qf]
    rw [ih fun f hf => h f (by simp [hf]),row,dot_eq _ _ n hf,sum_mul,
      ← sum_add_distrib,← sum_add_distrib]

lemma grouped_nonneg {H : F → F → ℝ} (hH : Kuramoto.Far.PSDk H)
    (col : F → List Int) (fs : List F) : 0 ≤ grouped H col fs := by
  obtain ⟨n,hn⟩ : ∃ n, ∀ f ∈ fs, (col f).length ≤ n := by
    induction fs with
    | nil => exact ⟨0,by simp⟩
    | cons f gs ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨max n (col f).length,fun g hg => ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · exact le_max_right _ _
      · exact (hn g hg).trans (le_max_left _ _)
  rw [grouped_eq H col fs n hn]
  exact sum_nonneg fun t _ => hH _

/-- This is the all-real-coordinate identity expected from chunk assembly. -/
noncomputable def groupedKernelValue (v : Nat → ℝ) (H : Kernel)
    (fs : List (Nat × List Int)) : ℝ :=
  grouped (fun a b : Nat × List Int => kernelValue v H a.1 b.1) Prod.snd fs

lemma groupedKernel_nonneg (v : Nat → ℝ) (H : Kernel)
    (hp : Kuramoto.Far.PSDk (kernelValue v H)) (fs : List (Nat × List Int)) :
    0 ≤ groupedKernelValue v H fs := by
  exact grouped_nonneg (hp.comap Prod.fst) Prod.snd fs


def groupRows (H : Kernel) : List (Nat × List Int) → List Row
  | [] => []
  | f :: fs => (f.2,(f::fs).map Prod.snd,(f::fs).map fun g => H f.1 g.1) :: groupRows H fs

lemma pairsValue_map (v : Nat → ℝ) (H : Kernel) (a : Nat × List Int)
    (fs : List (Nat × List Int)) :
    pairsValue v 2 a.2 (fs.map Prod.snd) (fs.map fun b => H a.1 b.1) =
      (fs.map fun b => ((2*dot a.2 b.2:ℤ):ℝ)*ev v (H a.1 b.1)).sum := by
  induction fs with
  | nil => rfl
  | cons b fs ih => simp only [List.map_cons,pairsValue,List.sum_cons,ih]

/-- PROVED: canonical complete grouped rows have exactly the PSD contraction value. -/
lemma groupRows_value (v : Nat → ℝ) (H : Kernel) (fs : List (Nat × List Int)) :
    rowsValue v (groupRows H fs) = groupedKernelValue v H fs := by
  induction fs with
  | nil => rfl
  | cons a fs ih =>
    simp only [groupRows,rowsValue,List.map_cons,pairsValue,pairsValue_map,ih,
      groupedKernelValue,grouped,kernelValue,one_mul]

lemma rowsValue_append (v : Nat → ℝ) (a b : List Row) :
    rowsValue v (a++b) = rowsValue v a+rowsValue v b := by
  induction a with
  | nil => simp [rowsValue]
  | cons a as ih => simp only [List.cons_append,rowsValue,ih]; ring

/-- PROVED: split row lists can be rejoined before applying PSD. Individual chunks need not be PSD. -/
lemma checked_group_nonneg (v : Nat → ℝ) (H : Kernel)
    (fs : List (Nat × List Int)) (chunks : List (List Row))
    (hjoin : chunks.flatten = groupRows H fs)
    (hp : Kuramoto.Far.PSDk (kernelValue v H)) :
    0 ≤ (chunks.map (rowsValue v)).sum := by
  have he : (chunks.map (rowsValue v)).sum = rowsValue v chunks.flatten := by
    clear hjoin hp
    induction chunks with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons,List.sum_cons,List.flatten_cons,rowsValue_append,ih]
  rw [he,hjoin,groupRows_value]
  exact groupedKernel_nonneg v H hp fs

/-- Generic grouped final join; scalar and equality semantics are explicit hypotheses. -/
theorem grouped_sound (v : Nat → ℝ) (hone : v 2 = 1)
    (scalar equation gram : ℝ) (c E : Int)
    (hs : 0 ≤ scalar) (he : equation = 0) (hg : 0 ≤ gram)
    (hE : 0 ≤ E) (hc : c < 0)
    (hi : ev v [(c,2)] = (E:ℝ)*gram + scalar + equation) : False := by
  simp only [ev_cons,ev_nil,hone,mul_one,add_zero] at hi
  have hE' : (0:ℝ) ≤ E := by exact_mod_cast hE
  have hc' : (c:ℝ) < 0 := by exact_mod_cast hc
  have hn := mul_nonneg hE' hg
  linarith

#print axioms grouped_nonneg
#print axioms grouped_sound
end LeanFar
