import Kuramoto.Middle.Base
/-! Exact barycentric geometry for signed W-prism midpoint meshes, including
all mass ties and both children of every edge bisection. -/
namespace Kuramoto.Middle.PrismGeometry
open Finset
abbrev Triangle := Fin 3 → Fin 4 → ℚ
noncomputable def Mem (T : Triangle) (x : Fin 4 → ℝ) : Prop :=
  ∃ w : Fin 3 → ℝ, (∀ i, 0≤w i) ∧ (∑ i, w i)=1 ∧
    ∀ k, x k=∑ i, w i*(T i k:ℝ)

def mid (T : Triangle) (i j : Fin 3) : Fin 4 → ℚ := fun k => (T i k+T j k)/2
def replace (T : Triangle) (i j : Fin 3) : Triangle := Function.update T i (mid T i j)

lemma split_half {T : Triangle} {x : Fin 4 → ℝ} (w : Fin 3 → ℝ)
    (hw : ∀ i, 0≤w i) (hs : (∑ i,w i)=1) (he : ∀ k,x k=∑ i,w i*(T i k:ℝ))
    (i j : Fin 3) (hne : i≠j) (hij : w i≤w j) : Mem (replace T i j) x := by
  let v := Function.update (Function.update w i (2*w i)) j (w j-w i)
  refine ⟨v,?_,?_,?_⟩
  · intro k
    by_cases hk : k=j
    · subst k; simpa [v] using hij
    by_cases hl : k=i
    · subst k; simp [v,hne,hw i]
    · simpa [v,hk,hl] using hw k
  · dsimp [v]
    fin_cases i <;> fin_cases j <;> simp at hne ⊢ <;>
      simp [Fin.sum_univ_three,Function.update] at hs ⊢ <;> linarith
  · intro k
    rw [he k]
    dsimp [v,replace,mid]
    fin_cases i <;> fin_cases j <;> simp at hne ⊢ <;>
      simp [Fin.sum_univ_three,Function.update,mid] <;> push_cast <;> ring

lemma split_cover {T : Triangle} {x : Fin 4 → ℝ} (h : Mem T x)
    (i j : Fin 3) (hne : i≠j) : Mem (replace T i j) x ∨ Mem (replace T j i) x := by
  obtain ⟨w,hw,hs,he⟩ := h
  rcases le_total (w i) (w j) with hij|hji
  · exact Or.inl (split_half w hw hs he i j hne hij)
  · exact Or.inr (split_half w hw hs he j i hne.symm hji)

inductive Mesh where
  | leaf : ℕ → Mesh
  | node : (i j : Fin 3) → i≠j → Mesh → Mesh → Mesh

def Mesh.leaves : Mesh → Triangle → List (ℕ × Triangle)
  | .leaf n,T => [(n,T)]
  | .node i j _ l r,T => l.leaves (replace T i j)++r.leaves (replace T j i)

theorem Mesh.cover (t : Mesh) (T : Triangle) {x : Fin 4 → ℝ} (hx : Mem T x) :
    ∃ n U, (n,U) ∈ t.leaves T ∧ Mem U x := by
  induction t generalizing T with
  | leaf n => exact ⟨n,T,by simp [Mesh.leaves],hx⟩
  | node i j hne l r hl hr =>
    rcases split_cover hx i j hne with h|h
    · obtain ⟨n,U,hm,hU⟩ := hl _ h
      exact ⟨n,U,by simp [Mesh.leaves,hm],hU⟩
    · obtain ⟨n,U,hm,hU⟩ := hr _ h
      exact ⟨n,U,by simp [Mesh.leaves,hm],hU⟩

def standard : Triangle := ![![-3,1,1,1],![-1,-1,1,1],![-1/3,-1/3,-1/3,1]]

lemma sorted_root (p : Fin 4 → ℝ) (h01 : p 0≤p 1) (h12 : p 1≤p 2) (h23 : p 2≤p 3)
    (hs : (∑ i,p i)=1) (hm : 1/4<p 3) :
    Mem standard (fun i => (p i-1/4)/(p 3-1/4)) := by
  let d := p 3-1/4
  have hd : 0<d := by dsimp [d]; linarith
  let w : Fin 3 → ℝ := ![(p 1-p 0)/(4*d),(p 2-p 1)/(2*d),3*(p 3-p 2)/(4*d)]
  refine ⟨w,?_,?_,?_⟩
  · intro i; fin_cases i <;> simp [w] <;> positivity
  · rw [Fin.sum_univ_three]
    change (p 1-p 0)/(4*d)+(p 2-p 1)/(2*d)+3*(p 3-p 2)/(4*d)=1
    simp only [Fin.sum_univ_four] at hs
    field_simp
    dsimp [d] at *
    nlinarith
  · intro i
    have hs' : p 0+p 1+p 2+p 3=1 := by simpa only [Fin.sum_univ_four] using hs
    change (p i-1/4)/d= _
    fin_cases i <;>
      norm_num [Fin.sum_univ_three,w,standard] <;>
      field_simp <;>
      dsimp [d] at * <;>
      nlinarith

def order (o : Fin 3) : Equiv.Perm (Fin 4) :=
  if o=0 then ⟨![0,3,1,2],![0,2,3,1],by intro i; fin_cases i <;> decide,by intro i; fin_cases i <;> decide⟩
  else if o=1 then ⟨![0,3,2,1],![0,3,2,1],by intro i; fin_cases i <;> decide,by intro i; fin_cases i <;> decide⟩
  else ⟨![0,2,3,1],![0,3,1,2],by intro i; fin_cases i <;> decide,by intro i; fin_cases i <;> decide⟩

def root (o : Fin 3) : Triangle := fun i j => standard i ((order o).symm j)

lemma relabel (e : Equiv.Perm (Fin 4)) {T : Triangle} {x : Fin 4 → ℝ}
    (h : Mem T (fun i => x (e i))) : Mem (fun i j => T i (e.symm j)) x := by
  obtain ⟨w,hw,hs,he⟩ := h
  refine ⟨w,hw,hs,?_⟩
  intro k
  simpa only [Equiv.apply_symm_apply] using he (e.symm k)

lemma ordered_root {V : Type} [Fintype V] [Nonempty V] {θ : V → ℝ}
    (O : Mu0.OrderedSheets θ) (hm : 1/4 < max (O.X 1) (O.X 2)) :
    ∃ o : Fin 3, Mem (root o) (fun i => (O.X i-1/4)/(max (O.X 1) (O.X 2)-1/4)) := by
  have hs (o : Fin 3) : (∑ i,O.X (order o i))=1 := by
    rw [Equiv.sum_comp]; exact O.mass_one
  rcases le_total (O.X 1) (O.X 2) with h12|h21
  · rw [max_eq_right h12] at hm ⊢
    refine ⟨0,?_⟩
    apply relabel (order 0)
    exact sorted_root (fun i => O.X (order 0 i)) (O.W_le 3) O.C_le_A h12 (hs 0) hm
  · rw [max_eq_left h21] at hm ⊢
    rcases le_total (O.X 3) (O.X 2) with h32|h23
    · refine ⟨1,?_⟩
      apply relabel (order 1)
      exact sorted_root (fun i => O.X (order 1 i)) (O.W_le 3) h32 h21 (hs 1) hm
    · refine ⟨2,?_⟩
      apply relabel (order 2)
      exact sorted_root (fun i => O.X (order 2 i)) (O.W_le 2) h23 O.C_le_A (hs 2) hm
end Kuramoto.Middle.PrismGeometry
