import Kuramoto.Envelope

/-! PROVED. A checkable list of column products on rectangles or paired closed
triangles. Each branch is verified by the original M1 arithmetic. -/
namespace Kuramoto.Envelope
open Kuramoto.Near Near.Central.Certificate Bilinear

inductive Plan where
  | box (w : ℕ) (t : SignTree)
  | radial (w : ℕ) (t s : SignTree)

def Plan.check (n : ℕ) (l r : Factors) : Plan → Bool
  | .box w t => rectCheck w n l r t
  | .radial w t s => triCheck w n l r t && triCheck w n r l s

lemma Plan.sound {n : ℕ} {l r : Factors} {t : Plan} (h : t.check n l r = true) :
    ∀ x ∈ UnitI, ∀ y ∈ UnitI, 0 ≤ value n l r x y := by
  cases t with
  | box w t => exact rectangle (w:=w) (t:=t) h
  | radial w t s =>
    simp only [check,Bool.and_eq_true] at h
    exact triangle_cover (triangle h.1) (triangle h.2)

structure Job where
  i : ℕ
  j : ℕ
  f : Plan
  g : Plan

abbrev Bank := ℕ → Factors
def Job.key (t : Job) := (t.i,t.j)
def Job.check (m n : ℕ) (l r : Bank) (t : Job) :=
  t.f.check m (l t.i) (r t.j) && t.g.check n (l t.i) (r t.j)

def indices (k : ℕ) :=
  (List.range k).flatMap fun i =>
    ((List.range k).filter (fun j => decide (i ≤ j))).map (fun j => (i,j))

lemma indices_mem {k i j : ℕ} (hi : i < k) (hj : j < k) (h : i ≤ j) : (i,j) ∈ indices k := by
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨j,?_,rfl⟩⟩
  simp [hj,h]

def Accepted (m n : ℕ) (l r : Bank) (ts : List Job) : Prop :=
  ts.all (Job.check m n l r) = true

variable {k m n : ℕ} {l r : Bank} {us ts : List Job}

lemma Accepted.join (h : Accepted m n l r us) (g : Accepted m n l r ts) :
    Accepted m n l r (us++ts) := by
  unfold Accepted at *
  rw [List.all_append,h,g]
  rfl

lemma Accepted.at_pair (h : Accepted m n l r ts) (hk : ts.map Job.key = indices k)
    (i j : Fin k) (hij : i ≤ j) :
    (∀ u ∈ UnitI, ∀ v ∈ UnitI, 0 ≤ value m (l i) (r j) u v) ∧
    (∀ u ∈ UnitI, ∀ v ∈ UnitI, 0 ≤ value n (l i) (r j) u v) := by
  have hm := indices_mem i.isLt j.isLt hij
  rw [← hk,List.mem_map] at hm
  obtain ⟨t,ht,he⟩ := hm
  have hs := List.all_eq_true.mp h t ht
  simp only [Job.key,Prod.mk.injEq] at he
  simp only [Job.check,he.1,he.2,Bool.and_eq_true] at hs
  exact ⟨Plan.sound hs.1,Plan.sound hs.2⟩
end Kuramoto.Envelope
