import Kuramoto.Near.U1StarQ
namespace Kuramoto.Near.Ultra.Star
open Finset
noncomputable section

def ref (a : ℝ) (j : Fin 4) : Fin 2 → ℝ :=
  ![![Real.sqrt (1-a),0],![0,Real.sqrt a],![-Real.sqrt (1-a),0],![0,-Real.sqrt a]] j
def qVector (a s d : ℝ) : Fin 2 → ℝ :=
  ![Real.sqrt (1-a)*d^2,Real.sqrt a*ratio*s*d]
def dVector (a y z : ℝ) : Fin 2 → ℝ := ![Real.sqrt (1-a)*y,Real.sqrt a*z]
def dist (v u : Fin 2 → ℝ) := ∑ i, (v i-u i)^2

def dDa (a y z : ℝ) := (1-a)*y^2+a*(z+1)^2
def dDb (a y z : ℝ) := (1-a)*(y+1)^2+a*z^2
def dDj (a y z : ℝ) := (1-a)*(y-1)^2+a*z^2
def dDn (a y z : ℝ) := (1-a)*y^2+a*(z-1)^2

lemma q_geometry {a s d : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    dist (qVector a s d) (ref a 0)=qOwnDist a s d ∧
    dist (qVector a s d) (ref a 1)=qNearDist a s d ∧
    dist (qVector a s d) (ref a 2)=qOppDist a s d ∧
    dist (qVector a s d) (ref a 3)=qFarDist a s d := by
  have hb0 := sub_nonneg.mpr hb
  simp [dist,qVector,ref,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,sub_zero,zero_sub,neg_sq,
    qOwnDist,qNearDist,qOppDist,qFarDist]
  constructor
  · ring_nf
    simp only [Real.sq_sqrt ha,Real.sq_sqrt hb0]
    ring
  constructor
  · ring_nf
    simp only [Real.sq_sqrt ha,Real.sq_sqrt hb0]
    ring
  constructor
  · ring_nf
    simp only [Real.sq_sqrt ha,Real.sq_sqrt hb0]
    ring
  · ring_nf
    simp only [Real.sq_sqrt ha,Real.sq_sqrt hb0]
    ring

lemma d_geometry {a y z : ℝ} (ha : 0 ≤ a) (hb : a ≤ 1) :
    dist (dVector a y z) (ref a 0)=dDj a y z ∧
    dist (dVector a y z) (ref a 1)=dDn a y z ∧
    dist (dVector a y z) (ref a 2)=dDb a y z ∧
    dist (dVector a y z) (ref a 3)=dDa a y z := by
  have hb0 := sub_nonneg.mpr hb
  simp [dist,dVector,ref,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_three,Matrix.vecHead,Matrix.vecTail,sub_zero,zero_sub,neg_sq,
    dDj,dDn,dDb,dDa]
  constructor
  · ring_nf
    simp only [Real.sq_sqrt ha,Real.sq_sqrt hb0]
    ring
  constructor
  · ring_nf
    simp only [Real.sq_sqrt ha,Real.sq_sqrt hb0]
    ring
  constructor
  · ring_nf
    simp only [Real.sq_sqrt ha,Real.sq_sqrt hb0]
    ring
  · ring_nf
    simp only [Real.sq_sqrt ha,Real.sq_sqrt hb0]
    ring
end
end Kuramoto.Near.Ultra.Star
