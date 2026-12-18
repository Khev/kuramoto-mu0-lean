import Kuramoto.Near.M1Envelope
set_option maxHeartbeats 0
set_option maxRecDepth 50000
namespace Kuramoto.Near.Central.Certificate.Factor
open Mu0 RPoly Finset

def neg (p : P) := scale (-1) p
def sum4 (f : Fin 4 → P) := add (add (f 0) (f 1)) (add (f 2) (f 3))
def nQ : ℚ := 2/(7+650569166944799/10^15)
def cornerQ (j : Fin 4) : ℚ × ℚ × ℚ :=
  (nQ-((if j=1 then 1 else 0)+(if j=3 then 1 else 0))/2,
    (if j=2 then 1 else 0)-nQ,((if j=1 then 1 else 0)-(if j=3 then 1 else 0))/2)
def signed (p : Fin 42) : P := scale (if (segments p).negative then -1 else 1) (packets p).radius
def den (p : Fin 42) : P := chartDen (packets p)
def omega (p : Fin 42) : P := fourthP (den p)
def cosine (p : Fin 42) : P := chartCos (packets p)
def cubicDen (p : Fin 42) : P := mul (square (den p)) (den p)
def pturn (j : Fin 4) (c s : P) : P × P :=
  if j=0 then (c,s) else if j=1 then (neg s,c) else if j=2 then (neg c,neg s) else (s,neg c)
def cnum (p : Fin 42) : P := (pturn (segments p).j (mul (cosine p) (cubicDen p)) (mul (signed p) (cubicDen p))).1
def snum (p : Fin 42) : P := (pturn (segments p).j (mul (cosine p) (cubicDen p)) (mul (signed p) (cubicDen p))).2
def pnum (p : Fin 42) : P := mul (mul (cosine p) (signed p)) (add (square (cosine p)) (neg (square (signed p))))
def qnum (p : Fin 42) : P := momentNum (packets p)
def beta (d : Fin 15) (p : Fin 42) : P := mul (square (packets p).radius) (rawFields d p).degree
def delta (d : Fin 15) (p : Fin 42) : P := mul (square (packets p).radius) (costAt (packets p) d).width
def price0 (d : Fin 15) (p : Fin 42) (j : Fin 4) : P :=
  let c := costAt (packets p) d
  let v := cornerQ j
  mul (square (packets p).radius)
    (add c.base (add (scale v.1 c.a) (add (scale v.2.1 c.b) (scale v.2.2 c.d))))
def pay (d : Fin 15) (p : Fin 42) (j : Fin 4) : P :=
  mul (omega p) (add (scale (6929077063695863/10^16) (beta d p))
    (add (neg (price0 d p j)) (scale (1/10^12) (square (packets p).radius))))
def ind (p : Fin 42) (j : Fin 4) : P := scale (if (segments p).j=j then 1 else 0) (omega p)
def yn (d : Fin 15) (p : Fin 42) (j : Fin 4) : P :=
  add (scale (if (segments p).j=j then 1 else 0) (pnum p))
    (neg (mul (omega p) ((rawFields d p).shift j)))
def byn (d : Fin 15) (p : Fin 42) (j : Fin 4) : P :=
  add (scale (-4) (yn d p j))
    (neg (sum4 (fun i => scale ((freeGram d).matrix i j) (yn d p i))))
def norm (d : Fin 15) (p : Fin 42) : P :=
  add (square (rawFields d p).vx) (square (rawFields d p).vy)

def left (d : Fin 15) (p : Fin 42) : List P :=
  [pay d p 0,pay d p 1,pay d p 2,pay d p 3,
    ind p 0,ind p 1,ind p 2,ind p 3,
    mul (delta d p) (omega p),qnum p,scale 4 (pnum p),
    byn d p 0,byn d p 1,byn d p 2,byn d p 3,
    mul (beta d p) (omega p),omega p,
    mul (rawFields d p).torque (cnum p),mul (rawFields d p).torque (snum p),
    cnum p,snum p,mul (norm d p) (cnum p),mul (norm d p) (snum p),cnum p,snum p,
    scale 2 (mul (rawFields d p).vx (cnum p)),scale 2 (mul (rawFields d p).vx (snum p)),
    scale 2 (mul (rawFields d p).vy (cnum p)),scale 2 (mul (rawFields d p).vy (snum p)),
    scale (-14/10000) (ind p 2),scale (-14/10000) (ind p 3),
    scale (-14/10000) (ind p 0),scale (-14/10000) (ind p 1)]
def right (d : Fin 15) (p : Fin 42) : List P :=
  [ind p 0,ind p 1,ind p 2,ind p 3,
    pay d p 0,pay d p 1,pay d p 2,pay d p 3,
    qnum p,mul (delta d p) (omega p),pnum p,
    yn d p 0,yn d p 1,yn d p 2,yn d p 3,
    neg (omega p),neg (mul (beta d p) (omega p)),
    neg (snum p),cnum p,mul (rawFields d p).torque (snum p),neg (mul (rawFields d p).torque (cnum p)),
    neg (cnum p),neg (snum p),neg (mul (norm d p) (cnum p)),neg (mul (norm d p) (snum p)),
    mul (rawFields d p).vx (cnum p),mul (rawFields d p).vx (snum p),
    mul (rawFields d p).vy (cnum p),mul (rawFields d p).vy (snum p),
    ind p 0,ind p 1,ind p 2,ind p 3]

noncomputable section
lemma ev_neg (p : P) (u : ℝ) : ev (neg p) u = -ev p u := by simp [neg,ev_scale]
lemma ev_sum4 (f : Fin 4 → P) (u : ℝ) : ev (sum4 f) u = ∑ j, ev (f j) u := by
  simp [sum4,ev_add,Fin.sum_univ_succ];ring
lemma corner_cast (j : Fin 4) :
    (((cornerQ j).1:ℝ),((cornerQ j).2.1:ℝ),((cornerQ j).2.2:ℝ)) = corner j := by
  fin_cases j <;> norm_num [cornerQ,corner,nQ,nominal,Bounds.I]
lemma ev_signed (p : Fin 42) (u : ℝ) : ev (signed p) u = localX p u := by
  unfold signed localX orientation
  rw [ev_scale]
  cases (segments p).negative <;> norm_num
lemma ev_den (p : Fin 42) (u : ℝ) : ev (den p) u = chartD (localX p u) := by
  unfold den chartDen localX
  simp only [ev_add,ev_scale,square,ev_mul,ev]
  cases (segments p).negative <;> simp [orientation,chartD] <;> ring
lemma ev_cosine (p : Fin 42) (u : ℝ) : ev (cosine p) u = chartC (localX p u) := by
  unfold cosine chartCos localX
  simp only [ev_add,ev_scale,square,ev_mul,ev]
  cases (segments p).negative <;> simp [orientation,chartC] <;> ring
lemma ev_omega (p : Fin 42) (u : ℝ) : ev (omega p) u = (chartD (localX p u))^4 := by
  simp [omega,fourthP,square,ev_mul,ev_den];ring
lemma ev_cubic (p : Fin 42) (u : ℝ) : ev (cubicDen p) u = (chartD (localX p u))^3 := by
  simp [cubicDen,square,ev_mul,ev_den];ring
lemma ev_pnum (p : Fin 42) (u : ℝ) :
    ev (pnum p) u = ev (omega p) u*pvalue (localX p u) := by
  rw [pnum,ev_mul,ev_mul,ev_cosine,ev_signed,ev_add,ev_neg]
  simp only [square,ev_mul,ev_cosine,ev_signed]
  rw [ev_omega,pvalue]
  field_simp [(chartD_pos (localX p u)).ne']
  ring
lemma ev_qnum (p : Fin 42) (u : ℝ) :
    ev (qnum p) u = ev (omega p) u*q (ev (packets p).radius u) := by
  simp only [qnum,momentNum,square,ev_mul,chartCos,ev_add,ev_scale,ev]
  unfold q
  have ho : ev (omega p) u = (1+(ev (packets p).radius u)^2/4)^4 := by
    simp [omega,den,fourthP,chartDen,square,ev_mul,ev_add,ev_scale,ev];ring
  rw [ho]
  have hh : (1+(ev (packets p).radius u)^2/4) ≠ 0 := by positivity
  field_simp
  ring
lemma ev_beta (d : Fin 15) (p : Fin 42) (u : ℝ) : ev (beta d p) u = localBeta d p u := by
  simp [beta,localBeta,square,ev_mul,pow_two]
lemma ev_delta (d : Fin 15) (p : Fin 42) (u : ℝ) : ev (delta d p) u = localDelta d p u := by
  simp [delta,localDelta,square,ev_mul,pow_two]
lemma ev_price (d : Fin 15) (p : Fin 42) (j : Fin 4) (u : ℝ) :
    ev (price0 d p j) u = ((packets p).bill 0 u d).eval (corner j) := by
  rw [← corner_cast]
  simp [price0,Packet.bill,Cost.bill,Bill.eval,square,ev_add,ev_scale,ev_mul]
  ring
lemma ev_pay (d : Fin 15) (p : Fin 42) (j : Fin 4) (u : ℝ) :
    ev (pay d p j) u = ev (omega p) u*
      (m*localBeta d p u-((packets p).bill 0 u d).eval (corner j)+1/10^12*(ev (packets p).radius u)^2) := by
  simp only [pay,ev_mul,ev_add,ev_scale,ev_neg,ev_beta,ev_price,square]
  norm_num only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow]
  unfold m
  ring
lemma ev_ind (p : Fin 42) (j : Fin 4) (u : ℝ) :
    ev (ind p j) u = ev (omega p) u*Bounds.I j (segments p).j := by
  unfold ind Bounds.I
  rw [ev_scale]
  split_ifs <;> norm_num
lemma ev_yn (d : Fin 15) (p : Fin 42) (j : Fin 4) (u : ℝ) :
    ev (yn d p j) u = ev (omega p) u*localY d p u j := by
  simp only [yn,ev_add,ev_scale,ev_neg,ev_mul,ev_pnum,localY,localShift]
  unfold Bounds.I
  split_ifs <;> norm_num <;> ring
lemma ev_byn (d : Fin 15) (p : Fin 42) (j : Fin 4) (u : ℝ) :
    ev (byn d p j) u = ev (omega p) u*
      (-4*localY d p u j-∑ i, ((freeGram d).matrix i j:ℝ)*localY d p u i) := by
  simp only [byn,ev_add,ev_scale,ev_neg,ev_sum4,ev_yn,Rat.cast_neg,Rat.cast_ofNat,
    Fin.sum_univ_four]
  ring

lemma ev_cs (p : Fin 42) (u : ℝ) :
    ev (cnum p) u = ev (omega p) u*(localAtom 0 p u).c ∧
    ev (snum p) u = ev (omega p) u*(localAtom 0 p u).s := by
  have hd := (chartD_pos (localX p u)).ne'
  simp only [cnum,snum,Atom.c,Atom.s,Atom.co,Atom.si,localAtom]
  generalize hj : (segments p).j = j
  fin_cases j <;> norm_num [pturn,turn,ev_mul,ev_neg,ev_cosine,ev_signed,ev_cubic,ev_omega]
  all_goals constructor <;> field_simp <;> ring

noncomputable def value (n : ℕ) (d : Fin 15) (p r : Fin 42) (u v : ℝ) :=
  ∑ i ∈ range n, ev ((left d p).getD i []) u*ev ((right d r).getD i []) v

lemma cap_sum (d : Fin 15) (p r : Fin 42) (u v : ℝ) :
    value 15 d p r u v =
      (∑ j, ev (pay d p j) u*ev (ind r j) v)+
      (∑ j, ev (ind p j) u*ev (pay d r j) v)+
      ev (mul (delta d p) (omega p)) u*ev (qnum r) v+
      ev (qnum p) u*ev (mul (delta d r) (omega r)) v+
      ev (scale 4 (pnum p)) u*ev (pnum r) v+
      ∑ j, ev (byn d p j) u*ev (yn d r j) v := by
  simp only [value,sum_range_succ,left,right,List.getD_cons_zero,List.getD_cons_succ,
    Fin.sum_univ_four]
  ring

lemma cap_identity (d : Fin 15) (p r : Fin 42) (u v : ℝ) :
    value 15 d p r u v = ev (omega p) u*ev (omega r) v*localCap d p r u v := by
  rw [cap_sum]
  simp only [ev_pay,ev_ind,ev_mul,ev_delta,ev_qnum,ev_scale,ev_pnum,ev_byn,ev_yn]
  simp only [Rat.cast_ofNat]
  have sumInd (f : Fin 4 → ℝ) (j : Fin 4) : (∑ k, f k*Bounds.I k j)=f j := by
    simp [Bounds.I]
  have hs1 : (∑ j, (ev (omega p) u*
      (m*localBeta d p u-((packets p).bill 0 u d).eval (corner j)+1/10^12*(ev (packets p).radius u)^2))*
      (ev (omega r) v*Bounds.I j (segments r).j)) =
    ev (omega p) u*ev (omega r) v*
      (m*localBeta d p u-((packets p).bill 0 u d).eval (corner (segments r).j)+1/10^12*(ev (packets p).radius u)^2) := by
    simp_rw [mul_mul_mul_comm,← mul_sum]
    rw [sumInd]
  rw [hs1]
  have hs2 : (∑ j, (ev (omega p) u*Bounds.I j (segments p).j)*
      (ev (omega r) v*(m*localBeta d r v-((packets r).bill 0 v d).eval (corner j)+1/10^12*(ev (packets r).radius v)^2))) =
    ev (omega p) u*ev (omega r) v*
      (m*localBeta d r v-((packets r).bill 0 v d).eval (corner (segments p).j)+1/10^12*(ev (packets r).radius v)^2) := by
    generalize hj : (segments p).j = j
    fin_cases j <;> simp [Fin.sum_univ_four,Bounds.I] <;> ring
  rw [hs2]
  have hsum : (∑ j, (ev (omega p) u*
      (-4*localY d p u j-∑ i, ((freeGram d).matrix i j:ℝ)*localY d p u i))*
      (ev (omega r) v*localY d r v j)) =
    ev (omega p) u*ev (omega r) v*
      (-4*inn (localY d p u) (localY d r v)-Gram.form (freeGram d) (localY d p u) (localY d r v)) := by
    unfold inn Gram.form
    simp only [Fin.sum_univ_four]
    ring
  rw [hsum]
  unfold localCap localPay
  ring

lemma ev_norm (d : Fin 15) (p : Fin 42) (u : ℝ) :
    ev (norm d p) u = ∑ i, (localVector d p u i)^2 := by
  simp [norm,square,ev_add,ev_mul,localVector,Fin.sum_univ_two];ring

lemma opp_identity (p r : Fin 42) :
    (Bounds.I 2 (segments p).j*Bounds.I 0 (segments r).j+
     Bounds.I 3 (segments p).j*Bounds.I 1 (segments r).j+
     Bounds.I 0 (segments p).j*Bounds.I 2 (segments r).j+
     Bounds.I 1 (segments p).j*Bounds.I 3 (segments r).j) = localOpp p r := by
  unfold localOpp
  generalize (segments p).j = j
  generalize (segments r).j = k
  fin_cases j <;> fin_cases k <;> norm_num [Bounds.I,Bounds.opp,Fin.sub_def] <;> decide

lemma tail_identity (d : Fin 15) (p r : Fin 42) (u v : ℝ) :
    (∑ i ∈ range 18, ev ((left d p).getD (i+15) []) u*ev ((right d r).getD (i+15) []) v) =
      ev (omega p) u*ev (omega r) v*(-localKernel d p r u v-14/10000*localOpp p r) := by
  have c1 := (ev_cs p u).1
  have s1 := (ev_cs p u).2
  have c2 := (ev_cs r v).1
  have s2 := (ev_cs r v).2
  have opp := opp_identity p r
  simp only [sum_range_succ,left,right,List.getD_cons_zero,List.getD_cons_succ,Nat.reduceAdd]
  simp only [ev_mul,ev_scale,ev_neg,ev_beta,ev_ind]
  rw [c1,s1,c2,s2,ev_norm,ev_norm]
  norm_num only [Rat.cast_neg,Rat.cast_div,Rat.cast_ofNat,neg_mul]
  unfold localKernel localTorque localVector
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  have atom_c (d : Fin 15) (p : Fin 42) (u : ℝ) : (localAtom d p u).c=(localAtom 0 p u).c := rfl
  have atom_s (d : Fin 15) (p : Fin 42) (u : ℝ) : (localAtom d p u).s=(localAtom 0 p u).s := rfl
  simp only [atom_c,atom_s]
  change _ = _
  rw [← opp]
  ring

lemma linked_identity (d : Fin 15) (p r : Fin 42) (u v : ℝ) :
    value 33 d p r u v = ev (omega p) u*ev (omega r) v*
      (localCap d p r u v-localKernel d p r u v-14/10000*localOpp p r) := by
  have hsplit : value 33 d p r u v=value 15 d p r u v+
      ∑ i ∈ range 18, ev ((left d p).getD (i+15) []) u*ev ((right d r).getD (i+15) []) v := by
    exact sum_range_add _ 15 18
  rw [hsplit,cap_identity,tail_identity]
  ring

end
end Kuramoto.Near.Central.Certificate.Factor
