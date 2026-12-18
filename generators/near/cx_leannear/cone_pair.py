from pathlib import Path
out=Path('lean/Kuramoto/Near')
s=(out/'Pair.lean').read_text().split('omit hl hr')[0]
s=s.replace('import Kuramoto.Near.Realize','import Kuramoto.Near.ConeReal').replace('namespace Kuramoto.Near','namespace Kuramoto.Near.Cone')
s=s.replace('LiftRep w x y n e','LiftRep w x y 1 e').replace('LiftRep w x y e n','LiftRep w x y 1 n')
s=s.replace('Hom w x y 16 16','Hom w x y 36 18').replace('hl.r.', 'hl.').replace('hr.r.','hr.')
s=s.replace('hr.p)', 'hr.pm)').replace('hr.q)', 'hr.qm)')
s=s.replace('((h1.add h2).mul hl.a).mul hr.a.squared','(h1.add h2).mul hr.amp.squared')
s=s.replace('(k:=16) (j:=16) (by unfold quad dbl; omega) (by unfold quad dbl; omega)','(k:=36) (j:=18) rfl (by simp only [deg,quad,dbl]; omega)')
s=s.replace('LiftRep w x y 0 1','LiftRep w x y 1 1')
s=s.replace('.mul hl.a)', '.mul hl.amp)').replace('.mul hr.a)', '.mul hr.amp)').replace('.mul hr.a.squared','.mul hr.amp.squared').replace('.mul hl.a.squared','.mul hl.amp.squared')
s=s.replace('(((hl.t.mul hr.amp).sub (hr.t.mul hl.amp)).mul hl.amp).mul hr.a','(hl.t.mul hr.amp.squared).sub (hr.t.mul hl.amp.squared)')
s=s.replace('(((hl.b.mul hr.amp).add (hr.b.mul hl.amp)).mul hl.amp).mul hr.a','(hl.b.mul hr.amp.squared).add (hr.b.mul hl.amp.squared)')
s+='''
omit hl hr
def radial (k : ℤ) (x : ℝ) := k*x/1000
def tangent (y : ℝ) := 2*y-1

theorem tri_sound {p q : Chart} {t : Tree} {k : ℤ} (hp : 0 < p.d) (hq : 0 < q.d)
    (h : tested w k p q t = true) :
    ∀ x ∈ UnitI, ∀ y ∈ UnitI, PairGood (p.pt (radial k x)) (q.pt (radial k x*tangent y)) := by
  apply test_sound (P:=fun x y => PairGood (p.pt (radial k x)) (q.pt (radial k x*tangent y))) h
  intro a b ha hb he x hx y hy
  have hx' := xAxis w x y ha
  have hy' := yAxis w x y hb
  have hu := (hx'.u.scale k).changeVal (b:=((a.d:ℝ)*1000)*radial k (a.atPt x)) (by unfold radial;ring)
  have hw := (hx'.a.scale 1000).changeVal (b:=((a.d:ℝ)*1000)) (by push_cast; rfl)
  have hz := ((hy'.u.scale 2).sub hy'.a).changeVal (b:=(b.d:ℝ)*tangent (b.atPt y)) (by unfold tangent;push_cast;ring)
  have hf := realize hu hw p hp
  have hg := realize ((hu.mul hz).changeVal (b:=((a.d:ℝ)*1000*b.d)*(radial k (a.atPt x)*tangent (b.atPt y))) (by ring))
    (hw.mul hy'.a) q hq
  have hm := majorRep hf hg
  have hc := costRep hf hg
  simp only [check,Bool.and_eq_true] at he
  have h1 := hm.sound (by decide) (by decide : slot 36 18 < 703) hx hy he.1
  have h2 := (hm.sub hc).sound (by decide) (by decide : slot 36 18 < 703) hx hy he.2
  have hH (r t : ℝ) (hr : 0 < r) : 0 < Cone.H r t := mul_pos (by positivity) (Mu0.chartD_pos _)
  have hs := scl_pos (A:=Cone.A ((a.d:ℝ)*1000) p) (B:=Cone.A ((a.d:ℝ)*1000*b.d) q)
    (by unfold Cone.A; positivity) (by unfold Cone.A; positivity)
    (hH _ (radial k (a.atPt x)) (by positivity : 0 < (a.d:ℝ)*1000))
    (hH _ (radial k (a.atPt x)*tangent (b.atPt y)) (by positivity : 0 < (a.d:ℝ)*1000*b.d))
  exact ⟨nonneg_of_mul_nonneg_right h1 hs,le_of_mul_le_mul_left (sub_nonneg.mp h2) hs⟩
end
end Kuramoto.Near.Cone
'''
(out/'ConePair.lean').write_text(s)
