from pathlib import Path
root=Path('lean/Kuramoto/Middle')
s='''import Kuramoto.Middle.PrismPacket
/-! Reuse the signed sampler and affine-price interfaces on arbitrary prisms. -/
namespace Kuramoto.Middle.PrismAssembly
open Kuramoto.Near Mu0 Finset SignedScalar
structure Rectangle where
  rlo : ℚ
  rhi : ℚ
  hlo : ℚ
  hhi : ℚ
  rlt : rlo < rhi
  hnonneg : 0 ≤ hlo
  hlt : hlo < hhi

def Rectangle.radius (D : Rectangle) (r : Bool) : ℚ := if r then D.rhi else D.rlo
def Rectangle.width (D : Rectangle) (e : Bool) : ℚ := if e then D.hhi else D.hlo

def checkMoments (D : Rectangle) (ms : Bool → Bool → Fin 3 → Moment) (T : PrismGeometry.Triangle) : Bool :=
  [false,true].all fun r => [false,true].all fun e =>
    ([0,1,2] : List (Fin 3)).all fun i =>
      decide (0 < (ms r e i).one) &&
      ([0,1,2,3] : List (Fin 4)).all (fun j => decide
        (((ms r e i).x j:ℚ)/(ms r e i).one=1/4+D.radius r*T i j)) &&
      decide (((ms r e i).z:ℚ)/(ms r e i).one=(D.width e)^2)
noncomputable section
'''
m=(root/'W11MomentMatch.lean').read_text();m=m[m.index('theorem sound'):m.index('\nend\ntheorem matched0')]
m=m.replace('theorem sound {ms','theorem moments_sound {D : Rectangle} {ms').replace('{T : Triangle}','{T : PrismGeometry.Triangle}').replace('check ms T','checkMoments D ms T').replace('radius r','D.radius r').replace('width e','D.width e')
s+=m+'\n'
a=(root/'PrismAssembly.lean').read_text();a=a[a.index('lemma endpoint_pair'):a.index('\nlemma polar_impossible')]
a=a.replace('lemma endpoint_pair (T','lemma endpoint_pair_rect (D : Rectangle) (T').replace('lemma slab_pair (T','lemma slab_pair_rect (D : Rectangle) (T')
a=a.replace('W11MomentMatch.check ms T','checkMoments D ms T').replace('W11MomentMatch.sound','moments_sound').replace('W11MomentMatch.radius r','D.radius r').replace('W11MomentMatch.width e','D.width e')
a=a.replace('(2341/200000:ℝ)', '(D.rlo:ℝ)').replace('(1189/100000:ℝ)', '(D.rhi:ℝ)').replace(' (1189/100000)', ' (D.rhi:ℝ)').replace('(47/1000:ℝ)', '(D.hlo:ℝ)').replace('(7/125:ℝ)', '(D.hhi:ℝ)')
a=a.replace('(by norm_num : (D.rlo:ℝ)<1189/100000)', '(by exact_mod_cast D.rlt)')
a=a.replace('(by norm_num : (D.hlo:ℝ)^2<(D.hhi:ℝ)^2)', '''(by
      have h0 : (0:ℝ) ≤ D.hlo := by exact_mod_cast D.hnonneg
      have h1 : (D.hlo:ℝ) < D.hhi := by exact_mod_cast D.hlt
      nlinarith)''')
a=a.replace('norm_num [W11MomentMatch.width] at p','simp [Rectangle.width] at p').replace('norm_num [W11MomentMatch.radius] at p','simp [Rectangle.radius] at p')
s+=a+'\n'
p=(root/'PrismPacket.lean').read_text();p=p[p.index('variable {V : Type}'):p.rindex('\nend\nend Kuramoto')]
p=p.replace('theorem packet_exclude (R','theorem packet_exclude_rect (D : Rectangle) (R').replace('W11MomentMatch.check ms T','checkMoments D ms T')
p=p.replace('(2341/200000:ℝ)', '(D.rlo:ℝ)').replace('(1189/100000)', '(D.rhi:ℝ)').replace('(47/1000:ℝ)', '(D.hlo:ℝ)').replace('(7/125:ℝ)', '(D.hhi:ℝ)')
p=p.replace('exact slab_pair T','exact slab_pair_rect D T').replace('(endpoint_pair T','(endpoint_pair_rect D T')
s+=p+'\nend\nend Kuramoto.Middle.PrismAssembly\n'
(root/'PrismRectangle.lean').write_text(s)
