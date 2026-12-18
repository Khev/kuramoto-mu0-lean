from emit_heavy_controls import *
from emit_grams import qstr
out=Path('lean/Kuramoto/Middle/HeavyMomentData');out.mkdir(exist_ok=True)
def emit(idx):
 V,j,L,H,tree=list(heavy('H106'))[idx];theta=rat(tree[0]);M=moments(V,L,H,j,theta)
 _,scale=QM([[*x,h*h,1,f0(x,j)+theta*(x[0]-x[3])-theta**2/2] for x in V for h in (L,H)]).transpose().numer_denom()
 vs='['+','.join('['+','.join(qstr(x) for x in v)+']' for v in V)+']'
 tab=f'HeavyControls.H106C{idx}.table'
 s=f'import Kuramoto.Middle.HeavyMoments\n'+('import Kuramoto.Middle.HeavyGeometryCover\n' if L<rat('.0101') else '')+f'import Kuramoto.Middle.HeavyControls.H106C{idx}\n'
 s+=f'namespace Kuramoto.Middle.HeavyMomentData.H106D{idx}\nset_option maxHeartbeats 0\nset_option maxRecDepth 100000\n'
 s+=f'def data : HeavyMoments.Data := ⟨{vs},{j},{qstr(L)},{qstr(H)},{qstr(theta)},{scale}⟩\n'
 s+=f'theorem checked : HeavyMoments.check {tab} data = true := by decide +kernel\n'
 geom='coversGeometry' if L<rat('.0101') else 'geometry'
 s+=f'theorem geometry : HeavyMoments.{geom} data (HeavyMoments.boxes.getD {idx} ⟨0,0,[]⟩) = true := by decide +kernel\n'
 s+=f'theorem orientation : data.j = HeavyMoments.orientations.getD {idx} 0 := by decide +kernel\n'
 s+=f'end Kuramoto.Middle.HeavyMomentData.H106D{idx}\n'
 (out/f'H106D{idx}.lean').write_text(s)
if __name__=='__main__':
 for x in sys.argv[1:]:emit(int(x))
