import sys,json
sys.dont_write_bytecode=True
from pathlib import Path
from scalar_inventory import *
index=json.loads(Path('signed-index.json').read_text())
s='''import Kuramoto.Middle.SignedW11
import Kuramoto.Middle.SignedTransport
namespace Kuramoto.Middle.W11Catalogue
open Kuramoto.Near Mu0
structure Base where
  patches : List Patch
  knots : List ℤ
  checked : BaseVerified patches
  posCover : spans patches 1 0 knots = true
  negCover : spans patches (-1) 0 knots = true
'''
for d in index:
 i=d['index'];p=signed(d['key'],d['name']);ks=[int(k*1000) for k in p.K[1:]]
 s+=f'def base{i} : Base := ⟨SignedBases.B{i}.xs0,{ks},SignedBases.B{i}.verified,SignedBases.B{i}.posCover,SignedBases.B{i}.negCover⟩\n'
s+='def bases : Fin 27 → Base := !['+','.join(f'base{i}' for i in range(27))+']\n'
s+='''noncomputable section
theorem fields (b : Fin 27) :
    ∃ f : SignedTransport.Field, SignedTransport.Good f ∧
      ∀ i x, ∃ p ∈ (bases b).patches, ∃ u ∈ UnitI, f i x = p.pt u :=
  SignedTransport.field (bases b).checked (bases b).posCover (bases b).negCover

theorem all_rows {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
    (hd : DegreeGE s m) (O : OrderedSheets s.θ) :
    ∃ f : Fin 27 → SignedTransport.Field, (∀ b, SignedTransport.Good (f b)) ∧
      ∀ b t r, avg (fun u => (∑ j,
        (SignedTransport.obs (f b) O t r u).r.a (axes t r j)*O.X j)-
        (SignedTransport.obs (f b) O t r u).r.d*O.sheets.z)≤0 := by
  choose f hf hg using fields
  exact ⟨f,hf,fun b t r => SignedTransport.safe (hf b) hd O t r⟩
end
end Kuramoto.Middle.W11Catalogue
'''
Path('lean/Kuramoto/Middle/W11Catalogue.lean').write_text(s)
