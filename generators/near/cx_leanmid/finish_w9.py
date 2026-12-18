from pathlib import Path
import json
out=Path('lean/Kuramoto/Middle')
s='import Kuramoto.Middle.Star\n'+''.join(f'import Kuramoto.Middle.Root{i}\n' for i in [1,2,3])
s+='''/-! PROVED. W9 RAW mass stars only. Soft Y packets have different observables. -/
namespace Kuramoto.Middle
open Kuramoto.Near Mu0
'''
ks=[261530,261595,261705];ls=[309,390,470];hs=[390,470,560]
for i,(k,l,h) in enumerate(zip(ks,ls,hs),1):
 knots='[35,112,285,540,830]' if i==1 else '[75,250,510,830]'
 s+=f'''theorem W9_sx{i} : Slab ({l}/10000) ({h}/10000) ({k}/1000000) := by
  intro V _ _ s hd O hw hw' hm
  apply star (xs:={knots}) S{i}.verified (by decide +kernel) (by decide +kernel)
    (by norm_num [threshold]) (by norm_num) hd O
  · norm_num at hw ⊢; exact hw
  · norm_num at hw' ⊢; exact hw'
  · norm_num [threshold] at hm ⊢; exact hm

'''
s+='''theorem W9_raw {V : Type} [Fintype V] [Nonempty V] {s : Far.St V}
    (hd : DegreeGE s m) (O : OrderedSheets s.θ)
    (hl : 309/10000 ≤ O.sheets.width) (hh : O.sheets.width ≤ 56/1000) :
    ∃ i, 26153/100000 < O.X i := by
  by_contra! hm
  by_cases h1 : O.sheets.width ≤ 39/1000
  · exact W9_sx1 V s hd O hl (by linarith) (fun i => by linarith [hm i])
  by_cases h2 : O.sheets.width ≤ 47/1000
  · exact W9_sx2 V s hd O (by linarith) (by linarith) (fun i => by linarith [hm i])
  exact W9_sx3 V s hd O (by linarith) (by linarith) (fun i => by linarith [hm i])
end Kuramoto.Middle
'''
(out/'W9.lean').write_text(s)
