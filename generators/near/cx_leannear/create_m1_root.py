from pathlib import Path
out=Path('lean/Kuramoto/Near')
s=''.join(f'import Kuramoto.Near.M1PairsAll{d}\n' for d in range(15))
s+='import Kuramoto.Near.Round3\nnamespace Kuramoto.Near.Central.Certificate\n'
s+='theorem pair_envelopes : PairEnvelopes := by\n  intro d p r u hu v hv\n  fin_cases d\n'+''.join(f'  · exact field_pairs{d} p r u v hu hv\n' for d in range(15))
s+='theorem fields : Fields packets := fields_of_pairEnvelopes pair_envelopes\n'
s+='theorem m1_strongTests : Central.StrongTests := strongTests fields\n'
s+='end Kuramoto.Near.Central.Certificate\nnamespace Kuramoto.Near\n'
s+='theorem near_of_angular (a : Ultra.Angular) : Mu0.NearExclusion := near_of_fields Central.Certificate.fields a\n'
s+='end Kuramoto.Near\n'
(out/'M1Complete.lean').write_text(s)
