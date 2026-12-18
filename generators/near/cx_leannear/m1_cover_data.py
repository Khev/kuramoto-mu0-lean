from m1_scalar import *
ps=fields[0]
s='import Kuramoto.Near.M1Cover\nimport Kuramoto.Near.M1Data\n'+head
s+='def segments : Fin 42 → Segment := !['+','.join('⟨'+','.join([str(t.j),'true' if t.z(1)<0 else 'false',qr(t.x(0)),qr(t.x(1))])+'⟩' for t in ps)+']\n'
chains={(j,sg):[i for i,t in enumerate(ps) if t.j==j and (t.z(1)<0)==sg] for j in range(4) for sg in (False,True)}
s+='def chains (j : Fin 4) (sg : Bool) : List (Fin 42) :=\n  (!['+','.join('!['+','.join('['+','.join(map(str,chains[j,sg]))+']' for sg in [False,True])+']' for j in range(4))+'] j) (if sg then 1 else (0:Fin 2))\n'
s+='theorem chains_checked (j : Fin 4) (sg : Bool) : chainCheck segments j sg 0 (chains j sg) = true := by\n  fin_cases j <;> cases sg <;> decide +kernel\n'
s+='theorem radius_match (p : Fin 42) : (packet p.val).radius = [(segments p).lo,(segments p).hi-(segments p).lo] := by\n  fin_cases p <;> decide +kernel\n'
s+='theorem choose_chart {V : Type} [Fintype V] {θ : V → ℝ} (O : Mu0.OrderedSheets θ) :\n    Nonempty (Selection segments (fun p => packet p.val) O) := selection chains chains_checked radius_match O\n'
(out/'M1CoverData.lean').write_text(s+end)
