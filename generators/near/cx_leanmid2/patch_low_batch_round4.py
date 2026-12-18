"""Reuse the near owner's exact vector helpers and batched numeric layout proof."""
def adapt_low_batch(s):
 needle=" (out/f'C{idx}Moments.lean').write_text(s+suffix)"
 helper=''' for ri,row in enumerate(W):
  tt=terms(row,j,H);pl,qc=extras(row,j,H)
  for field,values in [('plain',pl),('qcoeff',qc)]:
   s+=f'theorem {field}Matched{ri} : ∀ d : Fin 7,('+'('+vec(values)+' : Fin 7 → ℤ) d:ℚ)=∑ i : Fin '+str(len(tt))+',('+ '('+vec([wt*d['weight'] for _,wt,d in tt])+' : Fin '+str(len(tt))+' → ℤ) i:ℚ)*('+vec([qlist(d[field]) for _,_,d in tt])+' i d) := by decide +kernel\\n'
'''
 assert needle in s;s=s.replace(needle,helper+needle)
 a=s.index("    tt=terms(row,j,H);rn=f'row{ch}_{ri}';s+=f'noncomputable def layout")
 b=s.index('\n    for key,wt,d in tt:',a)
 s=s[:a]+'''    tt=terms(row,j,H);rn=f'row{ch}_{ri}';tv=vec([f'{rn}.affine.terms[{i}]' for i in range(len(tt))]);s+=f'def termsFn{ch}_{ri} : Fin {len(tt)} → SignedScalar.Term := '+tv+'\\n'
    s+=f'noncomputable def layout{ch}_{ri} : LowLayout.Layout recipe{ri} source{ch} {rn} where\\n  terms := termsFn{ch}_{ri}\\n  eq := rfl\\n  ids := rfl\\n  fits := by\\n    have hh : ∀ i,LowLayout.NumericFits recipe{ri} i source{ch} (termsFn{ch}_{ri} i) := by\\n      unfold recipe{ri}\\n      decide +kernel\\n    intro i\\n    apply LowLayout.TermFits.of_numeric ?_ (hh i)\\n    fin_cases i\\n'
'''.rstrip()+s[b:]
 old="     s+='    · exact LowLayout.TermFits.of_numeric (by exact '+mem+') (by decide +kernel)\\n'"
 assert old in s;s=s.replace(old,"     s+='    · exact '+mem+'\\n'")
 old="    for field in ['plain','qcoeff']:s+='  '+field+' := by intro d; fin_cases d <;> decide +kernel\\n'"
 assert old in s;s=s.replace(old,"    for field in ['plain','qcoeff']:s+='  '+field+' := '+field+'Matched'+str(ri)+'\\n'")
 s=s.replace(' O hd hp hb hz matched common blocks cover',' O hd hp hb (by norm_num at hz ⊢; exact hz) matched common blocks cover')
 return s
