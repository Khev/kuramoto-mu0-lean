"""Untrusted proof-generator refactoring. Logical data and public types are unchanged.
Keeps intermediate values folded during elaboration; makes constructor casts explicit.
Every emitted proof still compiles and replays in the ordinary Lean kernel.
"""
import re
def fold_body(body,expected):
 body=body.replace('noncomputable def ','@[irreducible] noncomputable def ')
 body=re.sub(r'(theorem (\w+)identity \(v : Nat → ℝ\) : ev v \w+L = (\w+Value) v) :=\n  (check(?:Rows|Forms)_sound[^\n]+)',lambda m:m[1]+' := by\n  unfold '+m[3]+'\n  exact '+m[4],body)
 original=body
 body=re.sub(r'(theorem (\w+)identity \(v : Nat → ℝ\) : ev v \w+L = (\w+Value) v := by\n)',lambda m:m[1] if original[m.end():].startswith('  unfold ') else m[1]+'  unfold '+m[3]+'\n',body)
 for n in re.findall(r'@\[irreducible\] noncomputable def (\w+Value)',body):body=body.replace('simpa only ['+n+',','simpa only [')
 body='lemma explicit_int_cast (n : Nat) : ((Int.ofNat n : Int):ℝ) = (n:ℝ) :=\n  AddGroupWithOne.intCast_ofNat n\n'+body
 body=body.replace('Int.cast_ofNat,','explicit_int_cast,Int.cast_natCast,Nat.cast_ofNat,Nat.cast_zero,Nat.cast_one,Int.cast_ofNat,')
 if expected is None:return body
 assert expected<0
 body=body.replace('theorem compiledIdentity (v : Nat → ℝ)',f'theorem expectedNegativeCtor : ({expected}:Int) = Int.negSucc {-expected-1} := by decide +kernel\ntheorem compiledIdentity (v : Nat → ℝ)')
 body=body.replace('= compiledValue v := by\n  have h','= compiledValue v := by\n  rw [expectedNegativeCtor]\n  unfold compiledValue\n  have h').replace('simpa only [compiledValue,','simpa only [')
 return body
