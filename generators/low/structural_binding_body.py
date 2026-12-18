"""CERTIFIED untrusted formatter for the kernel-proved structural binding lemma."""

def binding_body(prefix, n):
    us = '[' + ','.join(f'{prefix}U{i}' for i in range(n)) + ']'
    hs = '[' + ','.join(f'{prefix}H{i}' for i in range(n)) + ']'
    return f'''theorem {prefix}binding : {prefix}Rows = groupRows {prefix}Kernel {prefix}Features := by
  let us : List (List Int) := {us}
  let hs : List (List Lin) := {hs}
  have checked : ((List.range us.length).all fun i =>
      decide ((hs.getD i []).length = us.length-i)) = true := by decide +kernel
  change LeanFar.FastBinding.rows us hs =
    groupRows (LeanFar.FastBinding.triangle 0 hs) (LeanFar.FastBinding.indexed 0 us)
  symm
  exact LeanFar.FastBinding.binding 0 us hs (by decide +kernel) (fun i hi =>
    of_decide_eq_true (List.all_eq_true.mp checked i (List.mem_range.mpr hi)))
'''
