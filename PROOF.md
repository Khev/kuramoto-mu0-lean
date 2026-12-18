# The proof on one page

This follows `Kuramoto.Mu0.upper_bound` (`Kuramoto/Mu0/Assembly.lean`), which is the skeleton of the whole proof. The Lean proof follows the decomposition of the *first* version of the paper (arXiv:2612.25900v1). Version 2 shortens the computer-checked steps, and those shortcuts are checked by the paper's ancillary programs, not here.

**0. Lower bound.** μ_c ≥ μ_0 is our earlier Lean theorem `Kuramoto.main_theorem` (`Kuramoto/Main.lean` and the files it imports, unchanged). What follows proves the upper bound: at connectivity μ_0, every local minimum is sync.

**1. Front end** (`Kuramoto/Mu0/`, `Kuramoto/P2/`, `Kuramoto/Far/`). Take a local minimum θ of a graph with connectivity at least μ_0, and let D_4 = 1 − |ρ_4|², where ρ_4 is the fourth order parameter.
- If D_4 = 0, θ is a square state. The cubic argument of the paper's Appendix B uses the local minimum and shows that θ is sync (`P2.sync_of_D4_zero`).
- If D_4 > 0, the front end keeps only what the rest of the proof uses: zero torque, a PSD Hessian and the degree bound. Together they form a finite macrostate `Far.St` with `DegreeGE s mu0`. Its phases are sorted into four ordered groups ("sheets") of width h, with D_4 = 16h² − 64h⁴ exactly (`Frontend.lean`, `Sheets.lean`).

**2. Three regions** (`Assembly.lean`). The width or D_4 falls into at least one closed piece:

| region | range | interface | proved in |
|---|---|---|---|
| near | 0 < h ≤ 0.0101 | `NearExclusion` | `Kuramoto.Near.near_exclusion` |
| middle | 0.0101 ≤ h ≤ 0.106 | `MiddleExclusion` | `Kuramoto.Middle.ReadyCAPS.middle_exclusion` |
| far | 0.17 ≤ D_4 ≤ 1 | `FarExclusion` | `Kuramoto.Mu0.LeanFar.Complete.far_exclusion` |

At h = 0.106, D_4 = 0.1717 > 0.17, so the pieces overlap. Each exclusion says that no macrostate in its piece exists.

**3. Near and middle** (`Kuramoto/Kernel/`, `Kuramoto/Near/`, `Kuramoto/Middle/`, `Kuramoto/Envelope/`). A certificate gives, for each sign pattern of the groups, multipliers that combine the stability conditions into a polynomial inequality in the width and the group masses. That inequality fails throughout a box of widths and masses. The soundness theorems are proved once, by hand, in Lean: Bernstein sign certificates with mandatory closed splits (`Kernel/SignCertificate.lean`), polarization over mass polytopes (`Kernel/Polarization.lean`), and the finite law of the macrostate (`Kernel/FiniteLaw.lean`). The near region uses the M1, U1 and E3 certificates. The middle region is a cover by the certificates H25, H106, CAPS, W6, W8, W11, W14, L31, L38, L50, L75, H31, H38 and M6, each over its own range of widths and masses (`ReadyCAPS.Remaining13` lists the last thirteen zones).

**4. Far** (`LeanFar/`, `HighFar/`, `LowFar/`). The far region is cut into 5 low bands (0.17 ≤ D_4 ≤ 0.3) and 12 high bands (0.3 ≤ D_4 ≤ 1), and these into 50 and 42 boxes. In each box, a moment relaxation turns the macrostate into a feasible point of a semidefinite program. `LeanFar.Relaxation.lift` proves this from the row families and the cap chains of the paper's Appendix E. An exact dual certificate (integer Gram factors and multipliers) then proves the program infeasible. `LeanFar.exclude_band` combines the two.

**5. How the certificates are checked.** Each certificate is stored as integer and rational data in a generated Lean module, together with a proof that a Boolean checker returns `true` on it. The checkers are written in Lean (`LeanBench/`, `Kuramoto/Kernel/`, `LeanFar/`), and each has a soundness theorem connecting `true` to a real inequality. The proofs of `checker data = true` are `decide +kernel`, `decide` or `rfl`. In each case the Lean kernel evaluates the checker; no `native_decide` and no compiled code is used. The data are split into about 119,000 modules so that each one is small enough to elaborate, and partial sums are merged in a tree (`GramMerge…`, `ScalarMerge…`, `Join`, `FinalSum`).

So the generators need not be trusted. A wrong certificate would fail to check, and a generated file is checked by the kernel like any other.

**6. Conclusion** (`Assembly.lean`, `Final.lean`). `Assembly.lean` fills the three interfaces with the region theorems. `Final.lean` states `upper_bound` with no remaining hypotheses and derives `critical_connectivity_eq : muC = mu0` from it and the lower bound. The empty structures `OpenMiddle` and `OpenFar` in `Assembly.lean` are left over from the assembly's conditional stage. They have no fields, and `Final.lean` passes `{}` for them.

**7. Part (b)** (`Kuramoto/Mu0/Flat.lean`, `Kuramoto/Mu0/PartB.lean`, `FinalB.lean`, `Kuramoto/P3/`). The near, middle and far exclusions use only zero torque, a PSD Hessian and the degree, never the local minimum. So they also exclude every flat equilibrium (equilibrium with PSD Hessian, `P3.IsFlat`) that is not a square state (`flat_exclusion`). Our earlier almost-global synchrony proof (`Kuramoto/P3/`, unchanged) shows that, given Łojasiewicz's inequality, this implies almost-global synchrony at every connectivity above 11/16 (`almostGlobalSync_of_flat_exclusion`). Here μ_0 > 0.6929 > 11/16.
