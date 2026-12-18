# What the Lean theorems say

Theorem numbers refer to the paper *The critical connectivity of Kuramoto networks is 0.6929077…* (arXiv:2612.25900, version 2). Unless a namespace is given, names are in `Kuramoto`.

## The two theorems

| Lean | says | paper |
|---|---|---|
| `Kuramoto.Final.critical_connectivity_eq` | `muC = mu0` | Theorem 1(a), combined with the lower bound μ_c ≥ μ_0 of Ref. 13 |
| `Kuramoto.FinalB.almost_global_sync` | if `G` has connectivity at least `mu0` and satisfies Łojasiewicz's inequality (a named hypothesis), then almost every initial condition of the Kuramoto flow on `G` converges to a synchronous equilibrium | Theorem 1(b) |

Both theorems depend only on the three standard axioms `propext`, `Classical.choice`, `Quot.sound`. Neither proof uses `sorry`, `native_decide` or an `axiom` declaration.

Lean's output for them, copied verbatim from the build logs:

```
theorem Kuramoto.Final.critical_connectivity_eq : Kuramoto.muC = Kuramoto.mu0 :=
Kuramoto.Mu0.critical_connectivity_eq Kuramoto.Final.near Kuramoto.Final.middle Kuramoto.Final.far
'Kuramoto.Final.critical_connectivity_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```
@almost_global_sync : ∀ {V : Type} [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj],
  P3.Lojasiewicz1963 G → ConnectivityGE G mu0 → P3.AlmostGlobalSync G (P3.flow G)
'Kuramoto.FinalB.almost_global_sync' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The first block is the `#print` and `#print axioms` output of `Final.lean`. The second is the `#check` and `#print axioms` output of `FinalB.lean`. `lake env lean Axioms.lean` prints both again (see [BUILD.md](BUILD.md)).

`Kuramoto.Final` also proves the finite form of part (a), the statement that `critical_connectivity_eq` is derived from:

```
theorem Kuramoto.Final.upper_bound : ∀ {V : Type} [inst : Fintype V] (G : SimpleGraph V) [inst_1 : DecidableRel G.Adj],
  2 ≤ Fintype.card V →
    Kuramoto.ConnectivityGE G Kuramoto.mu0 → ∀ (θ : V → ℝ), IsLocalMin (Kuramoto.potential G) θ → Kuramoto.IsSync θ
```

In words: on every finite simple graph with at least two vertices and connectivity at least μ_0, every local minimum of the potential is synchronous. This is Theorem 1(a) of the paper. Together with the lower bound of our earlier paper (Ref. 13), it gives `critical_connectivity_eq`.

## Definitions used by part (a)

To trust `critical_connectivity_eq` you need to read only `Kuramoto/Defs.lean` (52 lines) and the definitions of `qPoly` (`Kuramoto/Algebra.lean`), `qStar` and `mu0` (`Kuramoto/Main.lean`). These are the definitions of our earlier Lean proof of μ_c ≥ μ_0; the files are identical to that proof's, apart from one comment line in `Defs.lean`. Lean checks everything else.

| Lean | in words | paper |
|---|---|---|
| `potential G θ` | half the sum, over ordered pairs of adjacent vertices u, v, of 1 − cos(θ_u − θ_v) | Eq. (2) |
| `IsSync θ` | every phase difference is a multiple of 2π | synchrony |
| `ConnectivityGE G μ` | μ(n − 1) ≤ minimum degree | connectivity δ/(n − 1) is at least μ |
| `ForcesSync μ` | on every finite simple graph with connectivity at least μ, every local minimum of `potential` is sync | |
| `muC` | the infimum of the μ with `ForcesSync μ` | μ_c |
| `qPoly q` | 9q⁸ + 72q⁷ + 288q⁶ + 448q⁵ + 470q⁴ + 88q³ − 208q² − 128q − 15 | Eq. (4) |
| `qStar` | the root of `qPoly` in (0, 1); `existsUnique_qStar` proves there is exactly one | q\* |
| `mu0` | (4 + 2·`qStar`)/(7 + `qStar`) | μ_0, Eq. (3) |

"Stable" means a local minimum of the potential (Mathlib's `IsLocalMin`), as in the paper. `Defs.lean` also defines `field`, `hessForm` and `IsStrictlyStable`, which the lower bound uses. The statement of `critical_connectivity_eq` does not mention them.

## Definitions used by part (b)

These are in `Kuramoto/P3/Defs.lean` and `Kuramoto/P3/Flow.lean`, namespace `Kuramoto.P3`. The 66 `Kuramoto/P3` files are copied unchanged from our Lean proof of almost-global synchrony at 0.717 (Ref. 3 of the paper).

| Lean | in words |
|---|---|
| `field G θ u` (`Kuramoto/Defs.lean`) | sum over neighbors v of u of sin(θ_v − θ_u): the right side of the Kuramoto equation |
| `flow G θ t` | the solution at time t of θ̇ = `field G θ` with θ(0) = θ. It is built in `BoundedFlow.lean`. `flow_zero` and `flow_hasDerivAt` prove that it starts at θ and solves the equation for all real t; `flow_unique` proves that it is the only solution |
| `IsEquilibrium G p` | `field G p u = 0` for every vertex u |
| `AlmostGlobalSync G Φ` | for Lebesgue-almost every θ in ℝⁿ there is a synchronous equilibrium p with Φ θ t → p as t → ∞ |
| `Lojasiewicz1963 G` | Łojasiewicz's gradient inequality for the potential of `G`: near every equilibrium p there are r, c > 0 and 0 < α < 1 with c·\|V(θ) − V(p)\|^α ≤ \|field G θ\| (Euclidean norm) whenever dist(θ, p) < r |

`Lojasiewicz1963` is a hypothesis of the theorem, not an axiom. It is a classical theorem (Łojasiewicz, 1963) about real-analytic functions, which Mathlib does not yet contain. The potential is a trigonometric polynomial, so the hypothesis holds for every graph; the Lean theorem asks the user to supply it.

## Points where a formal statement can quietly go wrong

- **Phases are real numbers, not points on a circle.** Local minima are the same either way, and "sync" is taken modulo 2π. The paper takes initial conditions in [0, 2π)ⁿ; Lean takes them in ℝⁿ with Lebesgue measure. The flow commutes with shifts by 2π, so the two statements are equivalent.
- **Lean gives the infimum of an empty or unbounded set the value 0.** Neither happens here: `critical_connectivity_eq` proves that `mu0` itself forces sync, and every μ that forces sync is at least `mu0` (`Kuramoto.Mu0.critical_connectivity_eq`, by Paper 1's construction).
- **Graphs with 0 or 1 vertices.** Every state on them is sync, so they do not affect `muC` (`Kuramoto.Mu0.forcesSync`).
- **"Stable" means local minimum**, not "Hessian has no negative eigenvalue", which is weaker. Part (a) is stated for local minima. Part (b) needs more: `Kuramoto.Mu0.Flat.lean` proves that every nonsynchronous equilibrium with a PSD Hessian (`P3.IsFlat`) at connectivity μ_0 is a square state (D_4 = 0), reusing the same region exclusions.
- **The region exclusions are theorems, not hypotheses.** `Kuramoto.Mu0.critical_connectivity_eq` takes `NearExclusion`, `MiddleExclusion` and `FarExclusion` as arguments. `Final.lean` supplies them as the theorems `Final.near`, `Final.middle` and `Final.far`, so the final theorem has no hypotheses. `#print axioms` confirms this.
- **Rational floors.** The middle and far exclusions are proved at the rational degree floors 0.6929077063695863 and 0.6929, which lie below μ_0 (`packet_floor_lt_mu0`, `far_floor_lt_mu0`). A larger μ only strengthens the hypothesis, so this costs nothing.
- **Vertices can be any finite type**, not only {1, …, n}.

## Not formalized

- Łojasiewicz's inequality itself (see above).
- The paper's remarks, its numerical observations and its version-2 shortcuts. The Lean proof follows the decomposition of the first version of the paper; the shorter route of version 2 is checked by the paper's ancillary Python programs.
