import Assembly
namespace Kuramoto.Final
theorem near : Mu0.NearExclusion := Assembled.near
theorem middle : Mu0.MiddleExclusion := Assembled.middle {}
theorem far : Mu0.FarExclusion := Assembled.far {}
theorem upper_bound {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hG : ConnectivityGE G mu0) (θ : V → ℝ) (hθ : IsLocalMin (potential G) θ) :
    IsSync θ := Mu0.upper_bound near middle far G hn hG θ hθ
theorem upper_bound_mod_rotation {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V)
    (hG : ConnectivityGE G mu0) (θ : V → ℝ) (a : V)
    (hθ : Mu0.LocalMinModRotation G θ a) : IsSync θ :=
  Mu0.upper_bound_mod_rotation near middle far G hn hG θ a hθ
theorem critical_connectivity_eq : muC = mu0 := Mu0.critical_connectivity_eq near middle far
end Kuramoto.Final
