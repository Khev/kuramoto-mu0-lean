import Kuramoto.Main

/-! PROVED: exact algebraic threshold and certificate floors. -/
namespace Kuramoto.Mu0

lemma half_lt_mu0 : (1 / 2 : ℝ) < mu0 := by linarith [mu0_bounds.1]
lemma mu0_lt_one : mu0 < 1 := by linarith [mu0_bounds.2]

/-- The near/middle floor is a rational lower bound, not the theorem threshold. -/
lemma packet_floor_lt_mu0 : (6929077063695863 / 10^16 : ℝ) < mu0 := by
  have hq := root_gt_of_neg qStar_spec.1.1 qStar_spec.2
    (a := (7 * (6929077063695863 / 10^16) - 4) / (2 - (6929077063695863 / 10^16)))
    (by norm_num [qPoly]) (by norm_num)
  unfold mu0
  rw [lt_div_iff₀ (by linarith [qStar_spec.1.1])]
  norm_num at hq ⊢
  linarith

lemma far_floor_lt_mu0 : (6929 / 10000 : ℝ) < mu0 := by linarith [mu0_bounds.1]

/-- Paper 1's polynomial is exactly the octic in PROOF_MAP §1. -/
lemma qStar_octic :
    9*qStar^8+72*qStar^7+288*qStar^6+448*qStar^5+470*qStar^4+
      88*qStar^3-208*qStar^2-128*qStar-15 = 0 := qStar_spec.2

/-- The positive root is unique even without the auxiliary upper bound q<1. -/
lemma qStar_unique_positive {q : ℝ} (hq : 0 < q) (hp : qPoly q = 0) : q = qStar := by
  rcases lt_trichotomy q qStar with h | h | h
  · have he := qPoly_mul_sq_lt hq h
    rw [hp, qStar_spec.2] at he
    linarith
  · exact h
  · have he := qPoly_mul_sq_lt qStar_spec.1.1 h
    rw [hp, qStar_spec.2] at he
    linarith

end Kuramoto.Mu0
