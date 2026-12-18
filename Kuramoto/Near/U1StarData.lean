import Kuramoto.Near.U1StarD
import Kuramoto.Near.U1StarGeometry
namespace Kuramoto.Near.Ultra.Star
noncomputable section
set_option maxHeartbeats 2000000

def yD : ℝ := 24717/25000
def zD : ℝ := 86151/100000
def da (a : ℝ) := dDa a yD zD
def db (a : ℝ) := dDb a yD zD
def dj (a : ℝ) := dDj a yD zD
def dn (a : ℝ) := dDn a yD zD

lemma central_q_small {a : ℝ} (ha : 12/25 ≤ a ∧ a ≤ 13/25) :
    17/250 ≤ cap*(a*(ratio^2-(101/1000)^2)-1)/(1+(101/1000)^2) ∧
    2*ratio*a*(1-1/(1+(101/1000)^2)) ≤ (1-a)*(1+1/(1+(101/1000)^2))^2 := by
  dsimp [cap,ratio,floor]
  constructor <;> norm_num <;> nlinarith only [ha.1,ha.2]

lemma central_q_large {a : ℝ} (ha : 12/25 ≤ a ∧ a ≤ 13/25) :
    1/125 ≤ cap*(a*(ratio^2-(1/2)^2)-1)/(1+(1/2)^2) ∧
    2*ratio*a*(1-1/(1+(1/2)^2)) ≤ (1-a)*(1+1/(1+(1/2)^2))^2 := by
  dsimp [cap,ratio,floor]
  constructor <;> norm_num <;> nlinarith only [ha.1,ha.2]

lemma central_d {a r : ℝ} (ha : 12/25 ≤ a ∧ a ≤ 13/25) (hr : 1/2 ≤ r ∧ r ≤ 1) :
    dPoly (da a) (db a) (dj a) (dn a) 0 (1/125) r ≤ 0 ∧
    dPoly (da a) (db a) (dj a) (dn a) cap (1/125) r ≤ 0 := by
  constructor
  · apply quadratic_le (l:=1/2) (h:=1) hr.1 hr.2 (by norm_num)
    all_goals dsimp only [ dU,dV,dW,da,db,dj,dn,dDa,dDb,dDj,dDn,yD,zD,cap,floor]
    all_goals nlinarith only [ha.1,ha.2]
  · apply quadratic_le (l:=1/2) (h:=1) hr.1 hr.2 (by norm_num)
    all_goals dsimp only [ dU,dV,dW,da,db,dj,dn,dDa,dDb,dDj,dDn,yD,zD,cap,floor]
    all_goals nlinarith only [ha.1,ha.2]

lemma central_d_distances {a : ℝ} (ha : 12/25 ≤ a ∧ a ≤ 13/25) :
    0 ≤ da a ∧ 0 ≤ db a ∧ 0 ≤ dj a ∧ 0 ≤ dn a ∧
    da a ≤ 9 ∧ db a ≤ 9 ∧ dj a ≤ 9 ∧ dn a ≤ 9 ∧
    (1-a)*yD^2+a*zD^2 ≤ 4 := by
  have h0 : 0 ≤ a := by linarith only [ha.1]
  have h1 : 0 ≤ 1-a := by linarith only [ha.2]
  have hn : 0 ≤ da a ∧ 0 ≤ db a ∧ 0 ≤ dj a ∧ 0 ≤ dn a := by
    unfold da db dj dn dDa dDb dDj dDn
    exact ⟨by positivity,by positivity,by positivity,by positivity⟩
  refine ⟨hn.1,hn.2.1,hn.2.2.1,hn.2.2.2,?_,?_,?_,?_,?_⟩
  all_goals dsimp only [ da,db,dj,dn,dDa,dDb,dDj,dDn,yD,zD]
  all_goals nlinarith only [ha.1,ha.2]

/-- The concrete D proposal from the rational checker works for every central dipole weight. -/
theorem central_d_reference {a s d X Y : ℝ}
    (ha : 12/25 ≤ a ∧ a ≤ 13/25) (hs : 0 ≤ s) (hd : 0 < d)
    (hu : s^2+d^2=1) (hr : 1/2 ≤ s/d ∧ s/d ≤ 1)
    (hX : X ≤ cap) (hY : 0 ≤ Y) (hY' : Y ≤ cap) :
    0 ≤ dOwn (da a) (db a) (dj a) s d ∧
    dOpp (da a) (db a) s d=0 ∧ dFar (da a) (db a) s d=0 ∧
    X*max (dOwn (da a) (db a) (dj a) s d) 0+
      Y*max (dNear (da a) (db a) (dn a) s d) 0-
      mu0*dBeta (da a) (db a) s d ≤ -(1/125)*s^2 := by
  obtain ⟨hda,hdb,hdj,_⟩ := central_d_distances ha
  obtain ⟨h0,h1⟩ := central_d ha hr
  exact d_reference hda hdb hdj hs hd hu ((div_le_one hd).mp hr.2)
    hX hY hY' (by norm_num) h0 h1
end
end Kuramoto.Near.Ultra.Star
