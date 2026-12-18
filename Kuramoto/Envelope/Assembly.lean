import Kuramoto.Envelope.Middle
import Kuramoto.Envelope.Jobs

/-! PROVED. Assembly of matched rows and all upper triangular sign checks. -/
namespace Kuramoto.Middle.Homogeneous
open Kuramoto.Near Near.Central.Certificate RPoly Kuramoto.Envelope

def CoeffOK (n : ℕ) (f : List P) (c : Bilinear.Factors) : Prop :=
  ∃ d : ℤ, ∀ i : Fin n, Bilinear.coeffCheck (f.getD i.val []) (c i.val) d = true

variable {n r k : ℕ} {p : Packet n r}
def atIndex (p : Packet n r) (hk : p.pieces.length = k) (i : Fin k) : Piece :=
  p.pieces.get (i.cast hk.symm)

theorem packetSigns_of_jobs (hc : checked p = true) (hk : p.pieces.length = k)
    {l b : Bank} {ts : List Job}
    (hl : ∀ i : Fin k, CoeffOK (Dense.total n r) (Dense.left p (atIndex p hk i)) (l i))
    (hb : ∀ i : Fin k, CoeffOK (Dense.total n r) (Dense.right p (atIndex p hk i)) (b i))
    (hs : Accepted (Dense.count r) (Dense.total n r) l b ts)
    (hm : ts.map Job.key = indices k) : PacketSigns p := by
  subst k
  refine ⟨hc,fun i j hij => ?_⟩
  obtain ⟨d,hd⟩ := hl i
  obtain ⟨e,he⟩ := hb j
  obtain ⟨hf,hg⟩ := hs.at_pair hm i j hij
  exact Dense.pairSigns_of_matched p _ _
    ⟨d,l i,hd⟩ ⟨e,b j,he⟩ hf hg
end Kuramoto.Middle.Homogeneous
