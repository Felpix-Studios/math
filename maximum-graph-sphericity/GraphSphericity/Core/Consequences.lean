import GraphSphericity.Core.Maximum

/-! # Small orders, equal parts and the comparison with the distance-order bound -/

namespace GS.Core
open EndStatement

theorem small_orders :
    [2,3,4,5,6,7,8].map bound = [1,1,2,3,4,4,5] := by decide

theorem below_order_bound {N : ℕ} (hn : 7 ≤ N) (G : SimpleGraph (Fin N)) :
    sphericity G < N - 2 :=
  (sphericity_le (strict_fin G)).trans_lt (by unfold bound; omega)

/-- The balanced equal-part formula, also at n = 1. -/
theorem equal_parts {n : ℕ} (hn : 1 ≤ n) :
    sphericity (biclique n n) = (3*n+1)/2 - 1 := by
  have h := balanced (2*n) (by omega)
  rw [show 2*n/2 = n by omega,show (2*n+1)/2 = n by omega] at h
  rw [h]
  unfold bound
  omega

end GS.Core
