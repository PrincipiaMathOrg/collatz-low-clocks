import Collatz.Community.Ledger.Row314Exact30InteriorBuyer
import Collatz.Community.Ledger.Row314Exact30RegisteredPages
import Collatz.Community.Ledger.Row314Shared54Carry000
import Collatz.Community.Ledger.Row314Shared54Floor000

namespace CollatzConjecture.Row314Exact30TernaryParent
open Row314Common13TicketData (Entry)
open Row314Common13WalletAffine (Ray Registered val)
open Row314Exact30RegisteredPages (valid verified pair)
open Row314Exact30SignedPortfolio (Verified)
open Row314Exact30OriginalClient (source buyer)
open Row314Exact30InteriorBuyer (at_buyer markedIndex)
open Row314RunOneSourceOriginalClient (Witness)
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

private def w0 : Ray := ⟨24487570,21233664,2^30⟩
private theorem registered0 : Registered w0 := by
  intro t
  simpa only [w0, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry3 t

private def w1 : Ray := ⟨17409682,21233664,2^30⟩
private theorem registered1 : Registered w1 := by
  intro t
  simpa only [w1, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry6 t

private def w2 : Ray := ⟨82683784594,28991029248,2^30⟩
private theorem registered2 : Registered w2 := by
  intro t
  simpa only [w2, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.carry7 t

private def w3 : Ray := ⟨11485200178,19327352832,1⟩
private theorem registered3 : Registered w3 := by
  intro t
  simpa only [w3, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet2 t

private def w4 : Ray := ⟨372019762,1207959552,1⟩
private theorem registered4 : Registered w4 := by
  intro t
  simpa only [w4, val, Nat.one_mul] using CollatzConjecture.Row314Shared54Coupons.wallet7 t

private def e0 : Entry := ⟨14686, 59049, 0, 1, 2, 34051874373548108524072604167570, 136906264824648775361643946180608, 1073741824, false, 42, 102, 2, 0⟩
private theorem vetted0 : Verified e0 :=
  verified registered2 (by decide +kernel : valid w2 e0 = true)

private def e1 : Entry := ⟨14686, 59049, 0, 1, 1, 199522701407508448382289553042, 802185145456926418134632497152, 1073741824, false, 42, 93, 0, 0⟩
private theorem vetted1 : Verified e1 :=
  verified registered0 (by decide +kernel : valid w0 e1 = true)

private def e2 : Entry := ⟨34369, 59049, 0, 1, 2, 55705457380916368578852105171370131250, 95704415696513942849074108340184809472, 1, false, 42, 123, 2, 0⟩
private theorem vetted2 : Verified e2 :=
  verified registered3 (by decide +kernel : valid w3 e2 = true)

private def e3 : Entry := ⟨34369, 59049, 0, 1, 1, 466917749893150587760500385426, 802185145456926418134632497152, 1073741824, false, 42, 93, 0, 0⟩
private theorem vetted3 : Verified e3 :=
  verified registered1 (by decide +kernel : valid w1 e3 = true)

private def e4 : Entry := ⟨54052, 59049, 0, 1, 3, 171107283749520213922875177349976626, 186922686907253794627097867851923456, 1, false, 42, 114, 1, 0⟩
private theorem vetted4 : Verified e4 :=
  verified registered4 (by decide +kernel : valid w4 e4 = true)

private theorem child0 (k : Nat) : Witness (source (14686+59049*k)) :=
  pair vetted0 vetted1 ⟨0,1,by decide,by decide⟩ ⟨0,1,by decide,by decide⟩ (by decide) (by decide) k

private theorem child1 (k : Nat) : Witness (source (34369+59049*k)) :=
  pair vetted2 vetted3 ⟨0,1,by decide,by decide⟩ ⟨0,1,by decide,by decide⟩ (by decide) (by decide) k

private theorem child2 (k : Nat) : Witness (source (54052+59049*k)) :=
  pair vetted4 vetted4 ⟨0,1,by decide,by decide⟩ ⟨0,1,by decide,by decide⟩ (by decide) (by decide) k

theorem cofactor (k : Nat) : Witness (source (14686+19683*k)) := by
  by_cases h0 : k % 3 = 0
  · have h : 14686+19683*k = 14686+59049*(k/3) := by omega
    rw [h]
    exact child0 (k/3)
  by_cases h1 : k % 3 = 1
  · have h : 14686+19683*k = 34369+59049*(k/3) := by omega
    rw [h]
    exact child1 (k/3)
  · have h : 14686+19683*k = 54052+59049*(k/3) := by omega
    rw [h]
    exact child2 (k/3)

theorem original (k : Nat) {P : Nat → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (prior : Row314CommonRank.Below Row314CriticalOriginal.old P (buyer (markedIndex (14686+19683*k)))) :
    ThreeLowPairRank.Q P (buyer (markedIndex (14686+19683*k))) :=
  at_buyer (cofactor k) inv prior

#print axioms cofactor
#print axioms original
end CollatzConjecture.Row314Exact30TernaryParent
