import Collatz.Community.Ledger.OneFamilySource2828
import Collatz.Community.Ledger.OneFamilySparse2828PoleScreen

namespace CollatzConjecture.OneFamilySparse7461ThreeIssuers

open TriplingOneFamilySparseRequests TriplingMersenneSupport OneFamilyChainEndToEnd
open private member from Collatz.Community.Ledger.OneFamilySource2828Owners
open private outside from Collatz.Community.Ledger.OneFamilySparse2828PoleScreen
set_option maxRecDepth 20000
set_option maxHeartbeats 500000

def buyer (w : ℕ) := 17779919492458 + 20061226008576*w
def issuers : List RequestRay :=
  [⟨615,576,154,144⟩, ⟨553831,497664,378082666,339738624⟩, ⟨854719,497664,131433130,76527504⟩]

private def test (r : RequestRay) : Bool :=
  let g := Nat.gcd 20061226008576 r.parentStride
  decide (r.parentBase % g ≠ 17779919492458 % g) || decide (r ∈ issuers)

private theorem small_table : (OneFamilySourceCandidate.allowed.map OneFamilySourceClassifier.asRequest).all test = true :=
  by decide +kernel

private theorem fixed_mod (a d k g : ℕ) (dv : g ∣ d) : (a + d*k)%g = a%g := by
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left dv k), Nat.add_zero, Nat.mod_mod]

/-- All natural filings on this raw buyer, including the two potentially live competing sources. -/
theorem only_issuers {r : RequestRay} {t w : ℕ} (mem : r ∈ paperRequests)
    (filed : parent r t = buyer w) : r ∈ issuers := by
  have initial : parent r t = OneFamilySource2828.buyer (52333+59049*w) := by
    rw [filed]
    change 17779919492458+20061226008576*w = 378082666+339738624*(52333+59049*w)
    ring
  have coarse := member OneFamilySource2828.original_incidence mem initial
  have read := List.all_eq_true.mp small_table r coarse
  let g := Nat.gcd 20061226008576 r.parentStride
  have eq : r.parentBase+r.parentStride*t=17779919492458+20061226008576*w := filed
  have residue := congrArg (fun n : ℕ => n%g) eq
  change (r.parentBase+r.parentStride*t)%g=(17779919492458+20061226008576*w)%g at residue
  rw [fixed_mod _ _ _ _ (Nat.gcd_dvd_right ..), fixed_mod _ _ _ _ (Nat.gcd_dvd_left ..)] at residue
  change (decide (r.parentBase%g≠17779919492458%g) || decide (r∈issuers)) = true at read
  rcases Bool.or_eq_true_iff.mp read with no | yes
  · exact False.elim ((of_decide_eq_true no) residue)
  · exact of_decide_eq_true yes

def accepted (r m : ℕ) := issuers.all (OneFamilySparse2828PoleScreen.atClock 64 (buyer r) (20061226008576*m))

theorem unissued {r m : ℕ} (checked : accepted r m = true) (k : ℕ) : ¬ S (buyer (r+m*k)) := by
  intro live
  obtain ⟨q,mem,t,_,filed,_,retained⟩ := sparse_iff.mp live
  have possible := only_issuers mem filed
  have test := List.all_eq_true.mp checked q possible
  have bound : parent q t = buyer r + (20061226008576*m)*k := by rw [filed]; unfold buyer; ring
  have dead := OneFamilySparse2828PoleScreen.soundAtClock test bound
  simp_all

/-- Every accepted class pays both original ports at the actual buyer for all positive lifts. -/
theorem original {r m : ℕ} (checked : accepted r m = true) (k : ℕ)
    {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer (r+m*k))) : Q P (buyer (r+m*k)) :=
  outside (by unfold buyer;omega) inv below (unissued checked k)

theorem original119 (k : ℕ) {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (below : TriplingAgreementBelowWith V P (buyer (119+256*k))) : Q P (buyer (119+256*k)) :=
  original (r:=119) (m:=256) (by decide +kernel) k inv below

#print axioms only_issuers
#print axioms original
#print axioms original119
end CollatzConjecture.OneFamilySparse7461ThreeIssuers
