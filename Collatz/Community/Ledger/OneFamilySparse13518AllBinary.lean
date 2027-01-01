import Collatz.Community.Ledger.OneFamilySparse13518Join
namespace CollatzConjecture.OneFamilySparse13518Trit
open TriplingMersenneSupport TriplingOneFamilySparseRequests TriplingPaperOccupancyCensus
open OneFamilyChainEndToEnd OneFamilySparse13518Owner OneFamilySparse13518Rails
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000


private theorem residue_one (j : ℕ) (h : (1+j%4)%4=2) : j%4=1 := by
  have hj : j%4 < 4 := Nat.mod_lt _ (by decide)
  omega

private theorem arithmetic (j : ℕ) (h : (2188748821+3486784401*j)%4=2) :
    2188748821+3486784401*j=asked (slot (j/4)) := by
  have m0 : 2188748821%4=1 := by decide
  have m1 : 3486784401%4=1 := by decide
  have form := Nat.add_mod 2188748821 (3486784401*j) 4
  have prod := Nat.mul_mod 3486784401 j 4
  rw [m1, one_mul, Nat.mod_mod] at prod
  rw [m0, prod] at form
  have oj := residue_one j (form.symm.trans h)
  have hh := Nat.mod_add_div j 4
  rw [oj] at hh
  calc
    2188748821+3486784401*j
        =2188748821+3486784401*(1+4*(j/4)) := congrArg (fun q : ℕ => 2188748821+3486784401*q) hh.symm
    _ = asked (slot (j/4)) := by
      simp only [asked, slot, Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, ← Nat.mul_assoc] <;> rfl

private theorem logic (Cash Live : ℕ → Prop) (on : ∀ v, Cash (asked (slot v)))
    (off : ∀ t, ¬ Live t → Cash t) (force : ∀ t, Live t → t%4=2) (j : ℕ) :
    Cash (2188748821+3486784401*j) :=
  (Classical.em (Live (2188748821+3486784401*j))).elim
    (fun yes => Eq.mpr (congrArg Cash (arithmetic j (force _ yes))) (on (j/4)))
    (off (2188748821+3486784401*j))


theorem all_binary {P : ℕ → Prop} (inv : ∀ x,P x ↔ P (shortcutStep x)) (j : ℕ) :
    TriplingAgreementBelowWith V P (buyer (2188748821+3486784401*j)) →
    Q P (buyer (2188748821+3486784401*j)) :=
  logic (fun t => TriplingAgreementBelowWith V P (buyer t) → Q P (buyer t))
    (fun t => S (buyer t))
    (fun v below => @funded P inv v below (@original_bought P (asked (slot v)) below))
    (@off_paid P inv) phase j


#print axioms all_binary

end CollatzConjecture.OneFamilySparse13518Trit
