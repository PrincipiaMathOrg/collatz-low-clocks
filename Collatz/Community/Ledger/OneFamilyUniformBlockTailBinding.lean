import Collatz.Community.Ledger.OneFamilyUniformBlockReturn
import Collatz.Community.Ledger.TriplingProfile214CompensatedReceiver
import Collatz.Community.Ledger.OneFamilyUniformBlockPaid

/-! Complete original-Below binding of the all-cofactor binary tail.
Only the accepted ordinary-block Core, priced-return client and accepted
interval owner are imported. No local interval premise remains in the final comparisons.
The paperRank definition below is the literal price function from the
current full-profile one-family statement, not a new rank construction.

The ordinary tail has a passing local kernel check. The complete canonical
binding is checked as one dependency-bound module before landing.
-/
namespace CollatzConjecture.OneFamilyUniformBlockTailBinding
open OneFamilyUniformBlockReturn
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def LocalInterval (P : ℕ → Prop) (B : ℕ) : Prop :=
  ∀ x : ℕ, 0<x → 67240278*x<B → (P x ↔ P 1)

private theorem power49 : (2:ℕ)^49=562949953421312 := by norm_num

/-- Eleven common OHHH blocks put both physical labels in the actual
one-family local interval. No phase of the residual cofactor is needed. -/
theorem all_cofactor_tail {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k m : ℕ) (positive : 0 < m)
    (source : 117*k+8=2^49*m)
    (interval : LocalInterval P (10+144*k)) : Comparison P (10+144*k) := by
  have src : 117*k+8=562949953421312*m :=
    source.trans (congrArg (fun q : ℕ => q*m) power49)
  have residue : m%13=4 := by
    have reduced := congrArg (fun n : ℕ => n%13) src
    have lhs : (117*k+8)%13=8 := by
      clear * - k
      omega
    rw [lhs,Nat.mul_mod] at reduced
    have coefficient : (562949953421312:ℕ)%13=2 := by norm_num
    rw [coefficient] at reduced
    clear * - reduced
    omega
  have exists_z : ∃ z : ℕ, 13*z=1+1594323*m := by
    have hd := Nat.mod_add_div m 13
    rw [residue] at hd
    refine ⟨490561+1594323*(m/13),?_⟩
    calc
      13*(490561+1594323*(m/13))=1+1594323*(4+13*(m/13)) := by ring
      _=1+1594323*m := by rw [hd]
  obtain ⟨z,coordinate⟩ := exists_z
  have final : 13*z=1+3^11*(9*m) := by
    calc
      13*z=1+1594323*m := coordinate
      _=1+3^11*(9*m) := by norm_num <;> ring
  have src11 : 117*k+8=2^(4*11+5)*m := by
    have exponent : (4*11+5:ℕ)=49 := by decide
    exact source.trans (congrArg (fun e : ℕ => (2:ℕ)^e*m) exponent).symm
  obtain ⟨lo,up⟩ := endpoint_labels hp 11 m k z src11 final
  have parent : 13*(10+144*k)=9007199254740992*m+2 := by
    clear * - src
    omega
  have pos : 0<z := by
    clear * - coordinate
    omega
  have upper : 13*(27*z-2)=1+43046721*m := by
    clear * - coordinate pos
    omega
  have upperpos : 0<27*z-2 := by
    clear * - pos
    omega
  have hm_one : 1 ≤ m := positive
  have price : 67240278*(27*z-2)<10+144*k := by
    generalize hy : 27*z-2=y at upper ⊢
    linarith only [parent,upper,hm_one]
  have lower_le_upper : z≤27*z-2 := by
    clear * - pos
    omega
  have lowprice : 67240278*z<10+144*k :=
    (Nat.mul_le_mul_left 67240278 lower_le_upper).trans_lt price
  have l := lo.trans (interval z pos lowprice)
  have u := up.trans (interval (27*z-2) upperpos price)
  exact l.trans u.symm

/-- The same uniform tail stated directly in the original physical parent.
The tail condition is 2^53 dividing 13B-2. -/
theorem physical_tail {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (tail : 9007199254740992 ∣ 13*(10+144*k)-2)
    (interval : LocalInterval P (10+144*k)) : Comparison P (10+144*k) := by
  obtain ⟨m,hm⟩ := tail
  have src : 117*k+8=562949953421312*m := by
    clear * - hm
    omega
  have source : 117*k+8=2^49*m :=
    src.trans (congrArg (fun q : ℕ => q*m) power49).symm
  have positive : 0 < m := by
    clear * - src
    omega
  exact all_cofactor_tail hp k m positive source interval


/-- The accepted M9 theorem is applied at the numeric budget 38*x+1.
Every comparison used there is paid from the unchanged original B. -/
theorem local_interval_of_original_below {W : Nat → Nat} {P : Nat → Prop} {B : Nat}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (dominated : ∀ c, W c ≤ 1769481*c) (atParent : B ≤ W B)
    (below : TriplingAgreementBelowWith W P B) : LocalInterval P B := by
  intro x positive small
  have gates : TriplingAgreementBelowWith (fun n : Nat => n) P (38*x+1) := by
    intro c pos admit earlier
    apply below c pos admit
    have numeric : c ≤ 38*x := by
      change c < 38*x+1 at earlier
      omega
    have priced : 1769481*(38*x) < B := by nlinarith only [small]
    calc
      W c ≤ 1769481*c := dominated c
      _ ≤ 1769481*(38*x) := Nat.mul_le_mul_left 1769481 numeric
      _ < B := priced
      _ ≤ W B := atParent
  exact TriplingClockTwoNineVerified.interval (V := fun n : Nat => n)
    hp (fun _ _ _ => le_rfl) gates positive (by change 38*x<38*x+1; omega)

/-- At a numeric parent, reuse the accepted owner's wallet theorem;
its finite interval argument is the accepted M9 theorem. -/
theorem local_interval_at_exact_parent {W : Nat → Nat} {P : Nat → Prop} {B : Nat}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (dominated : ∀ c, W c ≤ 1769481*c) (atParent : W B=B)
    (below : TriplingAgreementBelowWith W P B) : LocalInterval P B := by
  intro x positive small
  exact TriplingProfile214CompensatedReceiver.wallet38
    (fun C n pos fee gates => TriplingClockTwoNineVerified.interval
      (V := fun z => z) hp (fun _ _ _ => le_rfl) gates pos fee)
    dominated atParent below positive small

/-- Every residual cofactor is covered under the current price bounds,
with no local interval premise left over. -/
theorem comparison_of_original_below {W : Nat → Nat} {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k m : Nat) (positive : 0 < m)
    (source : 117*k+8=2^49*m)
    (dominated : ∀ c, W c ≤ 1769481*c) (atParent : 10+144*k ≤ W (10+144*k))
    (below : TriplingAgreementBelowWith W P (10+144*k)) :
    Comparison P (10+144*k) :=
  all_cofactor_tail hp k m positive source
    (local_interval_of_original_below hp dominated atParent below)

/-- The same result stated on the original physical parent. -/
theorem physical_of_original_below {W : Nat → Nat} {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : Nat)
    (tail : 2^53 ∣ 13*(10+144*k)-2)
    (dominated : ∀ c, W c ≤ 1769481*c) (atParent : 10+144*k ≤ W (10+144*k))
    (below : TriplingAgreementBelowWith W P (10+144*k)) :
    Comparison P (10+144*k) := by
  have tail' : 9007199254740992 ∣ 13*(10+144*k)-2 := by
    simpa only [show (2 : Nat)^53=9007199254740992 by norm_num] using tail
  exact physical_tail hp k tail' (local_interval_of_original_below hp dominated atParent below)

/-- Literal price function of the paper's full one-family statement. -/
abbrev paperRank : Nat → Nat := OneFamilyUniformBlockAtRank.oneFamilyRank

theorem paperRank_upper (n : Nat) : paperRank n ≤ 1769481*n := by
  unfold paperRank OneFamilyUniformBlockAtRank.oneFamilyRank
  split <;> omega

theorem paperRank_parent (k : Nat) : paperRank (10+144*k)=10+144*k := by
  exact OneFamilyUniformBlockAtRank.rank_on_target (by omega)

/-- The all-cofactor tail at the actual literal full one-family rank. -/
theorem comparison_at_paperRank {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k m : Nat) (positive : 0 < m)
    (source : 117*k+8=2^49*m)
    (below : TriplingAgreementBelowWith paperRank P (10+144*k)) :
    Comparison P (10+144*k) :=
  all_cofactor_tail hp k m positive source
    (local_interval_at_exact_parent hp paperRank_upper (paperRank_parent k) below)

/-- A complete original-parent tail callback without an interval premise. -/
theorem physical_at_paperRank {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (k : Nat)
    (tail : 2^53 ∣ 13*(10+144*k)-2)
    (below : TriplingAgreementBelowWith paperRank P (10+144*k)) :
    Comparison P (10+144*k) := by
  have tail' : 9007199254740992 ∣ 13*(10+144*k)-2 := by
    simpa only [show (2 : Nat)^53=9007199254740992 by norm_num] using tail
  exact physical_tail hp k tail'
    (local_interval_at_exact_parent hp paperRank_upper (paperRank_parent k) below)

/-- The second return at the same accepted full one-family rank. -/
theorem second_return_at_oneFamilyRank {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (r m q k : Nat)
    (source : 117*k+8=2^(4*r+5)*m)
    (phase : 3^r*m=274193+851968*q)
    (below : TriplingAgreementBelowWith paperRank P (10+144*k)) :
    Comparison P (10+144*k) :=
  OneFamilyUniformSecondReturn.comparison_of_below hp r m q k source phase
    (OneFamilyUniformBlockAtRank.profileBelow_of_below (by omega)
      (fun _ h => OneFamilyUniformBlockAtRank.rank_on_target h) below)

private theorem parent_coordinate {r m k : Nat}
    (source : 117*k+8=2^(4*r+5)*m) :
    13*(10+144*k)=512*16^r*m+2 := by
  have src := source
  rw [power_coordinate,Nat.mul_assoc] at src
  rw [Nat.mul_assoc]
  clear * - src
  omega

/-- First return paid even if the receiver lies outside the sparse set.
Only the original Below at B is used. -/
theorem first_outside_safe {W : Nat → Nat} {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (r m q k : Nat)
    (many : 6 ≤ r) (positive : 0 < m)
    (source : 117*k+8=2^(4*r+5)*m)
    (phase : 3^r*m=101+13312*q)
    (dominated : ∀ c, W c ≤ 1769481*c) (atParent : 10+144*k ≤ W (10+144*k))
    (below : TriplingAgreementBelowWith W P (10+144*k)) :
    Comparison P (10+144*k) := by
  have hc : 832*(10+1296*q)=81*3^r*m+139 := by
    calc
      832*(10+1296*q)=81*(101+13312*q)+139 := by ring
      _=81*(3^r*m)+139 := by rw [phase]
      _=81*3^r*m+139 := by ring
  have price := OneFamilyUniformBlockBudget.outside_price many positive
    (parent_coordinate source) hc
  apply (OneFamilyUniformBlockReturn.return_iff hp r m q k source phase).mpr
  apply below (10+1296*q) (by omega) (by omega)
  exact (dominated _).trans_lt (price.trans_le atParent)

/-- Second return at the full outside price, without receiver membership. -/
theorem second_outside_safe {W : Nat → Nat} {P : Nat → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (r m q k : Nat)
    (many : 4 ≤ r) (positive : 0 < m)
    (source : 117*k+8=2^(4*r+5)*m)
    (phase : 3^r*m=274193+851968*q)
    (dominated : ∀ c, W c ≤ 1769481*c) (atParent : 10+144*k ≤ W (10+144*k))
    (below : TriplingAgreementBelowWith W P (10+144*k)) :
    Comparison P (10+144*k) := by
  have hc : 53248*(3754+11664*q)=729*3^r*m+6295 := by
    calc
      53248*(3754+11664*q)=729*(274193+851968*q)+6295 := by ring
      _=729*(3^r*m)+6295 := by rw [phase]
      _=729*3^r*m+6295 := by ring
  have price := OneFamilyUniformBlockBudget.second_outside_price many positive
    (parent_coordinate source) hc
  apply (OneFamilyUniformSecondReturn.return_iff hp r m q k source phase).mpr
  apply below (3754+11664*q) (by omega) (by omega)
  exact (dominated _).trans_lt (price.trans_le atParent)

#print axioms second_return_at_oneFamilyRank
#print axioms first_outside_safe
#print axioms second_outside_safe
#print axioms all_cofactor_tail
#print axioms physical_tail
#print axioms local_interval_of_original_below
#print axioms local_interval_at_exact_parent
#print axioms comparison_of_original_below
#print axioms physical_of_original_below
#print axioms comparison_at_paperRank
#print axioms physical_at_paperRank
end CollatzConjecture.OneFamilyUniformBlockTailBinding
