import Collatz.Community.Ledger.TriplingOriginalParentTernaryTail
import Collatz.Community.Ledger.TriplingClockThreeZeroHeightOne

namespace CollatzConjecture.TriplingOriginalParentQuarterTail
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
open TriplingAffineRoute TriplingTowerForkRoute TriplingChargedClassRank
open private follow walk_label iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute

private theorem plain {P : ℕ → Prop} {x y : Form}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (word : String)
    (checked : follow (fun _ => false) x (digits word)=some y) (k : ℕ) :
    P (value x k) ↔ P (value y k) :=
  walk_label hp (afford:=fun _ => false) (by intros; contradiction)
    (digits word) x y checked

/-- The phase forced by 32B-5 selects the upper arm; no disjunct is discarded. -/
theorem upward {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a q : ℕ} (positive : 0<q) (phase : (3^a*q)%4=3) :
    P (2^a*q-1) ↔ P (2*(2^a*q)-1) := by
  have lo := iter_label hp (adaptive_odd_shift a q positive)
  have hi := iter_label hp (adaptive_odd_shift (a+1) q positive)
  have three : 3^(a+1)*q=3*(3^a*q) := by rw [pow_succ]; ring
  have two : 2^(a+1)*q=2*(2^a*q) := by rw [pow_succ]; ring
  rw [three,two] at hi
  have middle := plain (x:=(2,4)) (y:=(8,12)) hp "HODD" (by decide +kernel) ((3^a*q)/4)
  change P (2+4*((3^a*q)/4)) ↔ P (8+12*((3^a*q)/4)) at middle
  rw [show 2+4*((3^a*q)/4)=3^a*q-1 by omega,
      show 8+12*((3^a*q)/4)=3*(3^a*q)-1 by omega] at middle
  exact lo.trans (middle.trans hi.symm)

private theorem pow_two_unit (a : ℕ) : 2^a%3=1 ∨ 2^a%3=2 := by
  induction a with
  | zero => norm_num
  | succ a ih => rw [pow_succ,Nat.mul_mod]; rcases ih with h|h <;> rw [h] <;> norm_num

private theorem binary_divisor {a q : ℕ} (height : 9≤a) : 512∣2^a*q := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le height
  refine ⟨2^b*q,?_⟩
  rw [pow_add]
  norm_num
  ring

/-- The three helper residue families used by the already checked quarter return. -/
def Fees (V : ℕ → ℕ) (B limit : ℕ) : Prop :=
  ∀ c : ℕ, (c%576=190 ∨ c%576=379 ∨ c%576=568) → c<limit → V c<V B

private theorem quarter {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B N M limit : ℕ}
    (below : TriplingAgreementBelowWith V P B) (fees : Fees V B limit)
    (binary : 512∣M) (ternary : M%3=1) (bound : M≤8*N) (budget : 81*N<limit) :
    P (M-1) ↔ P (M/4-1) := by
  obtain ⟨t,ht⟩ := binary
  have shape : M=1024+1536*(t/3) := by omega
  have result := TriplingClockThreeZeroHeightOne.quarter_return hp below (t/3)
    (fees _ (Or.inl (by omega)) (by omega))
    (fees _ (Or.inr (Or.inl (by omega))) (by omega))
    (fees _ (Or.inr (Or.inr (by omega))) (by omega))
  rw [show M-1=1023+1536*(t/3) by omega,
      show M/4-1=255+384*(t/3) by omega]
  exact result

/-- A fourfold merger with all helper prices paid at the unchanged original B.
The only internal recursion strips factors3 from q; it never changes Below. -/
theorem fourfold_at_original_prices {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B limit : ℕ}
    (below : TriplingAgreementBelowWith V P B) (fees : Fees V B limit)
    {a q : ℕ} (height : 9≤a) (positive : 0<q)
    (phase : (3^a*q)%4=3) (budget : 81*(2^a*q)<limit) :
    P (2^a*q-1) ↔ P (4*(2^a*q)-1) := by
  induction q using Nat.strong_induction_on generalizing a with
  | ind q ih =>
    by_cases div : 3∣q
    · obtain ⟨r,hr⟩ := div
      have rp : 0<r := by omega
      have smaller : r<q := by omega
      have powtwo : 2^(a+1)*r=2*(2^a*r) := by rw [pow_succ]; ring
      have powthree : 3^(a+1)*r=3^a*q := by rw [pow_succ,hr]; ring
      have original : 2^a*q=3*(2^a*r) := by rw [hr]; ring
      have funds : 81*(2^(a+1)*r)<limit := by rw [powtwo]; rw [original] at budget; omega
      have smaller_result := ih r smaller (a:=a+1) (by omega) rp
        (by rw [powthree]; exact phase) funds
      have p : 0<2^a*r := Nat.mul_pos (Nat.pow_pos (by decide)) rp
      have left := iter_label hp (adaptive_odd_shift 1 (2^a*r) p)
      have right := iter_label hp (adaptive_odd_shift 1 (4*(2^a*r)) (by omega))
      norm_num at left right
      rw [powtwo] at smaller_result
      rw [original]
      have l : P (3*(2^a*r)-1) ↔ P (2*(2^a*r)-1) := left.symm
      have rr : P (4*(2*(2^a*r))-1) ↔ P (4*(3*(2^a*r))-1) := by
        rw [show 4*(2*(2^a*r))=2*(4*(2^a*r)) by ring,
            show 4*(3*(2^a*r))=3*(4*(2^a*r)) by ring]
        exact right
      exact l.trans (smaller_result.trans rr)
    · have qunit : q%3=1 ∨ q%3=2 := by omega
      have nunit : (2^a*q)%3=1 ∨ (2^a*q)%3=2 := by
        rw [Nat.mul_mod]
        rcases pow_two_unit a with hp|hp <;> rcases qunit with hq|hq <;>
          rw [hp,hq] <;> norm_num
      have binary := binary_divisor (q:=q) height
      rcases nunit with one | two
      · have mdiv : 512∣4*(2^a*q) := dvd_mul_of_dvd_right binary 4
        have r := quarter hp below fees mdiv (by omega) (by omega) budget
        rw [show 4*(2^a*q)/4=2^a*q by omega] at r
        exact r.symm
      · have mdiv : 512∣8*(2^a*q) := dvd_mul_of_dvd_right binary 8
        have r := quarter hp below fees mdiv (by omega) (by omega) budget
        rw [show 8*(2^a*q)/4=2*(2^a*q) by omega] at r
        have left := upward hp positive phase
        have square : 2^(a+2)*q=4*(2^a*q) := by rw [pow_add]; norm_num; ring
        have cube : 3^(a+2)*q=9*(3^a*q) := by rw [pow_add]; norm_num; ring
        have right := upward hp (a:=a+2) positive (by rw [cube]; omega)
        rw [square] at right
        rw [show 2*(4*(2^a*q))=8*(2^a*q) by ring] at right
        exact left.trans (r.symm.trans right.symm)

/-- A source C may exceed the original parent B. Its ternary reduction, not
the value of C, must fit the original wallet. All three helper prices still
come from the same Below(B); no new rank or induction parent is introduced. -/
theorem comparison_at_original_parent {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B C a q limit : ℕ}
    (below : TriplingAgreementBelowWith V P B) (fees : Fees V B limit)
    (admit : C%9=1) (height : 9≤a) (positive : 0<q)
    (shape : 32*C=3^(a+2)*q+5) (budget : 81*(2^a*q)<limit) :
    P C ↔ P (9*C-1) := by
  have cube : 3^(a+2)*q=9*(3^a*q) := by rw [pow_add]; norm_num; ring
  have phase : (3^a*q)%4=3 := by rw [cube] at shape; omega
  obtain ⟨left,right⟩ := TriplingOriginalParentTernaryTail.common_ternary hp admit positive shape
  exact left.trans ((fourfold_at_original_prices hp below fees height positive phase budget).trans right.symm)

/-- Every admitted parent at ternary height16, with no interval premise. -/
theorem agreement_of_sixteen {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (positive : 0<B) (admit : B%9=1)
    (below : TriplingAgreementBelowWith V P B) (fees : Fees V B B)
    (height : 3^16∣32*B-5) : P B ↔ P (9*B-1) := by
  obtain ⟨q,hq⟩ := height
  have shape : 32*B=3^(14+2)*q+5 := by norm_num at hq ⊢; omega
  have pos : 0<q := by clear * - shape; norm_num at shape; omega
  have budget : 81*(2^14*q)<B := by
    clear * - shape pos
    norm_num at shape ⊢
    omega
  exact comparison_at_original_parent hp below fees admit (by decide : 9≤14) pos shape budget

/-- Ordinary prices on just the three receiver cells suffice; no interval is used. -/
theorem fees_of_permits {bl : List (ℕ × ℕ)} {V : ℕ → ℕ} {B limit : ℕ}
    (prices : Prices bl V) (parent_price : limit≤V B)
    (p213 : permit bl (190,576)=true) (p303 : permit bl (379,576)=true)
    (p235 : permit bl (568,576)=true) : Fees V B limit := by
  intro c cell small
  have bound : V c≤c := by
    rcases cell with h|h|h
    · have p := prices (190,576) (c/576) p213
      change V (190+576*(c/576))≤190+576*(c/576) at p
      rw [show 190+576*(c/576)=c by omega] at p
      exact p
    · have p := prices (379,576) (c/576) p303
      change V (379+576*(c/576))≤379+576*(c/576) at p
      rw [show 379+576*(c/576)=c by omega] at p
      exact p
    · have p := prices (568,576) (c/576) p235
      change V (568+576*(c/576))≤568+576*(c/576) at p
      rw [show 568+576*(c/576)=c by omega] at p
      exact p
  exact lt_of_le_of_lt bound (lt_of_lt_of_le small parent_price)

theorem agreement_at_ordinary_prices {P : ℕ → Prop} {V : ℕ → ℕ}
    {bl : List (ℕ × ℕ)} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (prices : Prices bl V) {B : ℕ} (positive : 0<B) (admit : B%9=1)
    (parent_price : B≤V B) (below : TriplingAgreementBelowWith V P B)
    (p213 : permit bl (190,576)=true) (p303 : permit bl (379,576)=true)
    (p235 : permit bl (568,576)=true) (height : 3^16∣32*B-5) :
    P B ↔ P (9*B-1) :=
  agreement_of_sixteen hp positive admit below
    (fees_of_permits prices parent_price p213 p303 p235) height

#print axioms upward
#print axioms fourfold_at_original_prices
#print axioms comparison_at_original_parent
#print axioms agreement_of_sixteen
#print axioms agreement_at_ordinary_prices
end CollatzConjecture.TriplingOriginalParentQuarterTail
