import Collatz.Community.Ledger.TriplingOneFamilyCoupledQuarter

/-!
Source-local quarter closure from labels strictly below the SAME source n.
The accepted ordinary endpoint representatives and coupled-quarter theorem
are used unchanged. The synthetic wallet196609*min(n,endpoint(c)) cancels
its scale at both the target and the helper budget; it is NOT a claim about
Below at any previously defined sparse rank. Every admitted B with
3^20 | 32*B-5 and2*B<5*n closes from the source label induction hypothesis.
No finite mask, minimum-source computation or universal source cover is
assumed or asserted by this module.
-/
namespace CollatzConjecture.TriplingSourceContextQuarter
open TriplingOneFamilySourceExcision (Comparison)
open TriplingOneFamilyCoupledQuarter (endpoint TriplePrices)
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

/-- The actual source-label induction hypothesis, with a strict cutoff. -/
def SourceLabels (P : ℕ → Prop) (n : ℕ) : Prop :=
  ∀ x : ℕ, 0<x → x<n → (P x ↔ P 1)

/-- Every helper whose ordinary endpoint bound is below the source can be
inlined directly. Its own minimum requesting source and keep bit are irrelevant. -/
theorem comparison_of_endpoint_below {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {n c : ℕ}
    (labels : SourceLabels P n) (positive : 0<c) (budget : endpoint c<n) :
    Comparison P c := by
  obtain ⟨⟨x,px,bx,lx⟩,⟨y,py,byy,ly⟩⟩ :=
    TriplingOneFamilyCoupledQuarter.endpoint_labels hp positive
  exact lx.trans ((labels x px (bx.trans_lt budget)).trans
    ((labels y py (byy.trans_lt budget)).symm.trans ly.symm))

/-- A proof-local source wallet. Its scale matches the accepted TriplePrices API. -/
def sourceWallet (n c : ℕ) : ℕ := 196609*min n (endpoint c)

theorem wallet_at_parent {n B : ℕ} (hard : n ≤ endpoint B) :
    sourceWallet n B=196609*n := by rw [sourceWallet,min_eq_left hard]

theorem wallet_at_helper {n B c : ℕ} (hard : n ≤ endpoint B) (budget : endpoint c<n) :
    sourceWallet n c<sourceWallet n B := by
  rw [wallet_at_parent hard,sourceWallet,min_eq_right budget.le]
  exact Nat.mul_lt_mul_of_pos_left budget (by decide)

/-- The whole Below interface follows from source labels, at the local wallet.
This derives a premise for the accepted comparison theorem, not a new induction. -/
theorem below_of_source_labels {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {n B : ℕ}
    (labels : SourceLabels P n) (hard : n ≤ endpoint B) :
    TriplingAgreementBelowWith (sourceWallet n) P B := by
  intro c positive admitted paid
  rw [wallet_at_parent hard,sourceWallet] at paid
  have small : min n (endpoint c)<n := Nat.lt_of_mul_lt_mul_left paid
  have endpoint_small : endpoint c<n := by
    by_contra no
    have lower : n ≤ endpoint c := Nat.le_of_not_gt no
    rw [min_eq_left lower] at small
    exact (Nat.lt_irrefl n) small
  exact comparison_of_endpoint_below hp labels positive endpoint_small

/-- All three accepted coupled helper prices hold for the local wallet. -/
theorem sourceWallet_prices (n : ℕ) : TriplePrices (sourceWallet n) := by
  intro j
  have e1 : endpoint (3070+4608*j)=6139+9216*j := by
    unfold endpoint
    split_ifs <;> omega
  have e2 : endpoint (6139+9216*j)=20719+31104*j := by
    unfold endpoint
    split_ifs <;> omega
  have e3 : endpoint (10360+15552*j)=20719+31104*j := by
    unfold endpoint
    split_ifs <;> omega
  refine ⟨?_,?_,?_⟩
  · unfold sourceWallet
    exact Nat.mul_le_mul_left 196609 ((min_le_right n _).trans e1.le)
  · unfold sourceWallet
    exact Nat.mul_le_mul_left 196609 ((min_le_right n _).trans e2.le)
  · unfold sourceWallet
    exact Nat.mul_le_mul_left 196609 ((min_le_right n _).trans e3.le)

/-- Exact scalar at the first uniformly sufficient ternary height. -/
theorem source_scalar20 : (5:ℕ)*162*2^23<2*3^20 := by decide +kernel

/-- The strict source margin pays the complete coupled-quarter budget.
The affine intercept is preserved; no asymptotic estimate is used. -/
theorem source_budget20 {B n q : ℕ} (shape : 32*B=3^20*q+5)
    (margin : 2*B<5*n) : 162*(2^18*q)<n := by
  norm_num at shape ⊢
  nlinarith only [shape,margin,Nat.zero_le q]

/-- Whole source-local3^20 tail. Both the local wallet and all helpers use
one unchanged source n. The conclusion has no Below or keep premise. -/
theorem source_local_twenty {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {B n q : ℕ}
    (positive : 0<B) (admitted : B%9=1)
    (shape : 32*B=3^20*q+5) (margin : 2*B<5*n)
    (labels : SourceLabels P n) : Comparison P B := by
  by_cases easy : endpoint B<n
  · exact comparison_of_endpoint_below hp labels positive easy
  · have hard : n ≤ endpoint B := Nat.le_of_not_gt easy
    have qpositive : 0<q := by
      apply Nat.pos_of_ne_zero
      intro zero
      have impossible : 32*B=5 := by simpa only [zero,Nat.mul_zero,Nat.zero_add] using shape
      clear * - impossible
      omega
    have below := below_of_source_labels hp labels hard
    have paid : 196609*(162*(2^18*q))<sourceWallet n B := by
      rw [wallet_at_parent hard]
      exact Nat.mul_lt_mul_of_pos_left (source_budget20 shape margin) (by decide)
    exact TriplingOneFamilyCoupledQuarter.coupled_price_comparison
      (B:=B) (C:=B) (a:=18) (q:=q) hp below (sourceWallet_prices n)
      admitted (by decide : 9 ≤ 18) qpositive shape paid

/-- Every higher ternary height is covered by the same actual theorem.
The accepted q/3 recursion handles the extra factors3 in its cofactor. -/
theorem source_local_at_height {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {B n H q : ℕ}
    (positive : 0<B) (admitted : B%9=1) (height : 20 ≤ H)
    (shape : 32*B=3^H*q+5) (margin : 2*B<5*n)
    (labels : SourceLabels P n) : Comparison P B := by
  have power : (3:ℕ)^H=3^20*3^(H-20) := by
    rw [←pow_add]
    congr 1
    omega
  have fixed : 32*B=3^20*(3^(H-20)*q)+5 := by rw [shape,power]; ring
  exact source_local_twenty hp positive admitted fixed margin labels

/-- Divisibility client, without choosing an exact ternary valuation. -/
theorem source_local_of_dvd {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) {B n : ℕ}
    (positive : 0<B) (admitted : B%9=1) (height : 3^20 ∣ 32*B-5)
    (margin : 2*B<5*n) (labels : SourceLabels P n) : Comparison P B := by
  obtain ⟨q,hq⟩ := height
  have bound : 5 ≤ 32*B := by clear * - positive; omega
  have shape : 32*B=3^20*q+5 := by
    calc
      32*B=(32*B-5)+5 := (Nat.sub_add_cancel bound).symm
      _=3^20*q+5 := by rw [hq]
  exact source_local_twenty hp positive admitted shape margin labels

#print axioms comparison_of_endpoint_below
#print axioms wallet_at_parent
#print axioms wallet_at_helper
#print axioms below_of_source_labels
#print axioms sourceWallet_prices
#print axioms source_scalar20
#print axioms source_budget20
#print axioms source_local_twenty
#print axioms source_local_at_height
#print axioms source_local_of_dvd
end CollatzConjecture.TriplingSourceContextQuarter
