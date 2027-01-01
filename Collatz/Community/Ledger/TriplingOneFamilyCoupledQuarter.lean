import Collatz.Community.Ledger.TriplingOneFamilyFourSegment
import Collatz.Community.Ledger.TriplingQuarterEndpointBounds

namespace CollatzConjecture.TriplingOneFamilyCoupledQuarter
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
open TriplingOneFamilySourceExcision
open TriplingQuarterEndpointBounds
open TriplingOriginalParentQuarterTail (upward)
open private pow_two_unit binary_divisor from Collatz.Community.Ledger.TriplingOriginalParentQuarterTail
open private iter_label from Collatz.Community.Ledger.TriplingTowerForkRoute

/-- The unchanged original certificate has strict helper bound 196609*n. -/
def K : ℕ := 196609

/-- Keep the three actual quarter helper prices coupled. -/
def TriplePrices (V : ℕ → ℕ) : Prop := ∀ j,
  V (3070+4608*j)≤196609*(6139+9216*j) ∧
  V (6139+9216*j)≤196609*(20719+31104*j) ∧
  V (10360+15552*j)≤196609*(20719+31104*j)

private theorem quarter {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B N M : ℕ}
    (below : TriplingAgreementBelowWith V P B) (prices : TriplePrices V)
    (binary : 512∣M) (ternary : M%3=1) (bound : M≤8*N)
    (budget : 196609*(162*N)<V B) : P (M-1) ↔ P (M/4-1) := by
  obtain ⟨t,ht⟩ := binary
  have shape : M=1024+1536*(t/3) := by omega
  obtain ⟨small,cap⟩ := coupled_bound shape bound
  obtain ⟨p1,p2,p3⟩ := prices (t/3)
  have paid : 196609*(20719+31104*(t/3))<V B :=
    lt_trans (Nat.mul_lt_mul_of_pos_left cap (by decide)) budget
  have paid1 : V (3070+4608*(t/3))<V B :=
    lt_of_le_of_lt (p1.trans (Nat.mul_le_mul_left 196609 small)) paid
  have result := TriplingClockThreeZeroHeightOne.quarter_return hp below (t/3)
    paid1 (lt_of_le_of_lt p2 paid) (lt_of_le_of_lt p3 paid)
  rw [show M-1=1023+1536*(t/3) by omega,
      show M/4-1=255+384*(t/3) by omega]
  exact result

theorem fourfold {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (below : TriplingAgreementBelowWith V P B) (prices : TriplePrices V)
    {a q : ℕ} (height : 9≤a) (positive : 0<q)
    (phase : (3^a*q)%4=3) (budget : 196609*(162*(2^a*q))<V B) :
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
      have drop : 2^(a+1)*r≤2^a*q := by rw [powtwo,original]; omega
      have funds : 196609*(162*(2^(a+1)*r))<V B :=
        lt_of_le_of_lt (Nat.mul_le_mul_left 196609 (Nat.mul_le_mul_left 162 drop)) budget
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
        have r := quarter hp below prices mdiv (by omega) (by omega) budget
        rw [show 4*(2^a*q)/4=2^a*q by omega] at r
        exact r.symm
      · have mdiv : 512∣8*(2^a*q) := dvd_mul_of_dvd_right binary 8
        have r := quarter hp below prices mdiv (by omega) (by omega) budget
        rw [show 8*(2^a*q)/4=2*(2^a*q) by omega] at r
        have left := upward hp positive phase
        have square : 2^(a+2)*q=4*(2^a*q) := by rw [pow_add]; norm_num; ring
        have cube : 3^(a+2)*q=9*(3^a*q) := by rw [pow_add]; norm_num; ring
        have right := upward hp (a:=a+2) positive (by rw [cube]; omega)
        rw [square] at right
        rw [show 2*(4*(2^a*q))=8*(2^a*q) by ring] at right
        exact left.trans (r.symm.trans right.symm)


/-- Nonlocal comparisons keep the actual original parent B and Below unchanged. -/
theorem coupled_price_comparison {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B C a q : ℕ}
    (below : TriplingAgreementBelowWith V P B) (prices : TriplePrices V)
    (admit : C%9=1) (height : 9≤a) (positive : 0<q)
    (shape : 32*C=3^(a+2)*q+5)
    (budget : 196609*(162*(2^a*q))<V B) : Comparison P C := by
  have cube : 3^(a+2)*q=9*(3^a*q) := by rw [pow_add]; norm_num; ring
  have phase : (3^a*q)%4=3 := by rw [cube] at shape; omega
  obtain ⟨left,right⟩ := TriplingOriginalParentTernaryTail.common_ternary hp admit positive shape
  exact left.trans ((fourfold hp below prices height positive phase budget).trans right.symm)

theorem ternary48_at_prices {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (pos : 0<B) (adm : B%9=1) (parent : B≤V B)
    (prices : TriplePrices V) (below : TriplingAgreementBelowWith V P B)
    (height : 3^48∣32*B-5) : Comparison P B := by
  obtain ⟨q,hq⟩ := height
  have shape : 32*B=3^(46+2)*q+5 := by
    calc
      32*B=(32*B-5)+5 := (Nat.sub_add_cancel (by clear * - pos; omega)).symm
      _=3^(46+2)*q+5 := by rw [hq]
  have positive : 0<q := by
    clear * - shape
    by_contra h
    have z : q=0 := Nat.eq_zero_of_not_pos h
    simp only [z,Nat.mul_zero,Nat.zero_add] at shape
    omega
  have paid : 196609*(162*(2^46*q))<B := by
    clear * - shape positive
    have coefficient := height48_margin
    have middle : 32*(196609*(162*(2^46*q)))<3^(46+2)*q := by
      simpa only [Nat.mul_assoc] using Nat.mul_lt_mul_of_pos_right coefficient positive
    have bound : 32*(196609*(162*(2^46*q)))<32*B := by
      rw [shape]
      exact lt_of_lt_of_le middle (Nat.le_add_right _ _)
    exact Nat.lt_of_mul_lt_mul_left bound
  exact coupled_price_comparison hp below prices adm (by decide : 9≤46) positive shape
    (lt_of_lt_of_le paid parent)

/-- Ordinary representatives determine the outside price, with the fourfold pivot as fallback. -/
def endpoint (C : ℕ) : ℕ :=
  if C%576=190 then 2*C-1 else
  if C%576=379 then (27*C-1)/8 else
  if C%576=568 then 2*C-1 else 4*C-1

noncomputable def rank (keep : ℕ → Prop) (C : ℕ) : ℕ := by
  classical
  exact if keep C then C else 196609*endpoint C

private theorem endpoint190 (k : ℕ) : endpoint (190+576*k)=379+1152*k := by
  unfold endpoint
  split_ifs <;> omega
private theorem endpoint379 (k : ℕ) : endpoint (379+576*k)=1279+1944*k := by
  unfold endpoint
  split_ifs <;> omega
private theorem endpoint568 (k : ℕ) : endpoint (568+576*k)=1135+1152*k := by
  unfold endpoint
  split_ifs <;> omega

theorem endpoint_lower (C : ℕ) : C≤endpoint C := by
  unfold endpoint
  split_ifs <;> omega

theorem rank_bounds (keep : ℕ → Prop) (C : ℕ) :
    C≤rank keep C ∧ rank keep C≤196609*endpoint C := by
  classical
  have lower := endpoint_lower C
  unfold rank
  split <;> constructor <;> omega

theorem endpoint_labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {C : ℕ} (positive : 0<C) : EndpointBound P C (endpoint C) := by
  by_cases a : C%576=190
  · have e : C=190+576*(C/576) := by omega
    rw [e,endpoint190]
    exact bound190 hp _
  by_cases b : C%576=379
  · have e : C=379+576*(C/576) := by omega
    rw [e,endpoint379]
    exact bound379 hp _
  by_cases c : C%576=568
  · have e : C=568+576*(C/576) := by omega
    rw [e,endpoint568]
    exact bound568 hp _
  have e : endpoint C=4*C-1 := by simp only [endpoint,if_neg a,if_neg b,if_neg c]
  rw [e]
  exact ⟨⟨C,positive,by omega,Iff.rfl⟩,
    ⟨4*C-1,by omega,le_rfl,(TriplingOneFamilyFourSegment.label_four hp positive).symm⟩⟩

theorem rank_triple_prices (keep : ℕ → Prop) : TriplePrices (rank keep) := by
  intro j
  have e1 : endpoint (3070+4608*j)=6139+9216*j := by unfold endpoint; split_ifs <;> omega
  have e2 : endpoint (6139+9216*j)=20719+31104*j := by unfold endpoint; split_ifs <;> omega
  have e3 : endpoint (10360+15552*j)=20719+31104*j := by unfold endpoint; split_ifs <;> omega
  refine ⟨?_,?_,?_⟩
  · simpa only [e1] using (rank_bounds keep (3070+4608*j)).2
  · simpa only [e2] using (rank_bounds keep (6139+9216*j)).2
  · simpa only [e3] using (rank_bounds keep (10360+15552*j)).2

theorem ternary48 (keep : ℕ → Prop) {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B : ℕ}
    (pos : 0<B) (adm : B%9=1) (below : TriplingAgreementBelowWith (rank keep) P B)
    (height : 3^48∣32*B-5) : Comparison P B :=
  ternary48_at_prices hp pos adm (rank_bounds keep B).1 (rank_triple_prices keep) below height

/-- The original SourceStep, source replacement test, and use relation are unchanged. -/
theorem outside {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {useAt : ℕ → ℕ → Prop} {replaced keep : ℕ → Prop}
    (step : SourceStep P useAt) (replacement : ∀ n, 1<n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    (retained : ∀ c, Needed useAt replaced c → keep c)
    {B : ℕ} (pos : 0<B) (high : ¬keep B)
    (below : TriplingAgreementBelowWith (rank keep) P B) : Comparison P B := by
  have segment : ∀ x, 0<x → x≤endpoint B → (P x ↔ P 1) := by
    apply TriplingAffineRoute.initial_segment_of_integer_descent
    intro x hx bound
    by_cases r : replaced x
    · exact replacement x (by omega) r
    · apply step x (by omega)
      intro c used
      obtain ⟨cp,ca,fee⟩ := budget x c used
      have cheap : keep c := retained c ⟨x,by omega,used,r⟩
      apply below c cp ca
      simp only [rank,ite_eq_left cheap,ite_eq_right high]
      exact lt_of_lt_of_le fee (Nat.mul_le_mul_left 196609 bound)
  obtain ⟨⟨u,pu,bu,lu⟩,⟨v,pv,bv,lv⟩⟩ := endpoint_labels hp pos
  exact lu.trans (((segment u pu bu).trans (segment v pv bv).symm).trans lv.symm)

/-- The same rank discharges all outside parents and the height48 inside tail. -/
theorem agreement_on {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {useAt : ℕ → ℕ → Prop} {replaced keep : ℕ → Prop}
    (step : SourceStep P useAt) (replacement : ∀ n, 1<n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    (retained : ∀ c, Needed useAt replaced c → keep c)
    (remaining : ∀ B, 0<B → B%9=1 → keep B → ¬3^48∣32*B-5 →
      TriplingAgreementBelowWith (rank keep) P B → Comparison P B)
    {b : ℕ} (pos : 0<b) (adm : b%9=1) : Comparison P b := by
  apply TriplingLowClockRank.agreement_of_rank_step (V:=rank keep) _ pos adm
  intro B pb hb below
  by_cases height : 3^48∣32*B-5
  · exact ternary48 keep hp pb hb below height
  by_cases cheap : keep B
  · exact remaining B pb hb cheap height below
  · exact outside hp step replacement budget retained pb cheap below

/-- In particular, retain the original sparse Needed predicate, without replacing rows. -/
theorem agreement_original_needed {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    {useAt : ℕ → ℕ → Prop} {replaced : ℕ → Prop}
    (step : SourceStep P useAt) (replacement : ∀ n, 1<n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    (remaining : ∀ B, 0<B → B%9=1 → Needed useAt replaced B → ¬3^48∣32*B-5 →
      TriplingAgreementBelowWith (rank (Needed useAt replaced)) P B → Comparison P B)
    {b : ℕ} (pos : 0<b) (adm : b%9=1) : Comparison P b :=
  agreement_on hp step replacement budget (fun _ h => h) remaining pos adm

#print axioms coupled_price_comparison
#print axioms ternary48
#print axioms outside
#print axioms agreement_original_needed
end CollatzConjecture.TriplingOneFamilyCoupledQuarter
