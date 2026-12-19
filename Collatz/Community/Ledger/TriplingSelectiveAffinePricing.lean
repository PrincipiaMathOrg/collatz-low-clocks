import Mathlib
import Collatz.Community.Ledger.TriplingSelectiveValuationRank

/-!
# Exact all-cofactor pricing at the existing selective valuation rank

UNSUBMITTED canonical binding pending native compilation. The two pure
arithmetic components have genuine local kernel receipts, standard axioms.
The final theorem uses the ACTUAL canonical weight, without a supplied price
oracle or normalization hypothesis. It changes no rank or Collatz reduction.

For uniform568mod576 affine helpers, after extracting common2/3content,
universal affordability at a specified affine wallet is equivalent to one
slope inequality and four exact prices. The four-prefix bound is sharp.
The specified wallet must be the caller's actual budget or a certified bound;
no floor is assumed for arbitrary selectively discounted parents.

Credit: Kolpakov's canonical valuation-rank definition and witness APIs.
The elementary extraction/CRT argument is not a Collatz-literature novelty
claim. Full paper proof and scope: findings n-07acbb7996.
-/

/-! Pure arithmetic for the existing selective valuation tariff.
No Collatz dynamics, rank implementation, or outside hypothesis is assumed.
Maximal extraction of two and three minimizes the displayed witness price.
-/
namespace CollatzConjecture.SelectiveAffinePricing

set_option maxHeartbeats 1000000

theorem additive_le_binary (k i : ℕ) (hk : 1≤k) : k+i≤k*2^i := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [pow_succ]
      have hp : 1≤(2:ℕ)^i := Nat.one_le_pow i 2 (by decide)
      nlinarith

theorem additive_le_ternary (k j : ℕ) (hk : 1≤k) : k+2*j≤k*3^j := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [pow_succ]
      have hp : 1≤(3:ℕ)^j := Nat.one_le_pow j 3 (by decide)
      nlinarith

theorem additive_le_binary_ternary (k i j : ℕ) (hk : 1≤k) :
    k+i+2*j≤k*2^i*3^j := by
  calc
    k+i+2*j ≤ (k+i)*3^j := additive_le_ternary (k+i) j (by omega)
    _ ≤ (k*2^i)*3^j := Nat.mul_le_mul_right _ (additive_le_binary k i hk)

/-- The valuation witness always beats the fallback self-price in the235
cell; no minimum with the self-price needs to remain in its normal form. -/
theorem tariff_le_value {A B Q : ℕ} (hA : 6≤A) (hB : 2≤B) (hQ : 0<Q) :
    (A+2*B)*Q≤2^A*3^B*Q-8 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hA
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hB
  have bound := additive_le_binary_ternary 10 i j (by decide)
  have pp : 1≤2^i*3^j := by
    have positive : 0<2^i*3^j := by positivity
    omega
  have margin : (6+i)+2*(2+j)+8≤2^(6+i)*3^(2+j) := by
    norm_num [pow_add] at *
    nlinarith
  apply Nat.le_sub_of_add_le
  nlinarith [Nat.mul_le_mul_right Q margin]

/-- Every legal tariff witness is at least the maximally extracted witness.
The input equality includes no hidden assumption of exact/cofactor valuations;
coprimality of Q to two and three proves those exponent bounds here. -/
theorem tariff_minimum {A B Q a b q : ℕ}
    (hA : 6≤A) (hB : 2≤B) (hQ : 0<Q)
    (h2 : ¬2∣Q) (h3 : ¬3∣Q) (ha : 6≤a) (hb : 2≤b) (hq : 0<q)
    (eqn : 2^a*3^b*q=2^A*3^B*Q) :
    (A+2*B)*Q≤(a+2*b)*q := by
  have co2 : Nat.Coprime 2 (3^B*Q) :=
    ((by decide : Nat.Coprime 2 3).pow_right B).mul_right
      (Nat.prime_two.coprime_iff_not_dvd.mpr h2)
  have div2 : 2^a ∣ 2^A*(3^B*Q) := by
    rw [←Nat.mul_assoc, ←eqn]
    exact ⟨3^b*q, by ring⟩
  have aA : a≤A := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<(2:ℕ))).mp
    ((co2.pow_left a).dvd_mul_right.mp div2)
  have co3 : Nat.Coprime 3 (2^A*Q) :=
    ((by decide : Nat.Coprime 3 2).pow_right A).mul_right
      (Nat.prime_three.coprime_iff_not_dvd.mpr h3)
  have div3 : 3^b ∣ 3^B*(2^A*Q) := by
    have hd : 3^b ∣ 2^a*3^b*q := ⟨2^a*q, by ring⟩
    rw [eqn] at hd
    simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hd
  have bB : b≤B := (Nat.pow_dvd_pow_iff_le_right (by decide : 1<(3:ℕ))).mp
    ((co3.pow_left b).dvd_mul_right.mp div3)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le aA
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le bB
  have factor : (2^a*3^b)*q=(2^a*3^b)*(2^i*3^j*Q) := by
    calc
      _ = 2^(a+i)*3^(b+j)*Q := eqn
      _ = _ := by rw [pow_add,pow_add]; ring
  have pp : 0<2^a*3^b := by positivity
  have qeq : q=2^i*3^j*Q := by nlinarith [factor]
  rw [qeq]
  have bound := Nat.mul_le_mul_right Q
    (additive_le_binary_ternary (a+2*b) i j (by omega))
  convert bound using 1 <;> ring

#print axioms tariff_minimum
#print axioms tariff_le_value
#check @tariff_minimum
end CollatzConjecture.SelectiveAffinePricing


/-! Pure arithmetic component of the existing selective rank's exact pricing
criterion. The actual canonical cost is bound separately using its original
Nat.find definition and ExactTariffMinimum; this file asserts no oracle or
rank semantics. No native actions or Collatz callbacks occur here.
-/
namespace CollatzConjecture.SelectiveAffinePricing
set_option maxHeartbeats 4000000

/-- Primitive affine data has a coprime-to-six anchor among four indices. -/
theorem four_anchor {q0 q1 : ℕ}
    (h2 : ¬(2∣q0 ∧ 2∣q1)) (h3 : ¬(3∣q0 ∧ 3∣q1)) :
    ∃ r : ℕ, r<4 ∧ ¬2∣q0+q1*r ∧ ¬3∣q0+q1*r := by
  simp only [Nat.dvd_iff_mod_eq_zero] at h2 h3 ⊢
  by_cases odd : q0%2=1
  · by_cases third : q0%3=0
    · refine ⟨2,by decide,?_,?_⟩ <;> omega
    · refine ⟨0,by decide,?_,?_⟩ <;> omega
  · by_cases third : (q0+q1)%3=0
    · refine ⟨3,by decide,?_,?_⟩ <;> omega
    · refine ⟨1,by decide,?_,?_⟩ <;> omega

theorem two_free_six_ray {q0 q1 r : ℕ} (h : ¬2∣q0+q1*r) (m : ℕ) :
    ¬2∣q0+q1*(r+6*m) := by
  intro bad
  apply h
  apply Nat.dvd_of_mod_eq_zero
  have hm := Nat.mod_eq_zero_of_dvd bad
  simpa [Nat.add_mod,Nat.mul_mod] using hm

theorem three_free_six_ray {q0 q1 r : ℕ} (h : ¬3∣q0+q1*r) (m : ℕ) :
    ¬3∣q0+q1*(r+6*m) := by
  intro bad
  apply h
  apply Nat.dvd_of_mod_eq_zero
  have hm := Nat.mod_eq_zero_of_dvd bad
  simpa [Nat.add_mod,Nat.mul_mod] using hm

/-- A linear upper envelope attained on one infinite six-ray yields a
complete four-prefix-check criterion, including the necessary slope. -/
theorem linear_envelope_four_check_iff (f : ℕ → ℕ) (A S U V : ℕ)
    (upper : ∀ j, f j≤A+S*j)
    (anchor : ∃ r : ℕ, r<4 ∧ ∀ m, f (r+6*m)=A+S*(r+6*m)) :
    (∀ j, f j<U+V*j) ↔ S≤V ∧ ∀ j, j<4 → f j<U+V*j := by
  constructor
  · intro paid
    refine ⟨?_,fun j _ => paid j⟩
    by_contra fail
    have slope : V+1≤S := by omega
    obtain ⟨r,_,ray⟩ := anchor
    let j := r+6*(U+1)
    have hp := paid j
    have eqn : f j=A+S*j := ray (U+1)
    rw [eqn] at hp
    have increase := Nat.mul_le_mul_right j slope
    have expanded : (V+1)*j=V*j+j := by ring
    rw [expanded] at increase
    have hj : U<j := by dsimp [j]; omega
    omega
  · rintro ⟨slope,checks⟩
    obtain ⟨r,hr,ray⟩ := anchor
    have anchorEq : f r=A+S*r := by simpa using ray 0
    have start : A+S*r<U+V*r := by rw [←anchorEq]; exact checks r hr
    intro j
    by_cases before : j<r
    · exact checks j (before.trans hr)
    · have order : r≤j := by omega
      have splitIndex : r+(j-r)=j := by omega
      have splitS : S*j=S*r+S*(j-r) := by rw [←Nat.mul_add,splitIndex]
      have splitV : V*j=V*r+V*(j-r) := by rw [←Nat.mul_add,splitIndex]
      have step := Nat.mul_le_mul_right (j-r) slope
      have bound := upper j
      omega

/-- Consumed by the actual selective rank client: shared-witness upper
prices plus exact prices at coprime cofactors give the complete criterion. -/
theorem affine_four_check_iff (f : ℕ → ℕ) (K q0 q1 U V : ℕ)
    (h2 : ¬(2∣q0 ∧ 2∣q1)) (h3 : ¬(3∣q0 ∧ 3∣q1))
    (upper : ∀ j, f j≤K*(q0+q1*j))
    (exact_at : ∀ j, ¬2∣q0+q1*j → ¬3∣q0+q1*j →
      f j=K*(q0+q1*j)) :
    (∀ j, f j<U+V*j) ↔ K*q1≤V ∧ ∀ j, j<4 → f j<U+V*j := by
  apply linear_envelope_four_check_iff f (K*q0) (K*q1) U V
  · intro j
    simpa only [Nat.mul_add,←Nat.mul_assoc] using upper j
  · obtain ⟨r,hr,r2,r3⟩ := four_anchor h2 h3
    refine ⟨r,hr,?_⟩
    intro m
    have h := exact_at (r+6*m) (two_free_six_ray r2 m) (three_free_six_ray r3 m)
    simpa only [Nat.mul_add,←Nat.mul_assoc] using h

#print axioms four_anchor
#print axioms linear_envelope_four_check_iff
#print axioms affine_four_check_iff
#check @affine_four_check_iff
end CollatzConjecture.SelectiveAffinePricing


/-! Actual canonical binding of the new pure arithmetic minimum proof.
This file is a DRAFT until the canonical import graph checks it. Its imported
arithmetic proof has a genuine independent local kernel receipt.
No new rank or new Collatz hypothesis is introduced.
-/
namespace CollatzConjecture.SelectiveAffinePricing
open TriplingSelectiveValuationRank
open private CostAt cost_exists witness_div from
  Collatz.Community.Ledger.TriplingSelectiveValuationRank

/-- The actual least-cost rank equals the maximally extracted tariff, rather
than merely admitting its witness as an upper bound. -/
theorem weight_eq_of_primitive {bl : List (ℕ × ℕ)} {n A B Q : ℕ}
    (hA : 6≤A) (hB : 2≤B) (hQ : 0<Q)
    (h2 : ¬2∣Q) (h3 : ¬3∣Q) (eqn : n+8=2^A*3^B*Q) :
    weight bl n=(A+2*B)*Q := by
  have divisible := Nat.mod_eq_zero_of_dvd (witness_div hA hB eqn)
  have hit : n%576=568 := by omega
  rw [weight,if_pos hit]
  apply Nat.le_antisymm (cost_le_witness hA hB hQ eqn)
  classical
  have spec : CostAt 8 n (cost 8 n) := by
    simpa only [cost] using Nat.find_spec (cost_exists 8 n)
  change cost 8 n=n ∨ ∃ a b q : ℕ, 6≤a ∧ 2≤b ∧ 0<q ∧
    n+8=2^a*3^b*q ∧ cost 8 n=(a+2*b)*q at spec
  rcases spec with self | ⟨a,b,q,ha,hb,hq,wit,fee⟩
  · rw [self]
    have price := tariff_le_value hA hB hQ
    have value : n=2^A*3^B*Q-8 := by omega
    simpa only [value] using price
  · rw [fee]
    exact tariff_minimum hA hB hQ h2 h3 ha hb hq (wit.symm.trans eqn)

#print axioms weight_eq_of_primitive
end CollatzConjecture.SelectiveAffinePricing


/-! ACTUAL canonical selective-weight binding, pending canonical compilation.
Every arithmetic interface of affine_four_check_iff is discharged here from
the existing rank's witness bound and its proven normal form. No price oracle,
new rank, Collatz hypothesis, or replacement of an induction parent is supplied.
The root's final assembly concatenates the local components and keeps the
actual Collatz selective-rank import. This draft has no native acceptance.
-/
namespace CollatzConjecture.SelectiveAffinePricing
open TriplingSelectiveValuationRank
set_option maxHeartbeats 4000000

/-- Exact all-cofactor pricing of a uniform235 affine helper. The wallet is
the specified affine U+V*j; no rank floor for an arbitrary parent is assumed. -/
theorem selective_affine_four_check (bl : List (ℕ × ℕ))
    (a b q0 q1 U V : ℕ) (ha : 6≤a) (hb : 2≤b) (hq0 : 0<q0)
    (h2 : ¬(2∣q0 ∧ 2∣q1)) (h3 : ¬(3∣q0 ∧ 3∣q1)) :
    (∀ j, weight bl (2^a*3^b*(q0+q1*j)-8)<U+V*j) ↔
      (a+2*b)*q1≤V ∧
      ∀ j, j<4 → weight bl (2^a*3^b*(q0+q1*j)-8)<U+V*j := by
  have qpositive (j : ℕ) : 0<q0+q1*j := by omega
  have factor (j : ℕ) :
      (2^a*3^b*(q0+q1*j)-8)+8=2^a*3^b*(q0+q1*j) := by
    have positive : 0<(a+2*b)*(q0+q1*j) :=
      Nat.mul_pos (by omega) (qpositive j)
    have bound := tariff_le_value ha hb (qpositive j)
    omega
  apply affine_four_check_iff (fun j => weight bl (2^a*3^b*(q0+q1*j)-8))
    (a+2*b) q0 q1 U V h2 h3
  · intro j
    exact minus_eight_price ha hb (qpositive j) (factor j)
  · intro j j2 j3
    exact weight_eq_of_primitive ha hb (qpositive j) j2 j3 (factor j)

/-- Four concrete factorization witnesses certify every cofactor without
evaluating the rank's noncomputable Nat.find. All supplied checks are finite
arithmetic, and the actual rank theorem supplies the universal conclusion. -/
theorem selective_affine_paid_of_four_witnesses (bl : List (ℕ × ℕ))
    (a b q0 q1 U V : ℕ) (ha : 6≤a) (hb : 2≤b) (hq0 : 0<q0)
    (h2 : ¬(2∣q0 ∧ 2∣q1)) (h3 : ¬(3∣q0 ∧ 3∣q1))
    (slope : (a+2*b)*q1≤V) (aa bb zz : Fin 4 → ℕ)
    (witness : ∀ i : Fin 4,
      6≤aa i ∧ 2≤bb i ∧ 0<zz i ∧
      (2^a*3^b*(q0+q1*i.val)-8)+8=2^(aa i)*3^(bb i)*zz i ∧
      (aa i+2*bb i)*zz i<U+V*i.val) :
    ∀ j, weight bl (2^a*3^b*(q0+q1*j)-8)<U+V*j := by
  apply (selective_affine_four_check bl a b q0 q1 U V ha hb hq0 h2 h3).mpr
  refine ⟨slope,?_⟩
  intro j small
  let i : Fin 4 := ⟨j,small⟩
  obtain ⟨ia,ib,iz,eqn,fee⟩ := witness i
  exact (minus_eight_price (bl:=bl) ia ib iz eqn).trans_lt fee

/-- Canonical prices making the four-check bound sharp. These concern the
actual least-cost rank, independent of the class list on the discounted cell. -/
theorem sharp_prices (bl : List (ℕ × ℕ)) :
    weight bl 1144=11 ∧ weight bl 1720=12 ∧
    weight bl 2296=12 ∧ weight bl 2872=50 := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa using (weight_eq_of_primitive (bl:=bl) (n:=1144) (A:=7) (B:=2) (Q:=1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa using (weight_eq_of_primitive (bl:=bl) (n:=1720) (A:=6) (B:=3) (Q:=1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa using (weight_eq_of_primitive (bl:=bl) (n:=2296) (A:=8) (B:=2) (Q:=1)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))
  · simpa using (weight_eq_of_primitive (bl:=bl) (n:=2872) (A:=6) (B:=2) (Q:=5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide +kernel))

/-- A slope tie and three initial strict checks do not imply all-cofactor
purchase. The fourth index really is needed for the general theorem. -/
theorem first_three_insufficient (bl : List (ℕ × ℕ)) :
    (∀ j, j<3 → weight bl (1144+576*j)<12+10*j) ∧
    10*1≤10 ∧ ¬(∀ j, weight bl (1144+576*j)<12+10*j) := by
  obtain ⟨h0,h1,h2,h3⟩ := sharp_prices bl
  refine ⟨?_,by decide,?_⟩
  · intro j small
    interval_cases j <;> norm_num [h0,h1,h2]
  · intro all
    have bad := all 3
    norm_num [h3] at bad

#print axioms selective_affine_four_check
#print axioms selective_affine_paid_of_four_witnesses
#print axioms sharp_prices
#print axioms first_three_insufficient
#check @selective_affine_four_check
end CollatzConjecture.SelectiveAffinePricing
