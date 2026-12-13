import Collatz.Community.Ledger.TriplingClockTwoNineVerified
import Collatz.Community.Ledger.TriplingChargedClassRank

/-! Own - proof aggregate. Only accepted canonical modules are imported.
Source provenance: verified - lineage.json. Internal namespaces are renamed
to avoid collisions with separately queued component checks. -/
namespace CollatzConjecture.TriplingMixedUpperVerified


/-! A small interval paid by one original Below hypothesis.

The accepted Nine interval is applied at the synthetic identity rank and
synthetic parent 38 * x + 1.  Only admitted comparison parents are transported
from this synthetic Below to the SAME original Below(V,P,B).  No source - local
one - family certificate, replacement rank, or new induction parent is assumed.
-/

namespace VerifiedInterval

/-- Identity prices every permitted affine helper at its numerical value. -/
theorem identity_prices (marks : List (ℕ × ℕ)) :
    TriplingChargedClassRank.Prices marks id := by
  intro _ _ _
  exact le_rfl

/-- The only price cap needed is on positive admitted comparison parents. -/
def AdmittedPriceCap (V : ℕ  →  ℕ) (L : ℕ) : Prop :=
  ∀ c, 0 < c  →  c % 9 = 1  →  V c ≤ L * c

/-- Transport an entire synthetic identity Below using the original parent B.
The target comparison keeps its positive/admitted restrictions unchanged. -/
theorem synthetic_below {P : ℕ  →  Prop} {V : ℕ  →  ℕ} {L B N : ℕ}
    (cap : AdmittedPriceCap V L)
    (below : TriplingAgreementBelowWith V P B) (paid : L * N < V B) :
    TriplingAgreementBelowWith id P (N + 1) := by
  intro c positive admitted smaller
  apply below c positive admitted
  have bound : c ≤ N := by change c < N + 1 at smaller; omega
  exact (cap c positive admitted).trans_lt
    ((Nat.mul_le_mul_left L bound).trans_lt paid)

/-- The accepted M9 interval at id supplies P x from the original V budget.
The hypothesis is strict and includes the complete factor 38 * L. -/
theorem interval_of_original_budget {P : ℕ  →  Prop} {V : ℕ  →  ℕ} {L B x : ℕ}
    (hp : ∀ n, P n  ↔  P (shortcutStep n))
    (cap : AdmittedPriceCap V L)
    (below : TriplingAgreementBelowWith V P B)
    (positive : 0 < x) (paid : 38 * L * x < V B) : P x  ↔  P 1 := by
  have fee : L * (38 * x) < V B := by simpa only [Nat.mul_left_comm,Nat.mul_assoc] using paid
  have synthetic := synthetic_below cap below fee
  exact TriplingClockTwoNineVerified.interval (V:=id) hp
    (identity_prices TriplingClockTwoNine.marks) synthetic positive
    (by change 38 * x < 38 * x + 1; omega)

/-- A numerical budget below B suffices whenever B ≤ V(B), still with the
original Below at B.  No admissibility assumption on B itself is needed. -/
theorem interval_of_original_parent {P : ℕ  →  Prop} {V : ℕ  →  ℕ} {L B x : ℕ}
    (hp : ∀ n, P n  ↔  P (shortcutStep n))
    (cap : AdmittedPriceCap V L) (floor : B ≤ V B)
    (below : TriplingAgreementBelowWith V P B)
    (positive : 0 < x) (paid : 38 * L * x < B) : P x  ↔  P 1 :=
  interval_of_original_budget hp cap below positive (paid.trans_le floor)

/-- The advertised one - family interval price, with L = 9 * 196609. -/
theorem one_family_interval {P : ℕ  →  Prop} {V : ℕ  →  ℕ} {B x : ℕ}
    (hp : ∀ n, P n  ↔  P (shortcutStep n))
    (cap : ∀ c, V c ≤ 1769481 * c) (floor : B ≤ V B)
    (below : TriplingAgreementBelowWith V P B)
    (positive : 0 < x) (paid : 38 * 1769481 * x < B) : P x  ↔  P 1 :=
  interval_of_original_parent hp (fun c _ _ => cap c) floor below positive paid

/-- Receiver - facing interval callback.  The original Below appears once. -/
theorem one_family_low {P : ℕ  →  Prop} {V : ℕ  →  ℕ} {B : ℕ}
    (hp : ∀ n, P n  ↔  P (shortcutStep n))
    (cap : ∀ c, V c ≤ 1769481 * c) (floor : B ≤ V B)
    (below : TriplingAgreementBelowWith V P B) :
    ∀ x, 0 < x  →  38 * 1769481 * x < B  →  (P x  ↔  P 1) :=
  fun _ positive paid => one_family_interval hp cap floor below positive paid

#print axioms identity_prices
#print axioms synthetic_below
#print axioms interval_of_original_budget
#print axioms interval_of_original_parent
#print axioms one_family_interval
#print axioms one_family_low

end VerifiedInterval



/-! Strict 38L pricing for the complete deep lower - arm cone.

The ordinary eight - step prefix and repeated O/H pairs are checked on all
cofactors. Generic W satisfies v + 1 = 2^h * W and gives coefficient 3^57 at clock
122. In the receiver's normalized cofactor z, W = 3z, giving coefficient 3^58.
The full intercept is paid at the SAME original parent B = 2u.
This module depends only on the accepted charged - class rank core; it does
not import the older native - pending lower - arm base or any finite certificate.
-/
namespace VerifiedLower
open Function
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

private theorem even_step {x y : ℕ} (even : x % 2 = 0) (eqn : x = 2 * y) :
    shortcutStep x = y := by
  have he : Even x := Nat.even_iff.mpr even
  rw [shortcutStep,ite_eq_left he]
  omega


private theorem odd_step {x y : ℕ} (odd : x % 2 = 1) (eqn : 3 * x + 1 = 2 * y) :
    shortcutStep x = y := by
  have he : ¬Even x := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right he]
  omega



/-- The fixed O,H,H,O,H,O,O,H prefix, on its entire affine residue class. -/
theorem lower_prefix_affine (j : ℕ) :
    shortcutStep^[8] (237 + 256 * j) = 76 + 81 * j := by
  have h1 : shortcutStep (237 + 256 * j) = 356 + 384 * j := odd_step (by omega) (by omega)
  have h2 : shortcutStep (356 + 384 * j) = 178 + 192 * j := even_step (by omega) (by omega)
  have h3 : shortcutStep (178 + 192 * j) = 89 + 96 * j := even_step (by omega) (by omega)
  have h4 : shortcutStep (89 + 96 * j) = 134 + 144 * j := odd_step (by omega) (by omega)
  have h5 : shortcutStep (134 + 144 * j) = 67 + 72 * j := even_step (by omega) (by omega)
  have h6 : shortcutStep (67 + 72 * j) = 101 + 108 * j := odd_step (by omega) (by omega)
  have h7 : shortcutStep (101 + 108 * j) = 152 + 162 * j := odd_step (by omega) (by omega)
  have h8 : shortcutStep (152 + 162 * j) = 76 + 81 * j := even_step (by omega) (by omega)
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep
    (shortcutStep (shortcutStep (shortcutStep (shortcutStep (237 + 256 * j)))))))) = 76 + 81 * j
  rw [h1,h2,h3,h4,h5,h6,h7,h8]

/-- The actual lower prefix has endpoint 1 + (v + 1)/64, without a division guard. -/
theorem lower_prefix {u v w : ℕ} (shape : 81 * u = 1 + 4 * v)
    (depth : v + 1 = 64 * w) : shortcutStep^[8] u = 1 + w := by
  have relation : 81 * u + 3 = 256 * w := by omega
  have residue : u % 256 = 237 := by omega
  have form : u = 237 + 256 * (u/256) := by omega
  rw [form,lower_prefix_affine]
  omega


/-- Two actual ordinary steps contract 1 + 4 * z to 1 + 3 * z. -/
theorem cycle_pair (z : ℕ) : shortcutStep^[2] (1 + 4 * z) = 1 + 3 * z := by
  have first : shortcutStep (1 + 4 * z) = 2 + 6 * z := odd_step (by omega) (by omega)
  have second : shortcutStep (2 + 6 * z) = 1 + 3 * z := even_step (by omega) (by omega)
  change shortcutStep (shortcutStep (1 + 4 * z)) = 1 + 3 * z
  rw [first,second]


/-- The contraction is uniform in both cycle count and unbounded cofactor. -/
theorem cycle_iterate (r w : ℕ) :
    shortcutStep^[2 * r] (1 + 4^r * w) = 1 + 3^r * w := by
  induction r generalizing w with
  | zero => simp
  | succ r ih =>
    have start : 1 + 4^(r + 1) * w = 1 + 4 * (4^r * w) := by rw [pow_succ]; ring
    rw [show 2 * (r + 1) = 2 * r + 2 by omega,iterate_add_apply,start,cycle_pair]
    rw [show 1 + 3 * (4^r * w) = 1 + 4^r * (3 * w) by ring,ih]
    rw [pow_succ]
    ring


/-- Exact closed form on the full deep binary mixed cone. -/
theorem lower_closed_form {u v : ℕ} (shape : 81 * u = 1 + 4 * v)
    (r w : ℕ) (depth : v + 1 = 2^(6 + 2 * r) * w) :
    shortcutStep^[8 + 2 * r] u = 1 + 3^r * w := by
  have power : (2:ℕ)^(6 + 2 * r) = 64 * 4^r := by
    rw [pow_add,pow_mul]
    norm_num
  have first := lower_prefix shape (show v + 1 = 64 * (4^r * w) by rw [depth,power]; ring)
  rw [Nat.add_comm 8 (2 * r),iterate_add_apply,first,cycle_iterate]

/-- The wallet multiplier used by the accepted synthetic - rank interval. -/
def price : ℕ := 38 * 1769481

/-- The scalar test includes the constant endpoint term and the source
intercept. It is strictly positive already at the smallest generic cofactor. -/
theorem strict_scalar :
    81 * price * (1 + 3^57) + 6 < 8 * 2^120 := by decide +kernel

/-- The same scalar test in the receiver's normalized cofactor. -/
theorem normalized_strict_scalar :
    27 * price * (1 + 3^58) + 2 < 128 * 4^58 := by decide +kernel

/-- A scalar inequality pays every positive cofactor, including the full
constant term of the endpoint. This lemma is independent of the constants. -/
theorem strict_budget_of_scalar {u v q C a d : ℕ}
    (shape : 81 * u = 1 + 4 * v) (depth : v + 1 = d * q) (positive : 0 < q)
    (scalar : 81 * C * (1 + a) + 6 < 8 * d) : C * (1 + a * q) < 2 * u := by
  have relation : 162 * u + 6 = 8 * d * q := by nlinarith only [shape,depth]
  have scaled := Nat.mul_lt_mul_of_pos_right scalar positive
  have constant : 81 * C + 6 ≤ (81 * C + 6) * q := Nat.le_mul_of_pos_right _ positive
  have intercept : 81 * C * (1 + a * q) + 6 ≤ (81 * C * (1 + a) + 6) * q := by
    calc
      81 * C * (1 + a * q) + 6  =  81 * C * a * q + (81 * C + 6) := by ring
      _  ≤  81 * C * a * q + (81 * C + 6) * q := Nat.add_le_add_left constant _
      _  =  (81 * C * (1 + a) + 6) * q := by ring
  have budget : 81 * (C * (1 + a * q)) < 81 * (2 * u) := by
    nlinarith only [relation,scaled,intercept]
  exact Nat.lt_of_mul_lt_mul_left budget

/-- Exact generic endpoint at every binary height at least 120. -/
theorem lower_closed_form_at_height {u v h W : ℕ}
    (shape : 81 * u = 1 + 4 * v) (height : 120 ≤ h) (depth : v + 1 = 2^h * W) :
    shortcutStep^[122] u = 1 + 3^57 * (2^(h - 120) * W) := by
  have exponent : 6 + 2 * 57 + (h - 120) = h := by omega
  have split : (2:ℕ)^h * W = 2^(6 + 2 * 57) * (2^(h - 120) * W) := by
    calc
      (2:ℕ)^h * W  =  2^(6 + 2 * 57 + (h - 120)) * W := by rw [exponent]
      _  =  2^(6 + 2 * 57) * (2^(h - 120) * W) := by rw [pow_add]; ring
  simpa only [show 8 + 2 * 57 = 122 by decide] using
    lower_closed_form shape 57 (2^(h - 120) * W) (depth.trans split)

/-- Strict 38L payment for the generic endpoint, uniformly in height and
cofactor. Positivity of the cofactor follows from the depth equation. -/
theorem lower_budget_at_height {u v h W : ℕ}
    (shape : 81 * u = 1 + 4 * v) (height : 120 ≤ h) (depth : v + 1 = 2^h * W) :
    price * (1 + 3^57 * (2^(h - 120) * W)) < 2 * u := by
  have exponent : 120 + (h - 120) = h := by omega
  have split : v + 1 = 2^120 * (2^(h - 120) * W) := by
    rw [depth, ← Nat.mul_assoc, ← pow_add,exponent]
  have positive : 0 < 2^(h - 120) * W := by
    apply Nat.pos_of_ne_zero
    intro zero
    rw [zero,Nat.mul_zero] at split
    omega
  exact strict_budget_of_scalar shape split positive strict_scalar

/-- Normalized receiver endpoint. Its cofactor z is one third of W. -/
theorem normalized_closed_form {u v h z : ℕ}
    (shape : 81 * u = 1 + 4 * v) (height : 120 ≤ h)
    (depth : v + 1 = 3 * 2^h * z) :
    shortcutStep^[122] u = 1 + 3^58 * (2^(h - 120) * z) := by
  have generic := lower_closed_form_at_height (W:=3 * z) shape height
    (show v + 1 = 2^h * (3 * z) by rw [depth]; ring)
  rw [generic]
  rw [show (3:ℕ)^58 = 3^57 * 3 by rw [pow_succ]]
  ring

theorem normalized_budget {u v h z : ℕ}
    (shape : 81 * u = 1 + 4 * v) (height : 120 ≤ h)
    (depth : v + 1 = 3 * 2^h * z) :
    price * (1 + 3^58 * (2^(h - 120) * z)) < 2 * u := by
  have generic := lower_budget_at_height (W:=3 * z) shape height
    (show v + 1 = 2^h * (3 * z) by rw [depth]; ring)
  have same : 1 + 3^57 * (2^(h - 120) * (3 * z)) = 1 + 3^58 * (2^(h - 120) * z) := by
    rw [show (3:ℕ)^58 = 3^57 * 3 by rw [pow_succ]]
    ring
  rwa [same] at generic

theorem label_iterate {P : ℕ  →  Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (n t : ℕ) : P n ↔ P (shortcutStep^[t] n) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The lower arm is paid by the strict synthetic - rank interval at the
original parent 2u. No comparison at a fresh parent is assumed. -/
theorem lower_paid_of_interval {P : ℕ  →  Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v h W : ℕ}
    (shape : 81 * u = 1 + 4 * v) (height : 120 ≤ h) (depth : v + 1 = 2^h * W)
    (interval : ∀ x : ℕ, 0 < x  →  price * x < 2 * u  →  (P x ↔ P 1)) :
    P u ↔ P 1 := by
  have labels := label_iterate hp u 122
  rw [lower_closed_form_at_height shape height depth] at labels
  exact labels.trans (interval _ (by positivity) (lower_budget_at_height shape height depth))

theorem normalized_lower_paid_of_interval {P : ℕ  →  Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v h z : ℕ}
    (shape : 81 * u = 1 + 4 * v) (height : 120 ≤ h) (depth : v + 1 = 3 * 2^h * z)
    (interval : ∀ x : ℕ, 0 < x  →  price * x < 2 * u  →  (P x ↔ P 1)) :
    P u ↔ P 1 :=
  lower_paid_of_interval (W:=3 * z) hp shape height
    (by rw [depth]; ring) interval

/-- A divisibility - only version covers the complete unbounded cone. -/
theorem lower_paid_of_dvd {P : ℕ  →  Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v h : ℕ}
    (shape : 81 * u = 1 + 4 * v) (height : 120 ≤ h) (depth : 2^h ∣ v + 1)
    (interval : ∀ x : ℕ, 0 < x  →  price * x < 2 * u  →  (P x ↔ P 1)) :
    P u ↔ P 1 := by
  obtain ⟨W,depth⟩ := depth
  exact lower_paid_of_interval hp shape height depth interval

theorem comparison_iff_upper {P : ℕ  →  Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v h : ℕ}
    (shape : 81 * u = 1 + 4 * v) (height : 120 ≤ h) (depth : 2^h ∣ v + 1)
    (interval : ∀ x : ℕ, 0 < x  →  price * x < 2 * u  →  (P x ↔ P 1)) :
    (P u ↔ P v)  ↔  (P v ↔ P 1) := by
  have paid := lower_paid_of_dvd hp shape height depth interval
  exact ⟨fun h => h.symm.trans paid,fun h => paid.trans h.symm⟩

#print axioms strict_scalar
#print axioms normalized_strict_scalar
#print axioms strict_budget_of_scalar
#print axioms lower_closed_form_at_height
#print axioms lower_budget_at_height
#print axioms normalized_closed_form
#print axioms normalized_budget
#print axioms lower_paid_of_interval
#print axioms lower_paid_of_dvd
#print axioms comparison_iff_upper
end VerifiedLower





/-!
Ordinary inverse receivers and a phase - free physical214 CRT subfamily.
The arbitrary odd/even visitor proof below follows the accepted private
CompensatedTwoBlockMerger.odd_even_visitor (canonical SHA8cfee9a4d5d1),
including its authorship/credit. Its full module exceeded the3GB local build
budget, so only the minimal ordinary helper proof is reproduced here.
The new specialization uses A^20(v), where A(x) = 4 * x + 1, and one inverse
block of175 odd steps followed by33 halvings. The divisor is explicit.
It gives an actual receiver of strict38 * 1769481 cost at ORIGINAL B = 2 * u,
without a companion phase or nonmerger premise. No full profile closes.
-/
namespace VerifiedReceiver
open Function
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

private theorem even_block (b y : ℕ) : shortcutStep^[b] (2^b * y) = y := by
  induction b with
  | zero => simp
  | succ b ih =>
    have he : Even (2^(b + 1) * y) := ⟨2^b * y,by rw [pow_succ];ring⟩
    have hs : shortcutStep (2^(b + 1) * y) = 2^b * y := by
      rw [shortcutStep,ite_eq_left he,pow_succ]
      rw [show 2^b * 2 * y = 2 * (2^b * y) by ring]
      omega
    rw [iterate_succ_apply,hs,ih]

def oddEvenVisitor (a b y : ℕ) : ℕ :=
  2 ^ a  *  ((2 ^ b  *  y  +  1) / 3 ^ a)  -  1

/-- Target integrality alone constructs a positive exact visitor with
an odd block followed by a halving block. The cofactor is not fixed. -/
private theorem odd_even_visitor {a b y : ℕ} (ha : 0  <  a)
    (hdiv : 3 ^ a  ∣  2 ^ b  *  y  +  1) :
    0  <  oddEvenVisitor a b y  ∧ 
    shortcutStep^[a  +  b] (oddEvenVisitor a b y)  =  y  ∧ 
    3 ^ a  *  (oddEvenVisitor a b y  +  1)  =  2 ^ a  *  (2 ^ b  *  y  +  1) := by
  let q := (2 ^ b  *  y  +  1) / 3 ^ a
  let z := oddEvenVisitor a b y
  have hq : 3 ^ a  *  q  =  2 ^ b  *  y  +  1 := Nat.mul_div_cancel' hdiv
  have hqp : 0  <  q := by
    apply Nat.pos_of_ne_zero
    intro hzero
    rw [hzero, mul_zero] at hq
    exact (Nat.succ_ne_zero _) hq.symm
  have hpow : 1  <  (2 : ℕ) ^ a := Nat.one_lt_two_pow ha.ne'
  have hprod : 1  <  2 ^ a  *  q := by
    have hh := Nat.le_mul_of_pos_right (2 ^ a) hqp
    omega
  have hzdef : z  =  2 ^ a  *  q  -  1 := rfl
  have hzplus : z  +  1  =  2 ^ a  *  q := by
    rw [hzdef]
    exact Nat.sub_add_cancel hprod.le
  have hz : 0  <  z := by
    rw [hzdef]
    exact Nat.sub_pos_of_lt hprod
  have ho : AllOddShortcutPrefix a z :=
    allOddShortcutPrefix_of_dvd_add_one ⟨q, hzplus⟩
  have hblock := shortcutIterate_add_one_of_allOdd ho
  rw [hzplus] at hblock
  have hodd : shortcutStep^[a] z  +  1  =  3 ^ a  *  q := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0  <  (2 : ℕ) ^ a)
    calc
      _  =  3 ^ a  *  (2 ^ a  *  q) := hblock
      _  =  _ := by ring
  have hodd' : shortcutStep^[a] z  =  2 ^ b  *  y := by omega
  have hmeet : shortcutStep^[a  +  b] z  =  y := by
    rw [Nat.add_comm, iterate_add_apply, hodd']
    exact even_block _ _
  refine ⟨hz, hmeet, ?_⟩
  rw [hzplus]
  calc
    _  =  2 ^ a  *  (3 ^ a  *  q) := by ring
    _  =  _ := congrArg (fun x => 2 ^ a  *  x) hq

/-- The compensation denominator for an a - odd, b - even inverse block. -/
def denominator (a b : ℕ) : ℕ := 3^a - 2^(a + b)
def offset (a : ℕ) : ℕ := 3^a - 2^a

theorem iterate_label {P : ℕ  →  Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {t x y : ℕ} (eqn : shortcutStep^[t] x = y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- Direct public client of the accepted arbitrary ordinary inverse visitor. -/
theorem inverse_visitor {a b y : ℕ} (ha : 0 < a)
    (divisor : 3^a  ∣  2^b * y + 1) :
    ∃ z : ℕ, 0 < z  ∧  shortcutStep^[a + b] z = y  ∧ 
      3^a * (z + 1) = 2^a * (2^b * y + 1) := by
  obtain ⟨positive,path,balance⟩ := odd_even_visitor ha divisor
  exact ⟨oddEvenVisitor a b y,positive,path,balance⟩

/-- One inverse block preserves the exact generalized compensated shift. -/
theorem inverse_step {a b y : ℕ} (ha : 0 < a) (gap : 2^(a + b) < 3^a)
    (divisor : 3^a  ∣  denominator a b * y + offset a) :
    ∃ z : ℕ, 0 < z  ∧  shortcutStep^[a + b] z = y  ∧ 
      3^a * (denominator a b * z + offset a) = 
        2^(a + b) * (denominator a b * y + offset a) := by
  have hD : denominator a b + 2^(a + b) = 3^a := Nat.sub_add_cancel gap.le
  have power_le : (2:ℕ)^a ≤ 2^(a + b) :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega)
  have hE : offset a + 2^a = 3^a := Nat.sub_add_cancel (power_le.trans gap.le)
  have sum : 3^a * (y + 1) = denominator a b * y + offset a + 2^a * (2^b * y + 1) := by
    calc
      _  =  3^a * y + 3^a := by ring
      _  =  (denominator a b + 2^(a + b)) * y + (offset a + 2^a) := by rw [hD,hE]
      _  =  _ := by rw [pow_add]; ring
  have difference := Nat.dvd_sub (dvd_mul_right (3^a) (y + 1)) divisor
  rw [sum,Nat.add_sub_cancel_left] at difference
  have coprime := Nat.Coprime.pow a a (by decide : Nat.Coprime 3 2)
  have direct : 3^a  ∣  2^b * y + 1 := coprime.dvd_of_dvd_mul_left difference
  obtain ⟨z,positive,path,balance⟩ := inverse_visitor ha direct
  have simple : 3^a * z + offset a = 2^(a + b) * y := by
    rw [pow_add]
    nlinarith only [balance,hE]
  refine ⟨z,positive,path,?_⟩
  calc
    _  =  denominator a b * (3^a * z + offset a) + 2^(a + b) * offset a := by
      rw [ ← hD]
      ring
    _  =  denominator a b * (2^(a + b) * y) + 2^(a + b) * offset a := by rw [simple]
    _  =  _ := by ring

/-- A square divisor gives two positive, legal inverse blocks automatically. -/
theorem two_block_ancestor {a b y : ℕ} (ha : 0 < a) (gap : 2^(a + b) < 3^a)
    (divisor : (3^a)^2  ∣  denominator a b * y + offset a) :
    ∃ z : ℕ, 0 < z  ∧  shortcutStep^[2 * (a + b)] z = y  ∧ 
      (3^a)^2 * (denominator a b * z + offset a) = 
        (2^(a + b))^2 * (denominator a b * y + offset a) := by
  have first_divisor : 3^a  ∣  denominator a b * y + offset a :=
    dvd_trans (by exact ⟨3^a,by ring⟩) divisor
  obtain ⟨m,positive_m,path_m,balance_m⟩ := inverse_step ha gap first_divisor
  obtain ⟨q,hq⟩ := divisor
  have equality : 3^a * (denominator a b * m + offset a) = 
      3^a * (3^a * (2^(a + b) * q)) := by rw [balance_m,hq]; ring
  have second_divisor : 3^a  ∣  denominator a b * m + offset a :=
    ⟨2^(a + b) * q,Nat.eq_of_mul_eq_mul_left (by positivity) equality⟩
  obtain ⟨z,positive_z,path_z,balance_z⟩ := inverse_step ha gap second_divisor
  have path : shortcutStep^[2 * (a + b)] z = y := by
    rw [show 2 * (a + b) = (a + b) + (a + b) by omega,iterate_add_apply,path_z,path_m]
  refine ⟨z,positive_z,path,?_⟩
  calc
    _  =  3^a * (3^a * (denominator a b * z + offset a)) := by ring
    _  =  3^a * (2^(a + b) * (denominator a b * m + offset a)) := by rw [balance_z]
    _  =  2^(a + b) * (3^a * (denominator a b * m + offset a)) := by ring
    _  =  2^(a + b) * (2^(a + b) * (denominator a b * y + offset a)) := by rw [balance_m]
    _  =  _ := by ring


def sibling (k v : ℕ) : ℕ := (fun x : ℕ => 4 * x + 1)^[k] v

theorem sibling_zero (v : ℕ) : sibling 0 v = v := rfl
theorem sibling_succ (k v : ℕ) : sibling (k + 1) v = 4 * sibling k v + 1 := by
  simp only [sibling,iterate_succ_apply']

theorem sibling_odd (k v : ℕ) (odd : v % 2 = 1) : (sibling k v) % 2 = 1 := by
  cases k with
  | zero => simpa only [sibling_zero] using odd
  | succ k => rw [sibling_succ]; omega

/-- Classical ordinary sibling identity, with the accepted source's proof. -/
private theorem sibling_step {x : ℕ} (hx : ¬Even x) :
    shortcutStep^[3] (4 * x + 1) = shortcutStep x := by
  rw [Nat.even_iff] at hx
  let q := x/2
  have hshape : x = 2 * q + 1 := by dsimp [q];omega
  have hs : 4 * x + 1 = 5 + 2^3 * q := by rw [hshape];norm_num;ring
  rw [hs,shortcutIterate_add_pow,
    show shortcutStep^[3] 5 = 2 by decide +kernel,
    show shortcutSlope 3 5 = 3 by decide +kernel]
  have hxo : ¬Even x := by rw [Nat.even_iff];exact hx
  rw [shortcutStep,ite_eq_right hxo,hshape]
  omega

/-- All sibling depths coalesce by ordinary steps, for every odd source. -/
theorem sibling_coalesces (k v : ℕ) (odd : v % 2 = 1) :
    shortcutStep^[2 * k + 1] (sibling k v) = shortcutStep v := by
  induction k with
  | zero => simp only [sibling_zero,Nat.mul_zero,zero_add,iterate_one]
  | succ k ih =>
    have h := sibling_step (x:=sibling k v) (by
      rw [Nat.even_iff]
      have parity := sibling_odd k v odd
      omega)
    calc
      _  =  shortcutStep^[2 * k] (shortcutStep^[3] (4 * sibling k v + 1)) := by
        rw [ ← iterate_add_apply,sibling_succ]
        congr 1
      _  =  shortcutStep^[2 * k] (shortcutStep (sibling k v)) := by rw [h]
      _  =  shortcutStep^[2 * k + 1] (sibling k v) := by rw [iterate_add_apply]; rfl
      _  =  _ := ih

theorem sibling_balance (k v : ℕ) : 3 * sibling k v + 1 = 4^k * (3 * v + 1) := by
  induction k with
  | zero => simp only [sibling_zero,pow_zero,one_mul]
  | succ k ih => rw [sibling_succ,pow_succ]; nlinarith only [ih]

/-- The exact affine intercept is retained in the physical - parent formula. -/
theorem upper_parent_identity {u v : ℕ} (shape : 81 * u = 1 + 4 * v) :
    sibling 20 v = 11132555231232 * (2 * u) + 91625968981 := by
  have balance := sibling_balance 20 v
  norm_num at balance
  omega

def price : ℕ := 38 * 1769481

/-- The negative inverse intercept supplies a strict inequality, uniformly. -/
theorem inverse_intercept :
    (2:ℕ)^208 * 91625968981 + 2^175 < 3^175 := by decide +kernel

theorem receiver_price_constant : price * 81 * 2^245 < 3^175 := by decide +kernel

/-- Strict fee bound from the exact single - block balance, at the original B. -/
theorem receiver_budget {u v z : ℕ} (shape : 81 * u = 1 + 4 * v)
    (balance : 3^175 * (z + 1) = 2^175 * (2^33 * sibling 20 v + 1)) :
    price * z < 2 * u := by
  have identity := upper_parent_identity shape
  have contraction : 3^175 * z < 81 * 2^245 * (2 * u) := by
    rw [identity] at balance
    have intercept := inverse_intercept
    norm_num at balance intercept ⊢
    nlinarith only [balance,intercept]
  have scaled : 3^175 * (price * z) < 3^175 * (2 * u) := by
    calc
      _  =  price * (3^175 * z) := by ring
      _  <  price * (81 * 2^245 * (2 * u)) :=
        Nat.mul_lt_mul_of_pos_left contraction (by decide : 0 < price)
      _  =  (price * 81 * 2^245) * (2 * u) := by ring
      _  ≤  3^175 * (2 * u) := Nat.mul_le_mul_right _ receiver_price_constant.le
  exact Nat.lt_of_mul_lt_mul_left scaled

/-- A positive, affordable upper receiver from one actual arithmetic divisor.
No binary phase, convergence, or nonmerger hypothesis is needed. -/
theorem upper_receiver {P : ℕ  →  Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v : ℕ}
    (shape : 81 * u = 1 + 4 * v) (odd : v % 2 = 1)
    (divisor : 3^175  ∣  2^33 * sibling 20 v + 1) :
    ∃ z : ℕ, 0 < z  ∧  shortcutStep^[249] z = shortcutStep v  ∧ 
      (P z ↔ P v)  ∧  price * z < 2 * u := by
  obtain ⟨z,positive,path,balance⟩ := inverse_visitor (by decide : 0 < 175) divisor
  have coalescence := sibling_coalesces 20 v odd
  have final_path : shortcutStep^[249] z = shortcutStep v := by
    rw [show 249 = 41 + 208 by decide,iterate_add_apply]
    rw [show 175 + 33 = 208 by decide] at path
    rw [path]
    exact coalescence
  have labels : P z ↔ P v :=
    (iterate_label hp final_path).trans (hp v).symm
  exact ⟨z,positive,final_path,labels,receiver_budget shape balance⟩

/-- Upper agreement consumes only an explicitly supplied original - B interval. -/
theorem upper_paid_of_interval {P : ℕ  →  Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v : ℕ}
    (shape : 81 * u = 1 + 4 * v) (odd : v % 2 = 1)
    (divisor : 3^175  ∣  2^33 * sibling 20 v + 1)
    (interval : ∀ x : ℕ, 0 < x  →  price * x < 2 * u  →  (P x ↔ P 1)) :
    P v ↔ P 1 := by
  obtain ⟨z,positive,_,labels,cash⟩ := upper_receiver hp shape odd divisor
  exact labels.symm.trans (interval z positive cash)

#print axioms inverse_visitor
#print axioms inverse_step
#print axioms two_block_ancestor
#print axioms sibling_coalesces
#print axioms sibling_balance
#print axioms upper_parent_identity
#print axioms inverse_intercept
#print axioms receiver_price_constant
#print axioms receiver_budget
#print axioms upper_receiver
#print axioms upper_paid_of_interval
end VerifiedReceiver



/-! Whole - residue - family integrality for the p175,b33,k20 upper receiver.

The affine lift is A(x) = 4x + 1, applied directly to v twenty times. The exact
residue condition is on s = 2^h * w, where v + 1 = 3s. Every member of that residue
class supplies the full inverse - block divisor 3^175. All constants are
checked by the kernel, and no single cofactor is selected in the proof.
-/
namespace VerifiedResidue
open Function
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

def modulus : ℕ := 3^174
def residue : ℕ :=
  101601605655587901127999189198940282383584692848892564731614819416898902256686374390
def quotientBase : ℕ := 9183155399277983015107
def lift (v : ℕ) : ℕ := (fun x : ℕ => 4 * x + 1)^[20] v

theorem modulus_value : modulus = 
    104495676331778315966103878903450701989608781073244439950619431748912396904023371769 := by
  decide +kernel

theorem residue_lt_modulus : residue < modulus := by decide +kernel

/-- The finite CRT coefficient check, including its full intercept. -/
theorem residue_balance :
    2^73 * residue = 2098829547943018976597 + modulus * quotientBase := by
  decide +kernel

theorem residue_mod_243 : residue % 243 = 34 := by decide +kernel
theorem residue_mod_729 : residue % 729 = 520 := by decide +kernel

/-- Exact affine balance of every iterate of A. -/
theorem affine_lift_balance (k v : ℕ) :
    3 * ((fun x : ℕ => 4 * x + 1)^[k] v) + 1 = 4^k * (3 * v + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply',pow_succ]
    nlinarith only [ih]

theorem lift_balance {v s : ℕ} (shape : v + 1 = 3 * s) :
    lift v + 733007751851 = 3 * 2^40 * s := by
  have balance := affine_lift_balance 20 v
  change 3 * lift v + 1 = 4^20 * (3 * v + 1) at balance
  norm_num at balance ⊢
  nlinarith only [balance,shape]

/-- The complete residue progression gives an explicit exact quotient,
uniformly in its unrestricted progression parameter q. -/
theorem inverse_numerator {s y q : ℕ}
    (affine : y + 733007751851 = 3 * 2^40 * s)
    (progression : s = residue + modulus * q) :
    2^33 * y + 1 = 3^175 * (quotientBase + 2^73 * q) := by
  norm_num [residue,modulus,quotientBase] at affine progression ⊢
  nlinarith only [affine,progression]

/-- A remainder condition supplies the exact progression parameter s/M. -/
theorem progression_of_mod {s : ℕ} (member : s % modulus = residue) :
    s = residue + modulus * (s/modulus) := by
  have decomposition := Nat.mod_add_div s modulus
  rw [member] at decomposition
  exact decomposition.symm

theorem inverse_divisibility_of_mod {s y : ℕ}
    (affine : y + 733007751851 = 3 * 2^40 * s)
    (member : s % modulus = residue) : 3^175 ∣ 2^33 * y + 1 := by
  exact ⟨quotientBase + 2^73 * (s/modulus),inverse_numerator affine (progression_of_mod member)⟩

/-- The actual twenty - fork target is integral for the inverse block at
every height and every cofactor satisfying the stated residue condition. -/
theorem actual_inverse_divisibility {v h w : ℕ}
    (shape : v + 1 = 3 * 2^h * w)
    (member : (2^h * w) % modulus = residue) :
    3^175 ∣ 2^33 * lift v + 1 := by
  apply inverse_divisibility_of_mod
  · exact lift_balance (by simpa only [Nat.mul_assoc] using shape)
  · exact member

/-- All family parameters at positive height give genuine profile - 214
parents, as soon as the mixed - arm shape is imposed. No extra mod - 4 phase
condition on w is needed for this direct receiver. -/
theorem actual_parent_profile {u v h w : ℕ}
    (shape : 81 * u = 1 + 4 * v) (depth : v + 1 = 3 * 2^h * w) (height : 1 ≤ h)
    (member : (2^h * w) % modulus = residue) : (2 * u) % 144 = 10 := by
  have divides : 243 ∣ modulus := by
    exact pow_dvd_pow 3 (by decide : 5 ≤ 174)
  have small := Nat.mod_mod_of_dvd (2^h * w) divides
  rw [member,residue_mod_243] at small
  have small' : (2^h * w) % 243 = 34 := small.symm
  have even : (2^h * w) % 2 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_trans (pow_dvd_pow 2 height) (dvd_mul_right (2^h) w)
  have depth' : v + 1 = 3 * (2^h * w) := by simpa only [Nat.mul_assoc] using depth
  have relation : 27 * u + 1 = 4 * (2^h * w) := by nlinarith only [shape,depth']
  clear shape depth depth' height divides member small
  omega

theorem actual_parent_positive {u v h w : ℕ}
    (shape : 81 * u = 1 + 4 * v) (depth : v + 1 = 3 * 2^h * w) (height : 1 ≤ h)
    (member : (2^h * w) % modulus = residue) : 0 < 2 * u := by
  have profile := actual_parent_profile shape depth height member
  omega

#print axioms residue_balance
#print axioms inverse_numerator
#print axioms inverse_divisibility_of_mod
#print axioms actual_inverse_divisibility
#print axioms actual_parent_profile
end VerifiedResidue



/-!
A second phase - free mixed upper receiver, with a single p94,b6 block.
The free ordinary predecessor2 * s - 1 maps to v when v + 1 = 3 * s; ten sibling
lifts cost twenty further clocks. General inverse dynamics are imported
from the frozen compensated receiver. The exact divisor remains explicit
for the separate CRT client. No height, phase or nonmerger premise is used.
Every endpoint has strict38 * 1769481 cost at its ORIGINAL parent B = 2 * u.
-/
namespace VerifiedPredecessorReceiver
open Function
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

abbrev price : ℕ := VerifiedReceiver.price

def predecessor (s : ℕ) : ℕ := 2 * s - 1
def lift (s : ℕ) : ℕ := VerifiedReceiver.sibling 10 (predecessor s)

theorem predecessor_step {v s : ℕ} (normalized : v + 1 = 3 * s) :
    shortcutStep (predecessor s) = v := by
  have positive : 0 < s := by omega
  have odd : ¬Even (2 * s - 1) := by rw [Nat.even_iff]; omega
  unfold predecessor
  rw [shortcutStep,ite_eq_right odd]
  omega

/-- Ten sibling lifts coalesce with the actual predecessor's next value v. -/
theorem lift_coalesces {v s : ℕ} (normalized : v + 1 = 3 * s) :
    shortcutStep^[21] (lift s) = v := by
  have positive : 0 < s := by omega
  have odd : (predecessor s) % 2 = 1 := by unfold predecessor; omega
  have path := VerifiedReceiver.sibling_coalesces 10 (predecessor s) odd
  exact path.trans (predecessor_step normalized)

/-- The affine lift identity used by the independent CRT client. -/
theorem lift_affine {s : ℕ} (positive : 0 < s) : lift s + 699051 = 2^21 * s := by
  have balance := VerifiedReceiver.sibling_balance 10 (predecessor s)
  change 3 * lift s + 1 = 4^10 * (3 * predecessor s + 1) at balance
  have pred : predecessor s + 1 = 2 * s := by unfold predecessor; omega
  norm_num at balance ⊢
  omega

/-- Exact physical - parent identity, with its negative intercept retained. -/
theorem lift_parent_identity {u v s : ℕ} (shape : 81 * u = 1 + 4 * v)
    (normalized : v + 1 = 3 * s) : lift s + 174763 = 7077888 * (2 * u) := by
  have positive : 0 < s := by omega
  have affine := lift_affine positive
  norm_num at affine
  omega

theorem lift_parent_bound {u v s : ℕ} (shape : 81 * u = 1 + 4 * v)
    (normalized : v + 1 = 3 * s) : lift s < 7077888 * (2 * u) := by
  have identity := lift_parent_identity shape normalized
  omega

/-- A strict contraction already follows before the negative lift intercept. -/
theorem inverse_contraction {y z : ℕ}
    (balance : 3^94 * (z + 1) = 2^94 * (2^6 * y + 1)) : 3^94 * z < 2^100 * y := by
  have scalar : (2:ℕ)^94 < 3^94 := by decide +kernel
  norm_num at balance scalar ⊢
  nlinarith only [balance,scalar]

/-- Equivalent to27 * (38L) * 2^118 < 3^94. -/
theorem receiver_price_constant : price * 2^100 * 7077888 < 3^94 := by decide +kernel

/-- Every actual inverse endpoint is strictly affordable at original B = 2 * u. -/
theorem receiver_budget {u v s z : ℕ} (shape : 81 * u = 1 + 4 * v)
    (normalized : v + 1 = 3 * s)
    (balance : 3^94 * (z + 1) = 2^94 * (2^6 * lift s + 1)) : price * z < 2 * u := by
  have contraction := inverse_contraction balance
  have bound := lift_parent_bound shape normalized
  have price_positive : 0 < price := by decide
  have scaled : 3^94 * (price * z) < 3^94 * (2 * u) := by
    calc
      _  =  price * (3^94 * z) := by ring
      _  <  price * (2^100 * lift s) := Nat.mul_lt_mul_of_pos_left contraction price_positive
      _  <  price * (2^100 * (7077888 * (2 * u))) :=
        Nat.mul_lt_mul_of_pos_left
          (Nat.mul_lt_mul_of_pos_left bound (by positivity)) price_positive
      _  =  (price * 2^100 * 7077888) * (2 * u) := by ring
      _  ≤  3^94 * (2 * u) := Nat.mul_le_mul_right _ receiver_price_constant.le
  exact Nat.lt_of_mul_lt_mul_left scaled

/-- A positive strict - price upper receiver under one explicit3 - adic divisor. -/
theorem upper_receiver {P : ℕ  →  Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v s : ℕ}
    (shape : 81 * u = 1 + 4 * v) (normalized : v + 1 = 3 * s)
    (divisor : 3^94  ∣  2^6 * lift s + 1) :
    ∃ z : ℕ, 0 < z  ∧  shortcutStep^[121] z = v  ∧  (P z ↔ P v)  ∧  price * z < 2 * u := by
  obtain ⟨z,positive,path,balance⟩ :=
    VerifiedReceiver.inverse_visitor (by decide : 0 < 94) divisor
  have final_path : shortcutStep^[121] z = v := by
    rw [show 121 = 21 + 100 by decide,iterate_add_apply]
    rw [show 94 + 6 = 100 by decide] at path
    rw [path]
    exact lift_coalesces normalized
  exact ⟨z,positive,final_path,
    VerifiedReceiver.iterate_label hp final_path,
    receiver_budget shape normalized balance⟩

/-- The final upper client uses only the interval at its original parent. -/
theorem upper_paid_of_interval {P : ℕ  →  Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v s : ℕ}
    (shape : 81 * u = 1 + 4 * v) (normalized : v + 1 = 3 * s)
    (divisor : 3^94  ∣  2^6 * lift s + 1)
    (interval : ∀ x : ℕ, 0 < x  →  price * x < 2 * u  →  (P x ↔ P 1)) :
    P v ↔ P 1 := by
  obtain ⟨z,positive,_,labels,cash⟩ := upper_receiver hp shape normalized divisor
  exact labels.symm.trans (interval z positive cash)

#print axioms predecessor_step
#print axioms lift_coalesces
#print axioms lift_affine
#print axioms lift_parent_identity
#print axioms lift_parent_bound
#print axioms inverse_contraction
#print axioms receiver_price_constant
#print axioms receiver_budget
#print axioms upper_receiver
#print axioms upper_paid_of_interval
end VerifiedPredecessorReceiver



/-!
A generic strict - price ordinary receiver from the source16 * B - 3.
For every physical relation81 * B = 2 + 8 * v, the source4 * B - 1 visits v in
five shortcut steps, and its ordinary sibling16 * B - 3 visits v in seven.
Any positive inverse odd length p and halving count b then give an actual
upper receiver, provided the displayed divisor and scalar fee hold. This
unifies the old b1 receiver and the new p64,b7 specialization. No height,
binary phase, nonmerger or convergence hypothesis is used. The final
interval is explicit at the ORIGINAL physical parent B.
-/
namespace VerifiedSourceReceiver
open Function
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

abbrev price : ℕ := VerifiedReceiver.price

def lift (B : ℕ) : ℕ := 16 * B - 3

private theorem even_step {x y : ℕ} (even : x % 2 = 0) (eqn : x = 2 * y) :
    shortcutStep x = y := by
  have he : Even x := Nat.even_iff.mpr even
  rw [shortcutStep,ite_eq_left he]
  omega

private theorem odd_step {x y : ℕ} (odd : x % 2 = 1) (eqn : 3 * x + 1 = 2 * y) :
    shortcutStep x = y := by
  have he : ¬Even x := by rw [Nat.even_iff]; omega
  rw [shortcutStep,ite_eq_right he]
  omega

/-- The complete affine five - step source trace; there is no cofactor bound. -/
theorem source_affine (j : ℕ) : shortcutStep^[5] (7 + 32 * j) = 20 + 81 * j := by
  have h1 : shortcutStep (7 + 32 * j) = 11 + 48 * j := odd_step (by omega) (by omega)
  have h2 : shortcutStep (11 + 48 * j) = 17 + 72 * j := odd_step (by omega) (by omega)
  have h3 : shortcutStep (17 + 72 * j) = 26 + 108 * j := odd_step (by omega) (by omega)
  have h4 : shortcutStep (26 + 108 * j) = 13 + 54 * j := even_step (by omega) (by omega)
  have h5 : shortcutStep (13 + 54 * j) = 20 + 81 * j := odd_step (by omega) (by omega)
  change shortcutStep (shortcutStep (shortcutStep (shortcutStep
    (shortcutStep (7 + 32 * j))))) = 20 + 81 * j
  rw [h1,h2,h3,h4,h5]

/-- Every physical parent has the exact ordinary source4 * B - 1 → v. -/
theorem source_trace {B v : ℕ} (shape : 81 * B = 2 + 8 * v) :
    shortcutStep^[5] (4 * B - 1) = v := by
  have residue : B % 8 = 2 := by omega
  have form : B = 2 + 8 * (B/8) := by omega
  have lower : 4 * B - 1 = 7 + 32 * (B/8) := by omega
  have upper : v = 20 + 81 * (B/8) := by omega
  rw [lower,upper]
  exact source_affine _

/-- One ordinary sibling lift replaces the five - step source by a seven - step one. -/
theorem lift_coalesces {B v : ℕ} (shape : 81 * B = 2 + 8 * v) :
    shortcutStep^[7] (lift B) = v := by
  have positive : 0 < B := by omega
  have odd : (4 * B - 1) % 2 = 1 := by omega
  have sibling := VerifiedReceiver.sibling_coalesces 1 (4 * B - 1) odd
  have source := source_trace shape
  have identity : lift B = VerifiedReceiver.sibling 1 (4 * B - 1) := by
    rw [VerifiedReceiver.sibling_succ,
      VerifiedReceiver.sibling_zero]
    unfold lift
    omega
  calc
    _  =  shortcutStep^[4] (shortcutStep^[3] (lift B)) := by rw [ ← iterate_add_apply]
    _  =  shortcutStep^[4] (shortcutStep (4 * B - 1)) := by rw [identity,sibling]
    _  =  shortcutStep^[5] (4 * B - 1) := (iterate_succ_apply (f:=shortcutStep) 4 (4 * B - 1)).symm
    _  =  _ := source

/-- Every positive inverse odd length strictly contracts its unshifted input. -/
theorem inverse_contraction {p b y z : ℕ} (positive : 0 < p)
    (balance : 3^p * (z + 1) = 2^p * (2^b * y + 1)) : 3^p * z < 2^(p + b) * y := by
  have scalar : (2:ℕ)^p < 3^p := Nat.pow_lt_pow_left (by decide : 2 < 3) positive.ne'
  rw [pow_add]
  nlinarith only [balance,scalar]

/-- The stated scalar fee suffices for a strict original - parent budget,
including C = 0. The affine source's full negative intercept is retained. -/
theorem receiver_budget {B v p b C z : ℕ} (shape : 81 * B = 2 + 8 * v)
    (positive : 0 < p) (fee : C * 2^(p + b + 4) ≤ 3^p)
    (balance : 3^p * (z + 1) = 2^p * (2^b * lift B + 1)) : C * z < B := by
  have parent_positive : 0 < B := by
    have physical : 81 * B = 2 + 8 * v := shape
    omega
  by_cases zero : C = 0
  · simpa only [zero,Nat.zero_mul] using parent_positive
  · have price_positive : 0 < C := Nat.pos_of_ne_zero zero
    have contraction := inverse_contraction positive balance
    have bound : lift B < 16 * B := by unfold lift; omega
    have scaled : 3^p * (C * z) < 3^p * B := by
      calc
        _  =  C * (3^p * z) := by ring
        _  <  C * (2^(p + b) * lift B) := Nat.mul_lt_mul_of_pos_left contraction price_positive
        _  <  C * (2^(p + b) * (16 * B)) :=
          Nat.mul_lt_mul_of_pos_left
            (Nat.mul_lt_mul_of_pos_left bound (by positivity)) price_positive
        _  =  (C * 2^(p + b + 4)) * B := by rw [pow_add (2:ℕ) (p + b) 4]; norm_num; ring
        _  ≤  3^p * B := Nat.mul_le_mul_right B fee
    exact Nat.lt_of_mul_lt_mul_left scaled

/-- General source receiver: exact ordinary visit, label transport and strict
fee all follow from the actual divisor and the scalar compensation bound. -/
theorem upper_receiver {P : ℕ  →  Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B v p b C : ℕ}
    (shape : 81 * B = 2 + 8 * v) (positive : 0 < p)
    (divisor : 3^p  ∣  2^b * lift B + 1) (fee : C * 2^(p + b + 4) ≤ 3^p) :
    ∃ z : ℕ, 0 < z  ∧  shortcutStep^[p + b + 7] z = v  ∧  (P z ↔ P v)  ∧  C * z < B := by
  obtain ⟨z,positive_z,path,balance⟩ :=
    VerifiedReceiver.inverse_visitor positive divisor
  have final_path : shortcutStep^[p + b + 7] z = v := by
    rw [show p + b + 7 = 7 + (p + b) by omega,iterate_add_apply,path]
    exact lift_coalesces shape
  exact ⟨z,positive_z,final_path,
    VerifiedReceiver.iterate_label hp final_path,
    receiver_budget shape positive fee balance⟩

/-- The final generic client consumes only its original - parent strict interval. -/
theorem upper_paid_of_interval {P : ℕ  →  Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B v p b C : ℕ}
    (shape : 81 * B = 2 + 8 * v) (positive : 0 < p)
    (divisor : 3^p  ∣  2^b * lift B + 1) (fee : C * 2^(p + b + 4) ≤ 3^p)
    (interval : ∀ x : ℕ, 0 < x  →  C * x < B  →  (P x ↔ P 1)) : P v ↔ P 1 := by
  obtain ⟨z,positive_z,_,labels,cash⟩ := upper_receiver hp shape positive divisor fee
  exact labels.symm.trans (interval z positive_z cash)

/-- The new p64,b7 specialization pays the actual strict38L interval fee. -/
theorem fee64_7 : price * 2^(64 + 7 + 4) ≤ 3^64 := by decide +kernel

theorem upper_receiver64_7 {P : ℕ  →  Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B v : ℕ}
    (shape : 81 * B = 2 + 8 * v) (divisor : 3^64  ∣  2^7 * lift B + 1) :
    ∃ z : ℕ, 0 < z  ∧  shortcutStep^[78] z = v  ∧  (P z ↔ P v)  ∧  price * z < B := by
  exact upper_receiver (p:=64) (b:=7) (C:=price) hp shape (by decide : 0 < 64) divisor fee64_7

theorem upper_paid64_7_of_interval {P : ℕ  →  Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B v : ℕ}
    (shape : 81 * B = 2 + 8 * v) (divisor : 3^64  ∣  2^7 * lift B + 1)
    (interval : ∀ x : ℕ, 0 < x  →  price * x < B  →  (P x ↔ P 1)) : P v ↔ P 1 :=
  upper_paid_of_interval hp shape (by decide : 0 < 64) divisor fee64_7 interval

/-- Physical u/v adapter; the interval remains at exactly original B = 2 * u. -/
theorem physical_upper_paid64_7_of_interval {P : ℕ  →  Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v : ℕ}
    (shape : 81 * u = 1 + 4 * v) (divisor : 3^64  ∣  2^7 * lift (2 * u) + 1)
    (interval : ∀ x : ℕ, 0 < x  →  price * x < 2 * u  →  (P x ↔ P 1)) : P v ↔ P 1 :=
  upper_paid64_7_of_interval hp (by nlinarith only [shape]) divisor interval

#print axioms source_affine
#print axioms source_trace
#print axioms lift_coalesces
#print axioms inverse_contraction
#print axioms receiver_budget
#print axioms upper_receiver
#print axioms upper_paid_of_interval
#print axioms fee64_7
#print axioms upper_receiver64_7
#print axioms upper_paid64_7_of_interval
#print axioms physical_upper_paid64_7_of_interval
end VerifiedSourceReceiver



/-! Complete CRT family for the p94,b6 direct - predecessor receiver.

At s = 2^h * w, v = 3s - 1, the free ordinary predecessor is2s - 1.
The lift A^[10](2s - 1) has a full inverse - block divisor on this entire
residue class. No phase condition modulo4 or single selected cofactor is
used. This module does not assume an inverse - visitor law or an interval.
-/
namespace VerifiedResidue94
open Function
set_option maxHeartbeats 200000
set_option maxRecDepth 10000

def modulus : ℕ := 3^94
def residue : ℕ := 394053761132735880375268741259610702456007222
def quotientBase : ℕ := 74811337
def lift (s : ℕ) : ℕ := (fun x : ℕ => 4 * x + 1)^[10] (2 * s - 1)

theorem modulus_value : modulus = 706965049015104706497203195837614914543357369 := by
  decide +kernel

theorem residue_lt_modulus : residue < modulus := by decide +kernel

/-- The full finite coefficient identity used in the arbitrary - cofactor
proof below, with its exact intercept retained. -/
theorem residue_balance :
    2^27 * residue = 44739263 + modulus * quotientBase := by decide +kernel

theorem residue_mod_243 : residue % 243 = 34 := by decide +kernel
theorem residue_mod_729 : residue % 729 = 34 := by decide +kernel

theorem affine_lift_balance (k x : ℕ) :
    3 * ((fun x : ℕ => 4 * x + 1)^[k] x) + 1 = 4^k * (3 * x + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply',pow_succ]
    nlinarith only [ih]

theorem lift_balance {s : ℕ} (positive : 0 < s) :
    lift s + 699051 = 2^21 * s := by
  have balance := affine_lift_balance 10 (2 * s - 1)
  have predecessor : 2 * s - 1 + 1 = 2 * s := by omega
  change 3 * lift s + 1 = 4^10 * (3 * (2 * s - 1) + 1) at balance
  norm_num at balance ⊢
  nlinarith only [balance,predecessor]

/-- Every progression parameter q supplies an explicit exact quotient. -/
theorem inverse_numerator {s y q : ℕ}
    (affine : y + 699051 = 2^21 * s)
    (progression : s = residue + modulus * q) :
    2^6 * y + 1 = 3^94 * (quotientBase + 2^27 * q) := by
  norm_num [residue,modulus,quotientBase] at affine progression ⊢
  nlinarith only [affine,progression]

theorem progression_of_mod {s : ℕ} (member : s % modulus = residue) :
    s = residue + modulus * (s/modulus) := by
  have decomposition := Nat.mod_add_div s modulus
  rw [member] at decomposition
  exact decomposition.symm

theorem inverse_divisibility_of_mod {s y : ℕ}
    (affine : y + 699051 = 2^21 * s)
    (member : s % modulus = residue) : 3^94 ∣ 2^6 * y + 1 := by
  exact ⟨quotientBase + 2^27 * (s/modulus),inverse_numerator affine (progression_of_mod member)⟩

/-- The actual ten - sibling target is integral for the entire inverse block
at every height and cofactor satisfying this one residue condition. -/
theorem actual_inverse_divisibility {h w : ℕ}
    (positive : 0 < 2^h * w)
    (member : (2^h * w) % modulus = residue) :
    3^94 ∣ 2^6 * lift (2^h * w) + 1 :=
  inverse_divisibility_of_mod (lift_balance positive) member

/-- The cofactor condition describes actual profile214 parents; there is
no additional restriction on the binary phase of w. -/
theorem actual_parent_profile {u v h w : ℕ}
    (shape : 81 * u = 1 + 4 * v) (depth : v + 1 = 3 * 2^h * w) (height : 1 ≤ h)
    (member : (2^h * w) % modulus = residue) : (2 * u) % 144 = 10 := by
  have divides : 243 ∣ modulus := by
    exact pow_dvd_pow 3 (by decide : 5 ≤ 94)
  have small := Nat.mod_mod_of_dvd (2^h * w) divides
  rw [member,residue_mod_243] at small
  have small' : (2^h * w) % 243 = 34 := small.symm
  have even : (2^h * w) % 2 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_trans (pow_dvd_pow 2 height) (dvd_mul_right (2^h) w)
  have depth' : v + 1 = 3 * (2^h * w) := by simpa only [Nat.mul_assoc] using depth
  have relation : 27 * u + 1 = 4 * (2^h * w) := by nlinarith only [shape,depth']
  clear shape depth depth' height divides member small
  omega

theorem actual_parent_positive {u v h w : ℕ}
    (shape : 81 * u = 1 + 4 * v) (depth : v + 1 = 3 * 2^h * w) (height : 1 ≤ h)
    (member : (2^h * w) % modulus = residue) : 0 < 2 * u := by
  have profile := actual_parent_profile shape depth height member
  omega

#print axioms residue_balance
#print axioms lift_balance
#print axioms inverse_numerator
#print axioms inverse_divisibility_of_mod
#print axioms actual_inverse_divisibility
#print axioms actual_parent_profile
end VerifiedResidue94



/-! Whole CRT integrality for the ordinary - source receiver p64,b7.

The source is4B - 1, its sibling is16B - 3, and the divisor is3^64.
The equivalent normalized mixed - cone condition is s = R mod3^67, where
27B + 2 = 8s. Every unrestricted progression parameter has an explicit exact
quotient; no orbit rule, interval, binary phase, or single cofactor is
assumed in the arithmetic proof.
-/
namespace VerifiedResidue67
set_option maxHeartbeats 200000
set_option maxRecDepth 10000

def modulus : ℕ := 3^67
def residue : ℕ := 25355902366072400389483593003226
def quotientBase : ℕ := 4481
def parentModulus : ℕ := 3^64
def parentResidue : ℕ := 645492319732723294234996044616
def lift (B : ℕ) : ℕ := 16 * B - 3

theorem modulus_value : modulus = 92709463147897837085761925410587 := by decide +kernel
theorem parent_modulus_value : parentModulus = 3433683820292512484657849089281 := by decide +kernel
theorem residue_lt_modulus : residue < modulus := by decide +kernel
theorem parent_residue_lt : parentResidue < parentModulus := by decide +kernel

theorem residue_balance : 2^14 * residue = 14437 + modulus * quotientBase := by decide +kernel
theorem parent_residue_balance : 2^11 * parentResidue = 383 + parentModulus * 385 := by decide +kernel
theorem residue_mod_243 : residue % 243 = 34 := by decide +kernel
theorem residue_mod_729 : residue % 729 = 520 := by decide +kernel
theorem residue_mod_59049 : residue % 59049 = 24577 := by decide +kernel
theorem parent_residue_mod_27 : parentResidue % 27 = 19 := by decide +kernel

theorem lift_balance {B : ℕ} (positive : 0 < B) : lift B + 3 = 16 * B := by
  unfold lift
  omega

/-- Full arbitrary - cofactor numerator quotient on the normalized cone. -/
theorem inverse_numerator {s B y q : ℕ}
    (affine : y + 3 = 16 * B) (relation : 27 * B + 2 = 8 * s)
    (progression : s = residue + modulus * q) :
    2^7 * y + 1 = 3^64 * (quotientBase + 2^14 * q) := by
  norm_num [residue,modulus,quotientBase] at affine relation progression ⊢
  nlinarith only [affine,relation,progression]

theorem progression_of_mod {s : ℕ} (member : s % modulus = residue) :
    s = residue + modulus * (s/modulus) := by
  have decomposition := Nat.mod_add_div s modulus
  rw [member] at decomposition
  exact decomposition.symm

theorem inverse_divisibility_of_mod {s B y : ℕ}
    (affine : y + 3 = 16 * B) (relation : 27 * B + 2 = 8 * s)
    (member : s % modulus = residue) : 3^64 ∣ 2^7 * y + 1 :=
  ⟨quotientBase + 2^14 * (s/modulus),inverse_numerator affine relation (progression_of_mod member)⟩

/-- The same entire family can be stated directly at the physical parent. -/
theorem parent_inverse_numerator {B y q : ℕ}
    (affine : y + 3 = 16 * B)
    (progression : B = parentResidue + parentModulus * q) :
    2^7 * y + 1 = 3^64 * (385 + 2^11 * q) := by
  norm_num [parentResidue,parentModulus] at affine progression ⊢
  nlinarith only [affine,progression]

theorem parent_inverse_divisibility {B : ℕ} (positive : 0 < B)
    (member : B % parentModulus = parentResidue) : 3^64 ∣ 2^7 * lift B + 1 := by
  have progression : B = parentResidue + parentModulus * (B/parentModulus) := by
    have decomposition := Nat.mod_add_div B parentModulus
    rw [member] at decomposition
    exact decomposition.symm
  exact ⟨385 + 2^11 * (B/parentModulus),parent_inverse_numerator (lift_balance positive) progression⟩

/-- The actual normalized upper arm supplies the full p64,b7 divisor. -/
theorem actual_inverse_divisibility {u v h w : ℕ}
    (shape : 81 * u = 1 + 4 * v) (depth : v + 1 = 3 * 2^h * w)
    (member : (2^h * w) % modulus = residue) :
    3^64 ∣ 2^7 * lift (2 * u) + 1 := by
  have positive : 0 < 2 * u := by clear  *   -  shape; omega
  have depth' : v + 1 = 3 * (2^h * w) := by simpa only [Nat.mul_assoc] using depth
  have relation : 27 * (2 * u) + 2 = 8 * (2^h * w) := by nlinarith only [shape,depth']
  exact inverse_divisibility_of_mod (lift_balance positive) relation member

/-- All normalized CRT parameters at positive binary height are actual214
parents. This imposes no phase condition modulo4 on the cofactor. -/
theorem actual_parent_profile {u v h w : ℕ}
    (shape : 81 * u = 1 + 4 * v) (depth : v + 1 = 3 * 2^h * w) (height : 1 ≤ h)
    (member : (2^h * w) % modulus = residue) : (2 * u) % 144 = 10 := by
  have divides : 243 ∣ modulus := by exact pow_dvd_pow 3 (by decide : 5 ≤ 67)
  have small := Nat.mod_mod_of_dvd (2^h * w) divides
  rw [member,residue_mod_243] at small
  have small' : (2^h * w) % 243 = 34 := small.symm
  have even : (2^h * w) % 2 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_trans (pow_dvd_pow 2 height) (dvd_mul_right (2^h) w)
  have depth' : v + 1 = 3 * (2^h * w) := by simpa only [Nat.mul_assoc] using depth
  have relation : 27 * u + 1 = 4 * (2^h * w) := by nlinarith only [shape,depth']
  clear shape depth depth' height divides member small
  omega

#print axioms residue_balance
#print axioms inverse_numerator
#print axioms inverse_divisibility_of_mod
#print axioms parent_inverse_divisibility
#print axioms actual_inverse_divisibility
#print axioms actual_parent_profile
end VerifiedResidue67



/-! Original - parent closure on the complete p175,b33,k20 residue family.
The numerical rank cap/floor and SAME original Below at B = 2u pay both arms.
No finite source certificate or convergence premise is assumed.
-/
open Function
set_option maxHeartbeats 400000
set_option maxRecDepth 10000

theorem upper_odd {v h w : ℕ} (height : 1 ≤ h)
    (depth : v + 1 = 3 * 2^h * w) : v % 2 = 1 := by
  have even : (2^h * w) % 2 = 0 := by
    apply Nat.mod_eq_zero_of_dvd
    exact dvd_trans (pow_dvd_pow 2 height) (dvd_mul_right (2^h) w)
  have depth' : v + 1 = 3 * (2^h * w) := by simpa only [Nat.mul_assoc] using depth
  omega

/-- Upper payment needs only positive height. -/
theorem upper_of_original_below {P : ℕ  →  Prop} {V : ℕ  →  ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v h w : ℕ}
    (cap : ∀ c, V c ≤ 1769481 * c) (floor : 2 * u ≤ V (2 * u))
    (below : TriplingAgreementBelowWith V P (2 * u))
    (shape : 81 * u = 1 + 4 * v) (height : 1 ≤ h) (depth : v + 1 = 3 * 2^h * w)
    (member : (2^h * w) % VerifiedResidue.modulus = VerifiedResidue.residue) :
    P v ↔ P 1 := by
  have low := VerifiedInterval.one_family_low hp cap floor below
  have divisor : 3^175 ∣ 2^33 * VerifiedReceiver.sibling 20 v + 1 := by
    simpa only [VerifiedReceiver.sibling,VerifiedResidue.lift]
      using VerifiedResidue.actual_inverse_divisibility depth member
  exact VerifiedReceiver.upper_paid_of_interval
    hp shape (upper_odd height depth) divisor
    (by simpa only [VerifiedReceiver.price] using low)

theorem paid_arms_of_original_below {P : ℕ  →  Prop} {V : ℕ  →  ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v h w : ℕ}
    (cap : ∀ c, V c ≤ 1769481 * c) (floor : 2 * u ≤ V (2 * u))
    (below : TriplingAgreementBelowWith V P (2 * u))
    (shape : 81 * u = 1 + 4 * v) (height : 120 ≤ h) (depth : v + 1 = 3 * 2^h * w)
    (member : (2^h * w) % VerifiedResidue.modulus = VerifiedResidue.residue) :
    (P u ↔ P 1)  ∧  (P v ↔ P 1) := by
  have low := VerifiedInterval.one_family_low hp cap floor below
  exact ⟨VerifiedLower.normalized_lower_paid_of_interval
    hp shape height depth (by simpa only [VerifiedLower.price] using low),
    upper_of_original_below hp cap floor below shape (by omega) depth member⟩

/-- Exact three - step route from the high physical comparison endpoint. -/
theorem high_path {u v : ℕ} (shape : 81 * u = 1 + 4 * v) :
    shortcutStep^[3] (9 * (2 * u) - 1) = v := by
  have positive : 0 < u := by omega
  have residue : u % 4 = 1 := by omega
  have first : shortcutStep (18 * u - 1) = 27 * u - 1 := by
    have odd : ¬Even (18 * u - 1) := by rw [Nat.even_iff]; omega
    rw [shortcutStep,ite_eq_right odd]
    omega
  have second : shortcutStep (27 * u - 1) = (27 * u - 1)/2 := by
    have even : Even (27 * u - 1) := by rw [Nat.even_iff]; omega
    rw [shortcutStep,ite_eq_left even]
  have third : shortcutStep ((27 * u - 1)/2) = v := by
    have odd : ¬Even ((27 * u - 1)/2) := by rw [Nat.even_iff]; omega
    rw [shortcutStep,ite_eq_right odd]
    omega
  rw [show 9 * (2 * u) = 18 * u by ring]
  change shortcutStep (shortcutStep (shortcutStep (18 * u - 1))) = v
  rw [first,second,third]

/-- Mixed - arm agreement is the literal Q(B) at the original B = 2u. -/
theorem literal_of_mixed {P : ℕ  →  Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v : ℕ}
    (shape : 81 * u = 1 + 4 * v) (mixed : P u ↔ P v) :
    P (2 * u) ↔ P (9 * (2 * u) - 1) := by
  have low_step : shortcutStep (2 * u) = u := by
    have even : Even (2 * u) := ⟨u,by omega⟩
    rw [shortcutStep,ite_eq_left even]
    omega
  have low : P (2 * u) ↔ P u := by simpa only [low_step] using hp (2 * u)
  have high := VerifiedLower.label_iterate hp (9 * (2 * u) - 1) 3
  rw [high_path shape] at high
  exact low.trans (mixed.trans high.symm)

theorem mixed_of_original_below {P : ℕ  →  Prop} {V : ℕ  →  ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v h w : ℕ}
    (cap : ∀ c, V c ≤ 1769481 * c) (floor : 2 * u ≤ V (2 * u))
    (below : TriplingAgreementBelowWith V P (2 * u))
    (shape : 81 * u = 1 + 4 * v) (height : 120 ≤ h) (depth : v + 1 = 3 * 2^h * w)
    (member : (2^h * w) % VerifiedResidue.modulus = VerifiedResidue.residue) :
    P u ↔ P v := by
  obtain ⟨lower,upper⟩ := paid_arms_of_original_below hp cap floor below shape height depth member
  exact lower.trans upper.symm

theorem literal_of_original_below {P : ℕ  →  Prop} {V : ℕ  →  ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v h w : ℕ}
    (cap : ∀ c, V c ≤ 1769481 * c) (floor : 2 * u ≤ V (2 * u))
    (below : TriplingAgreementBelowWith V P (2 * u))
    (shape : 81 * u = 1 + 4 * v) (height : 120 ≤ h) (depth : v + 1 = 3 * 2^h * w)
    (member : (2^h * w) % VerifiedResidue.modulus = VerifiedResidue.residue) :
    P (2 * u) ↔ P (9 * (2 * u) - 1) :=
  literal_of_mixed hp shape
    (mixed_of_original_below hp cap floor below shape height depth member)

/-- All requested conclusions and the actual positive profile - 214 guard. -/
theorem complete_family_closure {P : ℕ  →  Prop} {V : ℕ  →  ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v h w : ℕ}
    (cap : ∀ c, V c ≤ 1769481 * c) (floor : 2 * u ≤ V (2 * u))
    (below : TriplingAgreementBelowWith V P (2 * u))
    (shape : 81 * u = 1 + 4 * v) (height : 120 ≤ h) (depth : v + 1 = 3 * 2^h * w)
    (member : (2^h * w) % VerifiedResidue.modulus = VerifiedResidue.residue) :
    0 < 2 * u  ∧  (2 * u) % 144 = 10  ∧  (P v ↔ P 1)  ∧  (P u ↔ P v)  ∧ 
      (P (2 * u) ↔ P (9 * (2 * u) - 1)) := by
  obtain ⟨lower,upper⟩ := paid_arms_of_original_below hp cap floor below shape height depth member
  have mixed := lower.trans upper.symm
  exact ⟨VerifiedResidue.actual_parent_positive shape depth (by omega) member,
    VerifiedResidue.actual_parent_profile shape depth (by omega) member,
    upper,mixed,literal_of_mixed hp shape mixed⟩

#print axioms upper_of_original_below
#print axioms paid_arms_of_original_below
#print axioms high_path
#print axioms mixed_of_original_below
#print axioms literal_of_original_below
#print axioms complete_family_closure


namespace Family94

theorem upper_of_original_below {P : ℕ  →  Prop} {V : ℕ  →  ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v h w : ℕ}
    (cap : ∀ c, V c ≤ 1769481 * c) (floor : 2 * u ≤ V (2 * u))
    (below : TriplingAgreementBelowWith V P (2 * u))
    (shape : 81 * u = 1 + 4 * v) (depth : v + 1 = 3 * 2^h * w)
    (member : (2^h * w) % VerifiedResidue94.modulus = VerifiedResidue94.residue) :
    P v ↔ P 1 := by
  have low := VerifiedInterval.one_family_low hp cap floor below
  have normalized : v + 1 = 3 * (2^h * w) := by simpa only [Nat.mul_assoc] using depth
  have positive : 0 < 2^h * w := by omega
  have divisor : 3^94 ∣ 2^6 * VerifiedPredecessorReceiver.lift (2^h * w) + 1 := by
    simpa only [VerifiedPredecessorReceiver.lift,
      VerifiedPredecessorReceiver.predecessor,
      VerifiedReceiver.sibling,VerifiedResidue94.lift]
      using VerifiedResidue94.actual_inverse_divisibility positive member
  exact VerifiedPredecessorReceiver.upper_paid_of_interval
    hp shape normalized divisor
    (by simpa only [VerifiedPredecessorReceiver.price,
      VerifiedReceiver.price] using low)

theorem complete_family_closure {P : ℕ  →  Prop} {V : ℕ  →  ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v h w : ℕ}
    (cap : ∀ c, V c ≤ 1769481 * c) (floor : 2 * u ≤ V (2 * u))
    (below : TriplingAgreementBelowWith V P (2 * u))
    (shape : 81 * u = 1 + 4 * v) (height : 120 ≤ h) (depth : v + 1 = 3 * 2^h * w)
    (member : (2^h * w) % VerifiedResidue94.modulus = VerifiedResidue94.residue) :
    (2 * u) % 144 = 10  ∧  (P v ↔ P 1)  ∧  (P u ↔ P v)  ∧  (P (2 * u) ↔ P (9 * (2 * u) - 1)) := by
  have low := VerifiedInterval.one_family_low hp cap floor below
  have lower := VerifiedLower.normalized_lower_paid_of_interval
    hp shape height depth (by simpa only [VerifiedLower.price] using low)
  have upper := upper_of_original_below hp cap floor below shape depth member
  have mixed := lower.trans upper.symm
  exact ⟨VerifiedResidue94.actual_parent_profile shape depth (by omega) member,
    upper,mixed,literal_of_mixed hp shape mixed⟩

#print axioms upper_of_original_below
#print axioms complete_family_closure
end Family94

namespace Family67
theorem upper_of_original_below {P : ℕ  →  Prop} {V : ℕ  →  ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v h w : ℕ}
    (cap : ∀ c, V c ≤ 1769481 * c) (floor : 2 * u ≤ V (2 * u))
    (below : TriplingAgreementBelowWith V P (2 * u))
    (shape : 81 * u = 1 + 4 * v) (depth : v + 1 = 3 * 2^h * w)
    (member : (2^h * w) % VerifiedResidue67.modulus = VerifiedResidue67.residue) :
    P v ↔ P 1 := by
  have low := VerifiedInterval.one_family_low hp cap floor below
  have divisor : 3^64 ∣ 2^7 * VerifiedSourceReceiver.lift (2 * u) + 1 := by
    simpa only [VerifiedSourceReceiver.lift,VerifiedResidue67.lift]
      using VerifiedResidue67.actual_inverse_divisibility shape depth member
  exact VerifiedSourceReceiver.physical_upper_paid64_7_of_interval
    hp shape divisor (by simpa only [VerifiedSourceReceiver.price,
      VerifiedReceiver.price] using low)

theorem complete_family_closure {P : ℕ  →  Prop} {V : ℕ  →  ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v h w : ℕ}
    (cap : ∀ c, V c ≤ 1769481 * c) (floor : 2 * u ≤ V (2 * u))
    (below : TriplingAgreementBelowWith V P (2 * u))
    (shape : 81 * u = 1 + 4 * v) (height : 120 ≤ h) (depth : v + 1 = 3 * 2^h * w)
    (member : (2^h * w) % VerifiedResidue67.modulus = VerifiedResidue67.residue) :
    (2 * u) % 144 = 10  ∧  (P v ↔ P 1)  ∧  (P u ↔ P v)  ∧  (P (2 * u) ↔ P (9 * (2 * u) - 1)) := by
  have low := VerifiedInterval.one_family_low hp cap floor below
  have lower := VerifiedLower.normalized_lower_paid_of_interval
    hp shape height depth (by simpa only [VerifiedLower.price] using low)
  have upper := upper_of_original_below hp cap floor below shape depth member
  have mixed := lower.trans upper.symm
  exact ⟨VerifiedResidue67.actual_parent_profile shape depth (by omega) member,
    upper,mixed,literal_of_mixed hp shape mixed⟩

#print axioms upper_of_original_below
#print axioms complete_family_closure
end Family67

namespace Family67
/-- Direct parent residue client, without any binary - height hypothesis. -/
theorem upper_of_parent_residue {P : ℕ  →  Prop} {V : ℕ  →  ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {B v : ℕ}
    (cap : ∀ c, V c ≤ 1769481 * c) (floor : B ≤ V B)
    (below : TriplingAgreementBelowWith V P B)
    (shape : 81 * B = 2 + 8 * v)
    (member : B % VerifiedResidue67.parentModulus = VerifiedResidue67.parentResidue) :
    P v ↔ P 1 := by
  have positive : 0 < B := by clear  *   -  shape; omega
  have low := VerifiedInterval.one_family_low hp cap floor below
  have divisor : 3^64 ∣ 2^7 * VerifiedSourceReceiver.lift B + 1 := by
    simpa only [VerifiedSourceReceiver.lift,VerifiedResidue67.lift]
      using VerifiedResidue67.parent_inverse_divisibility positive member
  exact VerifiedSourceReceiver.upper_paid64_7_of_interval hp shape divisor
    (by simpa only [VerifiedSourceReceiver.price,
      VerifiedReceiver.price] using low)

/-- Direct B - mod - 3^64 upper payment joins the universal deep lower arm,
giving the literal original - B comparison on its full parent progression. -/
theorem closure_of_parent_residue {P : ℕ  →  Prop} {V : ℕ  →  ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {u v h w : ℕ}
    (cap : ∀ c, V c ≤ 1769481 * c) (floor : 2 * u ≤ V (2 * u))
    (below : TriplingAgreementBelowWith V P (2 * u))
    (shape : 81 * u = 1 + 4 * v) (height : 120 ≤ h) (depth : v + 1 = 3 * 2^h * w)
    (member : (2 * u) % VerifiedResidue67.parentModulus = VerifiedResidue67.parentResidue) :
    (P v ↔ P 1)  ∧  (P u ↔ P v)  ∧  (P (2 * u) ↔ P (9 * (2 * u) - 1)) := by
  have low := VerifiedInterval.one_family_low hp cap floor below
  have lower := VerifiedLower.normalized_lower_paid_of_interval
    hp shape height depth (by simpa only [VerifiedLower.price] using low)
  have upper := upper_of_parent_residue (v:=v) hp cap floor below (by nlinarith only [shape]) member
  have mixed := lower.trans upper.symm
  exact ⟨upper,mixed,literal_of_mixed hp shape mixed⟩

#print axioms upper_of_parent_residue
#print axioms closure_of_parent_residue
end Family67

end CollatzConjecture.TriplingMixedUpperVerified
