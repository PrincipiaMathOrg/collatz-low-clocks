import Collatz.Community.Ledger.GuardFreeSmallSplice
import Collatz.Community.Ledger.SparseMixedPhase
import Collatz.Community.Ledger.O28CMarginZeroTemplateArithmetic

/-!
# Margin-0 receiver template in C(1,11): Paid splice

The unique C-margin-0 receiver template at `o = 28`
(`a = 3, n = 38, o = 28`,
`w = OEOOOOOOOOOOOOOOOOEOOOOOOOOEEEEEOEEOEO`, `C = -388123077883`,
`k0 = 8528977743364 ≡ 1 mod 3^11`, guard `2^77`, Small clock `97`;
REPORT_REC26 §4, arithmetic row in
`O28CMarginZeroTemplateArithmetic`).

On the guard progression `k(s) = kg + 3^28 * 2^77 * s` (least guard
representative `kg`), with receiver `v(s) = vg + 2^121 * s` and
`c(s) = buyer (v s)`, we prove: `k s ≡ 1 mod 3^11` (class in
`C(1,11)`), the guard `2^77 ∣ tower (k s)`, the bridge
`shortcutStep^[45] (9 * c s - 1) = shortcutStep (9 * buyer (k s) - 1)`
(word bridge `T^38 X(v) = A^3 X(k)` plus the 7-step rejoin),
`Small (c s)` at clock 97, oor transport
`oorWitness (buyer (k s)) → oorWitness (c s)`, and finally
`Paid (buyer (k s))` conditional on `oorWitness (buyer (k s))`,
assembling the landed interval cash, phase Small, and below gate
exactly as in `GuardFreeSmallSplice`.
-/

namespace CollatzConjecture.MarginZeroReceiverPaid

open Function SparseReverseBlocks
open TriplingSparseObstruction (oorWitness)
open TriplingOneFamilySparseRequests (Q rank_at_sparse)
open OneFamilyChainEndToEnd (V label_iterate)
open TriplingMersenneSupport (S paperRequests)
open SparseReversePaid (Paid)
open SparseGate881Paid (Small)
open Row314ReverseTernary

set_option maxHeartbeats 1500000
set_option maxRecDepth 75000

/-- Least guard representative of the margin-0 class. -/
def kg : ℕ := 715183266520509239539273118340834325
/-- Receiver parameter at the guard representative. -/
def vg : ℕ := 549973826324307591909524686122034197
/-- The guard progression in the margin-0 class. -/
def k (s : ℕ) : ℕ := kg + 3 ^ 28 * 2 ^ 77 * s
/-- The receiver parameter along the progression. -/
def v (s : ℕ) : ℕ := vg + 2 ^ 121 * s
/-- The cheaper gate `c = buyer v`. -/
def c (s : ℕ) : ℕ := buyer (v s)

theorem k_mod (s : ℕ) : k s % 177147 = 1 := by
  have h : k s = kg + 177147 * (3 ^ 17 * 2 ^ 77 * s) := by
    unfold k; ring
  rw [h, Nat.add_mul_mod_self_left]
  unfold kg; decide +kernel

theorem k_class (s : ℕ) : k s % 3 ^ 28 = 8528977743364 := by
  have h : k s = kg + 3 ^ 28 * (2 ^ 77 * s) := by unfold k; ring
  rw [h, Nat.add_mul_mod_self_left]
  unfold kg; decide +kernel

theorem guard (s : ℕ) : 2 ^ 77 ∣ tower (k s) := by
  refine ⟨1150042663956886 + 243 * 3 ^ 28 * s, ?_⟩
  unfold tower k kg
  ring

theorem c_lt (s : ℕ) : c s < buyer (k s) := by
  unfold c k v buyer kg vg
  have h : (144 : ℕ) * 2 ^ 121 < 144 * (3 ^ 28 * 2 ^ 77) := by decide +kernel
  have h2 := Nat.mul_le_mul h.le (Nat.le_refl s)
  omega

theorem small_buyer (s : ℕ) : Small (buyer (k s)) :=
  SparseMixedPhase.deep (guard s)

/-- Small(c) at clock 97, uniformly on the progression. -/
theorem small_c (s : ℕ) : Small (c s) := by
  refine ⟨97, ?_, ?_⟩
  · have form : c s = 79196230990700293234971554801572924378
        + 2 ^ 97 * (9 * 2 ^ 28 * s) := by
      unfold c v buyer vg; ring
    rw [form, shortcutIterate_add_pow,
      show shortcutStep^[97] 79196230990700293234971554801572924378
          = 358804325739390091248912115433473 by decide +kernel,
      show shortcutSlope 97 79196230990700293234971554801572924378
          = 3 ^ 50 by decide +kernel]
    positivity
  · have form : c s = 79196230990700293234971554801572924378
        + 2 ^ 97 * (9 * 2 ^ 28 * s) := by
      unfold c v buyer vg; ring
    have hT : shortcutStep^[97] (c s)
        = 358804325739390091248912115433473 + 3 ^ 50 * (9 * 2 ^ 28 * s) := by
      rw [form, shortcutIterate_add_pow,
        show shortcutStep^[97] 79196230990700293234971554801572924378
            = 358804325739390091248912115433473 by decide +kernel,
        show shortcutSlope 97 79196230990700293234971554801572924378
            = 3 ^ 50 by decide +kernel]
    rw [hT]
    have h1 : 196609 * 358804325739390091248912115433473
        ≤ 79196230990700293234971554801572924378 := by decide +kernel
    have h2 : 196609 * (3 ^ 50 * (9 * 2 ^ 28)) ≤ 9 * 2 ^ 125 := by decide +kernel
    have h3 := Nat.mul_le_mul h2 (Nat.le_refl s)
    have e1 : 196609 * (358804325739390091248912115433473
          + 3 ^ 50 * (9 * 2 ^ 28 * s))
        = 196609 * 358804325739390091248912115433473
          + (196609 * (3 ^ 50 * (9 * 2 ^ 28))) * s := by ring
    have e2 : c s = 79196230990700293234971554801572924378 + (9 * 2 ^ 125) * s := by
      unfold c v buyer vg; ring
    rw [e1, e2]
    exact Nat.add_le_add h1 h3

/-- Bridge: word bridge plus 7-step rejoin. -/
theorem bridge (s : ℕ) :
    shortcutStep^[45] (9 * c s - 1) = shortcutStep (9 * buyer (k s) - 1) := by
  have form : 9 * c s - 1 = 712766078916302639114743993214156319401
      + 2 ^ 45 * (81 * 2 ^ 80 * s) := by
    unfold c v buyer vg; omega
  have hL : shortcutStep^[45] (9 * c s - 1)
      = 1390316270115869961664346942054581927934
        + 68630377364883 * (81 * 2 ^ 80 * s) := by
    rw [form, shortcutIterate_add_pow,
      show shortcutStep^[45] 712766078916302639114743993214156319401
          = 1390316270115869961664346942054581927934 by decide +kernel,
      show shortcutSlope 45 712766078916302639114743993214156319401
          = 68630377364883 by decide +kernel]
  have hR : shortcutStep (9 * buyer (k s) - 1)
      = 1390316270115869961664346942054581927934
        + 68630377364883 * (81 * 2 ^ 80 * s) := by
    have hodd : ¬ Even (9 * buyer (k s) - 1) := by
      have hmod : (9 * buyer (k s) - 1) % 2 = 1 := by
        unfold k buyer kg; omega
      rintro ⟨r, hr⟩
      omega
    have hstep : shortcutStep (9 * buyer (k s) - 1)
        = (3 * (9 * buyer (k s) - 1) + 1) / 2 := by
      unfold shortcutStep
      rw [if_neg hodd]
    rw [hstep]
    have heq : 3 * (9 * buyer (k s) - 1) + 1
        = 2 * (1390316270115869961664346942054581927934
          + 68630377364883 * (81 * 2 ^ 80 * s)) := by
      unfold k buyer kg; omega
    rw [heq]
    exact Nat.mul_div_cancel_left _ (by decide)
  rw [hL, hR]

private def maintain (j : ℕ) : Bool := decide
  (316784923962801172939886219206291697511
      ≤ shortcutStep^[j] 316784923962801172939886219206291697511
    ∧ 2 ^ j ∣ 36 * 2 ^ 125
    ∧ 36 * 2 ^ 125 ≤ shortcutSlope j 316784923962801172939886219206291697511
        * ((36 * 2 ^ 125) / 2 ^ j))

/-- Prefix safety for the oor source of `c s`, clocks `< 47`. -/
theorem prefix_safe (s : ℕ) {i : ℕ} (hi : i < 47) :
    4 * c s - 1 ≤ shortcutStep^[i] (4 * c s - 1) := by
  have form : 4 * c s - 1
      = 316784923962801172939886219206291697511 + 2 ^ i * (((36 * 2 ^ 125) / 2 ^ i) * s) := by
    have d : 2 ^ i ∣ 36 * 2 ^ 125 :=
      dvd_trans (pow_dvd_pow 2 (by omega : i ≤ 125)) (by decide +kernel)
    rw [← mul_assoc, Nat.mul_div_cancel' d]
    unfold c v buyer vg; omega
  have chk : (List.range 47).all maintain = true := by decide +kernel
  have h := List.all_eq_true.mp chk i (List.mem_range.mpr hi)
  obtain ⟨a, _, b⟩ := of_decide_eq_true h
  have d : 2 ^ i ∣ 36 * 2 ^ 125 :=
    dvd_trans (pow_dvd_pow 2 (by omega : i ≤ 125)) (by decide +kernel)
  rw [form, shortcutIterate_add_pow, ← mul_assoc,
    show 2 ^ i * (36 * 2 ^ 125 / 2 ^ i) = 36 * 2 ^ 125 from Nat.mul_div_cancel' d]
  have hb := Nat.mul_le_mul b (Nat.le_refl s)
  rw [mul_assoc (shortcutSlope i 316784923962801172939886219206291697511) (36 * 2 ^ 125 / 2 ^ i) s] at hb
  exact Nat.add_le_add a hb

theorem source_c (s : ℕ) : shortcutStep^[2] (4 * c s - 1) = 9 * c s - 1 := by
  have form : 4 * c s - 1 = 39 + 2 ^ 2 * (144 * v s) := by
    unfold c buyer; omega
  rw [form, shortcutIterate_add_pow,
    show shortcutStep^[2] 39 = 89 by decide +kernel,
    show shortcutSlope 2 39 = 9 by decide +kernel]
  unfold c buyer; omega

/-- Oor transport along the bridge. -/
theorem keep (s : ℕ) (mem : oorWitness (buyer (k s))) : oorWitness (c s) := by
  obtain ⟨j, form, hit, safe⟩ := mem
  have hvs : 1 ≤ v s := by unfold v vg; omega
  have sh : 4 * c s - 1 = 615 + 576 * (v s - 1) := by
    unfold c buyer; omega
  have rel : 4 * c s - 1 ≤ 615 + 576 * j := by
    have lt := c_lt s
    rw [form] at lt
    unfold c at lt ⊢; omega
  refine ⟨v s - 1, by unfold c buyer; omega, by rw [← sh]; exact source_c s, ?_⟩
  rw [← sh]
  intro i hi
  by_cases h47 : i < 47
  · exact prefix_safe s h47
  · have sl : (4 * c s - 1).size ≤ (615 + 576 * j).size :=
      Nat.size_le.mpr (lt_of_le_of_lt rel (Nat.size_le.mp (le_refl (615 + 576 * j).size)))
    have orig := rel.trans (safe (i - 44) (by omega))
    have h47' : shortcutStep^[47] (4 * c s - 1)
        = shortcutStep^[3] (615 + 576 * j) := by
      have e47 : (47 : ℕ) = 45 + 2 := by decide
      rw [e47, iterate_add_apply, source_c s, bridge s]
      have e3 : (3 : ℕ) = 1 + 2 := by decide
      rw [e3, iterate_add_apply, hit]
      rfl
    have e1 : shortcutStep^[i - 44] (615 + 576 * j)
        = shortcutStep^[i] (4 * c s - 1) := by
      have h1 : i - 44 = (i - 47) + 3 := by omega
      have h2 : i = (i - 47) + 47 := by omega
      rw [h1]; nth_rewrite 2 [h2]; rw [iterate_add_apply, iterate_add_apply, h47']
    rw [e1] at orig
    exact orig

private theorem cash_at {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ}
    (sb : S b) (below : TriplingAgreementBelowWith V P b) :
    ∀ x, 0 < x → 196609 * x ≤ b → (P x ↔ P 1) := fun x xp cc => by
  have y : V b = b := rank_at_sparse (fuel := Nat.size) (rays := paperRequests) sb
  exact TriplingOneFamilySparseRequests.interval
    OneFamilyPaperSourceRule.sourceRule_paperRequests
    OneFamilyPaperRequestBounds.paper_ray_bounds inv below xp (cc.trans_eq y.symm)

/-- Paid splice for the margin-0 receiver class, conditional on oor. -/
theorem paid (s : ℕ) (mem : oorWitness (buyer (k s))) : Paid (buyer (k s)) := by
  intro P inv below
  have memc : oorWitness (c s) := keep s mem
  have sb : S (buyer (k s)) := SparseGate881.support mem
  have sc : S (c s) := SparseGate881.support memc
  have cash := cash_at inv sb below
  have less : c s < buyer (k s) := c_lt s
  have gate : Q P (c s) := by
    have hVc : V (c s) = c s :=
      rank_at_sparse (fuel := Nat.size) (rays := paperRequests) sc
    have hVb : V (buyer (k s)) = buyer (k s) :=
      rank_at_sparse (fuel := Nat.size) (rays := paperRequests) sb
    exact below _ (by unfold c buyer v vg; omega) (by unfold c buyer; omega)
      (by rw [hVc, hVb]; exact less)
  obtain ⟨i, ip, ic⟩ := small_buyer s
  obtain ⟨j, jp, jc⟩ := small_c s
  have left := (label_iterate inv i (buyer (k s))).trans (cash _ ip ic)
  have right := (label_iterate inv j (c s)).trans (cash _ jp (jc.trans less.le))
  have arm := label_iterate inv 45 (9 * c s - 1)
  rw [bridge s] at arm
  exact left.trans (right.symm.trans (gate.trans (arm.trans (inv _).symm)))

#print axioms bridge
#print axioms small_c
#print axioms keep
#print axioms paid

end CollatzConjecture.MarginZeroReceiverPaid
