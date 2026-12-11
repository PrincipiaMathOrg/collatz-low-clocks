import Collatz.Community.Ledger.TriplingProfile214ThickOriginalS
import Collatz.Community.Ledger.TriplingOneFamilySparseRequests
import Collatz.Community.Ledger.TriplingProfile214MersennePurchase

section Record4Component0

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 20000

namespace CollatzConjecture.TriplingUniversalHelperCRT
def exponent (z : ℕ) : ℕ := 13375 + 1062882 * z
def X (z : ℕ) : ℕ := 2 ^ exponent z
def cofactor (z : ℕ) : ℕ := X z / 1594323
def recordParameter (z : ℕ) : ℕ := 155 + 256 * cofactor z
def prefixParameter (z : ℕ) : ℕ := 16 + 27 * cofactor z
def witnessSource (z : ℕ) : ℕ := 21735 + 13824 * recordParameter z
def helper (z : ℕ) : ℕ := 55018 + 34992 * recordParameter z
def parent (z : ℕ) : ℕ := (32 * X z - 34) / 3

theorem author_progression (z : ℕ) : exponent z = 253 + 4374 * (3 + 243 * z) := by
  unfold exponent
  ring
theorem exponent_mod3 (z : ℕ) : exponent z % 3 = 1 := by unfold exponent; omega

theorem period_mod : Nat.ModEq 1594323 (2 ^ 1062882) 1 := by
  have ht : Nat.totient ((3 : ℕ) ^ 13) = 1062882 := by
    rw [Nat.totient_prime_pow (by decide : Nat.Prime 3) (by decide : 0 < 13)]
    norm_num
  have h := Nat.ModEq.pow_totient (by decide : Nat.Coprime 2 ((3 : ℕ) ^ 13))
  rw [ht] at h
  exact h

theorem X_mod1594323 (z : ℕ) : X z % 1594323 = 975107 := by
  have hb : Nat.ModEq 1594323 (2 ^ 13375) 975107 := by decide
  change Nat.ModEq 1594323 (2 ^ (13375 + 1062882 * z)) 975107
  rw [pow_add, pow_mul]
  simpa only [one_pow, mul_one] using hb.mul (period_mod.pow z)

theorem X_parameter (z : ℕ) : X z = 975107 + 1594323 * cofactor z := by
  have hm := X_mod1594323 z
  unfold cofactor
  omega

theorem X_prefix_parameter (z : ℕ) : X z = 30323 + 59049 * prefixParameter z := by
  rw [X_parameter]
  unfold prefixParameter
  ring

theorem source_prefix_parameter (z : ℕ) : witnessSource z = 67303 + 131072 * prefixParameter z := by
  unfold witnessSource recordParameter prefixParameter
  ring

theorem source_coordinate (z : ℕ) :
    59049 * witnessSource z + 321409 = 2 ^ (exponent z + 17) := by
  rw [pow_add]
  change 59049 * witnessSource z + 321409 = X z * 2 ^ 17
  rw [X_parameter]
  unfold witnessSource recordParameter
  norm_num
  ring

theorem helper_coordinate (z : ℕ) : 729 * helper z + 9110 = 4096 * X z := by
  rw [X_parameter]
  unfold helper recordParameter
  ring

theorem helper_profile (z : ℕ) : helper z = 10 + 144 * (382 + 243 * recordParameter z) := by
  unfold helper
  ring

theorem helper_admitted (z : ℕ) : helper z % 144 = 10 := by rw [helper_profile]; omega
theorem helper_positive (z : ℕ) : 0 < helper z := by unfold helper; omega
theorem source_positive (z : ℕ) : 0 < witnessSource z := by unfold witnessSource; omega

theorem parent_coordinate (z : ℕ) : 3 * parent z + 34 = 32 * X z := by
  have hx := X_parameter z
  unfold parent
  omega

theorem parent_admitted (z : ℕ) : parent z % 144 = 10 := by
  have hx := X_parameter z
  have hb := parent_coordinate z
  omega

theorem parent_positive (z : ℕ) : 0 < parent z := by have h := parent_admitted z; omega

theorem helper_lt_parent (z : ℕ) : helper z < parent z := by
  have hb := parent_coordinate z
  have hc := helper_coordinate z
  nlinarith

theorem literal_record4 (z : ℕ) :
    witnessSource z = 21735 + 13824 * recordParameter z ∧
    helper z = 55018 + 34992 * recordParameter z := ⟨rfl, rfl⟩

#print axioms period_mod
#print axioms X_mod1594323
#print axioms source_coordinate
#print axioms helper_lt_parent
end CollatzConjecture.TriplingUniversalHelperCRT

end Record4Component0

section Record4Component1

/-! Exact ordinary prefix for the record-4 requester used by the low-five
single-gate return. This proves a whole affine ray, not sampled sources. -/
namespace CollatzConjecture.TriplingRecord4Prefix

abbrev T := shortcutStep

theorem prefix_controls : ∀ j : Fin 18,
    67303≤(T^[j.val]) 67303 ∧
      131072≤ shortcutSlope j.val 67303*2^(17-j.val) := by decide

theorem prefix_survives (t j : ℕ) (hj : j≤17) :
    67303+131072*t≤(T^[j]) (67303+131072*t) := by
  obtain ⟨hb,hs⟩ := prefix_controls ⟨j,by omega⟩
  have hp : 2^j*2^(17-j)=131072 := by
    rw [←pow_add,show j+(17-j)=17 by omega]
    norm_num
  have hn : 67303+131072*t=67303+2^j*(2^(17-j)*t) := by
    rw [←hp]
    ring
  have affine : (T^[j]) (67303+131072*t)=
      (T^[j]) 67303+shortcutSlope j 67303*(2^(17-j)*t) := by
    rw [hn,shortcutIterate_add_pow]
  rw [affine]
  calc
    67303+131072*t≤(T^[j]) 67303+(shortcutSlope j 67303*2^(17-j))*t :=
      Nat.add_le_add hb (Nat.mul_le_mul_right t hs)
    _=(T^[j]) 67303+shortcutSlope j 67303*(2^(17-j)*t) := by ring

theorem prefix_endpoint17 (t : ℕ) :
    (T^[17]) (67303+131072*t)=3*(30323+59049*t)-5 := by
  have hb : (T^[17]) 67303=90964 := by decide
  have hs : shortcutSlope 17 67303=177147 := by decide
  rw [show 131072=(2:ℕ)^17 by decide,shortcutIterate_add_pow,hb,hs]
  omega

theorem prefix_endpoint15 (t : ℕ) :
    (T^[15]) (67303+131072*t)=4*(30323+59049*t)-7 := by
  have hb : (T^[15]) 67303=121285 := by decide
  have hs : shortcutSlope 15 67303=59049 := by decide
  have he : 67303+131072*t=67303+2^15*(4*t) := by norm_num;ring
  rw [he,shortcutIterate_add_pow,hb,hs]
  omega

/-- Adapter from the literal requester equation and the CRT cofactor. -/
theorem record4_prefix (n X t : ℕ)
    (source : 59049*n+321409=131072*X)
    (cofactor : X=30323+59049*t) :
    (∀ j≤17,n≤(shortcutStep^[j]) n) ∧
      (shortcutStep^[17]) n=3*X-5 := by
  have hn : n=67303+131072*t := by nlinarith only [source,cofactor]
  rw [hn,cofactor]
  exact ⟨fun j hj => prefix_survives t j hj,prefix_endpoint17 t⟩

#print axioms prefix_survives
#print axioms prefix_endpoint17
#print axioms record4_prefix

end CollatzConjecture.TriplingRecord4Prefix

end Record4Component1

section Record4Component2

namespace CollatzConjecture.Record4MinusFiveHorizon
open Function
abbrev T := shortcutStep

private theorem minus_five_step0 (c : ℕ) (positive : 0 < c) :
    T (8*c-5)=12*c-7 := by
  change shortcutStep (8*c-5)=12*c-7
  have odd : ¬Even (8*c-5) := by rw [Nat.even_iff]; omega
  delta shortcutStep
  rw [ite_eq_right odd]
  omega

private theorem minus_five_step1 (c : ℕ) (positive : 0 < c) :
    T (12*c-7)=18*c-10 := by
  change shortcutStep (12*c-7)=18*c-10
  have odd : ¬Even (12*c-7) := by rw [Nat.even_iff]; omega
  delta shortcutStep
  rw [ite_eq_right odd]
  omega

private theorem minus_five_step2 (c : ℕ) (positive : 0 < c) :
    T (18*c-10)=9*c-5 := by
  change shortcutStep (18*c-10)=9*c-5
  have even : Even (18*c-10) := by rw [Nat.even_iff]; omega
  delta shortcutStep
  rw [ite_eq_left even]
  omega

theorem minus_five_block (c : ℕ) (positive : 0 < c) :
    T^[3] (8*c-5)=9*c-5 := by
  simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,
    minus_five_step0 c positive,minus_five_step1 c positive,minus_five_step2 c positive]

theorem minus_five_block_above (c : ℕ) (positive : 0 < c) :
    ∀ i ≤ 3, 8*c-5 ≤ T^[i] (8*c-5) := by
  intro i bound
  interval_cases i <;>
    simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,
      minus_five_step0 c positive,minus_five_step1 c positive,minus_five_step2 c positive] <;>
    omega

/-- Every intermediate value on the positive lift of the negative-five
OOH cycle stays above the starting value, through the full binary reserve. -/
theorem minus_five_survives (s : ℕ) :
    ∀ c, 0 < c → ∀ i ≤ 3*s, 8^s*c-5 ≤ T^[i] (8^s*c-5) := by
  induction s with
  | zero =>
    intro c positive i bound
    have eq : i=0 := by omega
    subst i
    exact le_rfl
  | succ s ih =>
    intro c positive i bound
    have power : 8^(s+1)*c=8*(8^s*c) := by rw [pow_succ]; ring
    have pc : 0 < 8^s*c := Nat.mul_pos (pow_pos (by decide) _) positive
    by_cases first : i≤3
    · rw [power]
      exact minus_five_block_above (8^s*c) pc i first
    · have remainder : i-3≤3*s := by omega
      have returned : T^[3] (8^(s+1)*c-5)=8^s*(9*c)-5 := by
        rw [power,minus_five_block _ pc]
        congr 1
        ring
      have split : i=(i-3)+3 := by omega
      have composed := congrArg (fun k : ℕ => T^[k] (8^(s+1)*c-5)) split
      rw [Function.iterate_add_apply,returned] at composed
      rw [composed]
      have start : 8^(s+1)*c-5≤8^s*(9*c)-5 := by
        apply Nat.sub_le_sub_right
        rw [power]
        have scaled := Nat.mul_le_mul_left (8^s*c) (by decide : 8≤9)
        nlinarith only [scaled]
      exact start.trans (ih (9*c) (by omega) (i-3) remainder)

theorem record4_tail (J : ℕ) (residue : J%3=1) :
    ∀ i ≤ J-1, 3*2^J-5 ≤ T^[i] (3*2^J-5) := by
  let s := (J-1)/3
  have exponent : 3*s+1=J := by dsimp [s]; omega
  have coefficient : 8^s*6=3*2^J := by
    rw [show (8:ℕ)=2^3 by decide,←pow_mul,←exponent,pow_succ]
    ring
  intro i bound
  have horizon : i≤3*s := by omega
  simpa only [coefficient] using minus_five_survives s 6 (by decide) i horizon

theorem record4_size_bound {J N : ℕ}
    (source : 59049*N+321409=131072*2^J) : Nat.size N≤J+2 := by
  apply Nat.size_le.mpr
  rw [pow_add (2:ℕ) J 2]
  norm_num only [Nat.reducePow]
  omega

private theorem entry_arithmetic (N X : ℕ)
    (source : 59049*N+321409=131072*X) : N≤3*X-5 := by
  have scaled : 59049*(N+5)≤59049*(3*X) := by
    calc
      59049*(N+5) ≤ 59049*(N+5)+26164 := Nat.le_add_right _ _
      _ = 59049*N+321409 := by ring
      _ = 131072*X := source
      _ ≤ 177147*X := Nat.mul_le_mul_right X (by decide : 131072≤177147)
      _ = 59049*(3*X) := by ring
  have gap : N+5≤3*X := Nat.le_of_mul_le_mul_left scaled (by decide)
  simpa only [Nat.add_sub_cancel] using Nat.sub_le_sub_right gap 5

theorem record4_entry_above {J N : ℕ} (residue : J%3=1)
    (source : 59049*N+321409=131072*2^J) : N≤3*2^J-5 :=
  entry_arithmetic N (2^J) source

/-- This has exactly the body of the accepted PaperE predicate. The final
assembler binds its canonical name and the literal record4 support. -/
theorem record4_horizon {J N : ℕ} (residue : J%3=1)
    (source : 59049*N+321409=131072*2^J)
    (initial : ∀ i ≤ 17, N≤T^[i] N)
    (entry : T^[17] N=3*2^J-5) :
    ∀ i ≤ Nat.size N, N≤T^[i] N := by
  intro i bound
  by_cases first : i≤17
  · exact initial i first
  · have size := record4_size_bound source
    have remainder : i-17≤J-1 := by omega
    have split : i=(i-17)+17 := by omega
    have composed := congrArg (fun k : ℕ => T^[k] N) split
    rw [Function.iterate_add_apply,entry] at composed
    rw [composed]
    exact (record4_entry_above residue source).trans
      (record4_tail J residue (i-17) remainder)

theorem record4_helper_before_parent {X B c : ℕ}
    (parent : 3*B+34=32*X) (helper : 729*c+9110=4096*X) : c < B := by
  omega

#print axioms minus_five_survives
#print axioms record4_horizon
#print axioms record4_helper_before_parent

end CollatzConjecture.Record4MinusFiveHorizon

end Record4Component2

section Record4Component3



namespace CollatzConjecture.TriplingProfile214LiteralPayment

/-- A bounded strict-drop scanner cannot succeed when every inspected
ordinary iterate stays above its original start. The last fuel step is included. -/
theorem no_drop_of_survival
    (scan : Nat → Nat → Nat → Bool)
    (zero : ∀ n x, scan n 0 x = decide (0 < x ∧ x < n))
    (step : ∀ n f x, scan n (f + 1) x =
      (decide (0 < x ∧ x < n) || scan n f (shortcutStep x)))
    (n f x : Nat) (survives : ∀ j ≤ f, n ≤ shortcutStep^[j] x) :
    scan n f x = false := by
  induction f generalizing x with
  | zero =>
    rw [zero]
    have hx : n ≤ x := survives 0 (by omega)
    exact decide_eq_false (by omega)
  | succ f ih =>
    rw [step]
    have hx : n ≤ x := survives 0 (by omega)
    have head : decide (0 < x ∧ x < n) = false := decide_eq_false (by omega)
    rw [head, Bool.false_or]
    apply ih
    intro j hj
    have hs := survives (j + 1) (by omega)
    simpa only [Function.iterate_succ_apply] using hs

#print axioms no_drop_of_survival

end CollatzConjecture.TriplingProfile214LiteralPayment


namespace CollatzConjecture.TriplingProfile214LiteralPayment

private theorem drops_zero_formula (n x : Nat) :
    TriplingOneFamilySparseRequests.drops n 0 x = decide (0 < x ∧ x < n) := rfl

private theorem drops_step_formula (n f x : Nat) :
    TriplingOneFamilySparseRequests.drops n (f + 1) x =
      (decide (0 < x ∧ x < n) ||
        TriplingOneFamilySparseRequests.drops n f (shortcutStep x)) := rfl

/-- The actual canonical scanner, including the final permitted iterate.
The private rfl equations avoid imported generated equation theorems. -/
theorem drops_false_of_survival (n f x : Nat)
    (survives : ∀ j ≤ f, n ≤ shortcutStep^[j] x) :
    TriplingOneFamilySparseRequests.drops n f x = false :=
  no_drop_of_survival TriplingOneFamilySparseRequests.drops
    drops_zero_formula drops_step_formula n f x survives

#print axioms drops_false_of_survival

end CollatzConjecture.TriplingProfile214LiteralPayment

end Record4Component3

namespace CollatzConjecture.TriplingOriginalBankMersenneSupport

open TriplingProfile214ThickOriginalS

/-- Every source in this ray remains above its start through the original
binary-length horizon. -/
theorem source_paperE (z : ℕ) :
    PaperE (TriplingUniversalHelperCRT.witnessSource z) := by
  have hc := TriplingUniversalHelperCRT.source_coordinate z
  have he : 2 ^ (TriplingUniversalHelperCRT.exponent z + 17) =
      131072 * 2 ^ TriplingUniversalHelperCRT.exponent z := by
    rw [pow_add]
    norm_num
    ring
  rw [he] at hc
  have hprefix := TriplingRecord4Prefix.record4_prefix
    (TriplingUniversalHelperCRT.witnessSource z)
    (TriplingUniversalHelperCRT.X z)
    (TriplingUniversalHelperCRT.prefixParameter z) hc
    (TriplingUniversalHelperCRT.X_prefix_parameter z)
  change ∀ i ≤ Nat.size (TriplingUniversalHelperCRT.witnessSource z),
    TriplingUniversalHelperCRT.witnessSource z ≤
      shortcutStep^[i] (TriplingUniversalHelperCRT.witnessSource z)
  exact Record4MinusFiveHorizon.record4_horizon
    (TriplingUniversalHelperCRT.exponent_mod3 z) hc hprefix.1 hprefix.2

/-- Literal first five entries of the original 18,822-request bank, in order.
The constructor fields are sourceBase, sourceStride, parentBase, parentStride.
The full original bank is this prefix followed by its 18,817 remaining entries. -/
def originalPrefix : List TriplingOneFamilySparseRequests.RequestRay :=
  [⟨615, 576, 154, 144⟩,
   ⟨12799, 6912, 136522, 73728⟩,
   ⟨25435, 13824, 271306, 147456⟩,
   ⟨21735, 13824, 463690, 294912⟩,
   ⟨21735, 13824, 55018, 34992⟩]

def request4 : TriplingOneFamilySparseRequests.RequestRay :=
  ⟨21735, 13824, 55018, 34992⟩

/-- Any completion of the literal original request prefix. No revised mask or
source-pruning policy is identified with this bank. -/
def bank (tail : List TriplingOneFamilySparseRequests.RequestRay) :=
  originalPrefix ++ tail

def paperRank (tail : List TriplingOneFamilySparseRequests.RequestRay) (n : ℕ) : ℕ :=
  TriplingOneFamilySparseRequests.rank Nat.size (bank tail) 196609 n

theorem request4_mem (tail : List TriplingOneFamilySparseRequests.RequestRay) :
    request4 ∈ bank tail := by
  simp [bank, originalPrefix, request4]

/-- Actual canonical sparse membership, with exactly the original Nat.size fuel.
The source is the gate at index25 in descent row144 (both zero based). -/
theorem helper_sparse
    (tail : List TriplingOneFamilySparseRequests.RequestRay) (z : ℕ) :
    TriplingOneFamilySparseRequests.sparse Nat.size (bank tail)
      (TriplingUniversalHelperCRT.helper z) = true := by
  change TriplingOneFamilySparseRequests.sparse Nat.size (bank tail)
    (TriplingOneFamilySparseRequests.parent request4
      (TriplingUniversalHelperCRT.recordParameter z)) = true
  apply TriplingOneFamilySparseRequests.sparse_of_request
    (request4_mem tail) (by decide : 0 < request4.parentStride)
  · exact TriplingUniversalHelperCRT.helper_admitted z
  · exact TriplingProfile214LiteralPayment.drops_false_of_survival
      (TriplingUniversalHelperCRT.witnessSource z)
      (Nat.size (TriplingUniversalHelperCRT.witnessSource z))
      (TriplingUniversalHelperCRT.witnessSource z) (source_paperE z)

theorem helper_rank_eq
    (tail : List TriplingOneFamilySparseRequests.RequestRay) (z : ℕ) :
    paperRank tail (TriplingUniversalHelperCRT.helper z) =
      TriplingUniversalHelperCRT.helper z := by
  exact TriplingOneFamilySparseRequests.rank_at_sparse (helper_sparse tail z)

private theorem rank_formula
    (tail : List TriplingOneFamilySparseRequests.RequestRay) (n : ℕ) :
    paperRank tail n =
      if TriplingOneFamilySparseRequests.sparse Nat.size (bank tail) n = true
      then n else 9 * 196609 * n := rfl

theorem rank_floor
    (tail : List TriplingOneFamilySparseRequests.RequestRay) (n : ℕ) :
    n ≤ paperRank tail n := by
  rw [rank_formula]
  split <;> omega

private theorem native_target_formula (t : ℕ) :
    TriplingProfile214MersennePurchase.target t =
      (32 * 2 ^ (253 + 4374 * t) - 34) / 3 := rfl

private theorem native_helper_formula (t : ℕ) :
    TriplingProfile214MersennePurchase.gateParent t =
      (4096 * 2 ^ (253 + 4374 * t) - 9110) / 729 := rfl

theorem native_target_eq (z : ℕ) :
    TriplingProfile214MersennePurchase.target (3 + 243 * z) =
      TriplingUniversalHelperCRT.parent z := by
  rw [native_target_formula, ← TriplingUniversalHelperCRT.author_progression]
  rfl

theorem native_helper_eq (z : ℕ) :
    TriplingProfile214MersennePurchase.gateParent (3 + 243 * z) =
      TriplingUniversalHelperCRT.helper z := by
  rw [native_helper_formula, ← TriplingUniversalHelperCRT.author_progression]
  have hc := TriplingUniversalHelperCRT.helper_coordinate z
  change (4096 * TriplingUniversalHelperCRT.X z - 9110) / 729 =
    TriplingUniversalHelperCRT.helper z
  omega

/-- A genuine paid original-rank comparison for the infinite subfamily
J=13375+1062882z. Every completion of the literal request prefix works.
This does not assert the remaining global originalBelow premise. -/
theorem comparison_original_prefix {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n))
    (tail : List TriplingOneFamilySparseRequests.RequestRay) (z : ℕ)
    (below : TriplingAgreementBelowWith (paperRank tail) P
      (TriplingUniversalHelperCRT.parent z)) :
    P (TriplingUniversalHelperCRT.parent z) ↔
      P (9 * TriplingUniversalHelperCRT.parent z - 1) := by
  have nativeBelow : TriplingAgreementBelowWith (paperRank tail) P
      (TriplingProfile214MersennePurchase.target (3 + 243 * z)) := by
    simpa only [native_target_eq] using below
  have price : paperRank tail
      (TriplingProfile214MersennePurchase.gateParent (3 + 243 * z)) <
      paperRank tail (TriplingProfile214MersennePurchase.target (3 + 243 * z)) := by
    rw [native_helper_eq, native_target_eq, helper_rank_eq]
    exact (TriplingUniversalHelperCRT.helper_lt_parent z).trans_le
      (rank_floor tail _)
  simpa only [native_target_eq] using
    TriplingProfile214MersennePurchase.from_original_below hp (3 + 243 * z)
      nativeBelow price

theorem canonical_comparison_original_prefix
    (tail : List TriplingOneFamilySparseRequests.RequestRay) (z : ℕ)
    (below : TriplingAgreementBelowWith (paperRank tail) ReachesOne
      (TriplingUniversalHelperCRT.parent z)) :
    ReachesOne (TriplingUniversalHelperCRT.parent z) ↔
      ReachesOne (9 * TriplingUniversalHelperCRT.parent z - 1) :=
  comparison_original_prefix TriplingProfile214LowFive.reachesOne_invariant tail z below

#print axioms source_paperE
#print axioms helper_sparse
#print axioms helper_rank_eq
#print axioms rank_floor
#print axioms comparison_original_prefix
#print axioms canonical_comparison_original_prefix

end CollatzConjecture.TriplingOriginalBankMersenneSupport
