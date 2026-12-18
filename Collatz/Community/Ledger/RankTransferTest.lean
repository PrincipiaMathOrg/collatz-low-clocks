import Collatz.Community.Ledger.OneFamilyChainEndToEnd
import Collatz.Community.Ledger.TriplingNineStackedThree

/-! # Rank transfer criterion and the inverted ranks of S and the bottom rows

Task by @johnelliotchaffee (lean-a66bfc1b4593). Barrier only; proves no link.

* `transfer_of_compat`: a step at rank `ρ` closes from agreement below `B` at rank `V` whenever
  every `ρ`-smaller parent is `V`-smaller than `B`.
* `S_mod144`: the paper's sparse set S lies in `10 mod 144`.
* `bottom_window` (Theorem A): such a compatibility from a stacked bottom row `c ≥ 577` to a
  point `B` of S forces `9·196609·(c-576) < B`.
* `stacked_not_compat` (Theorem B): the converse compatibility (from a point `B` of S, at the
  stacked rank, to the one-family rank `V`) always fails.
-/

namespace CollatzConjecture.RankTransferTest

set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

/-- (1) Rank transfer criterion. -/
theorem transfer_of_compat {ρ V : ℕ → ℕ} {P : ℕ → Prop} {c B : ℕ}
    (step : TriplingAgreementBelowWith ρ P c → (P c ↔ P (9*c-1)))
    (compat : ∀ d, 0 < d → d % 9 = 1 → ρ d < ρ c → V d < V B)
    (below : TriplingAgreementBelowWith V P B) : P c ↔ P (9*c-1) :=
  step (fun d pd md lt => below d pd md (compat d pd md lt))

/-- (2) S lies in the class `10 mod 144`. -/
theorem S_mod144 {c : ℕ} (h : TriplingMersenneSupport.S c) : c % 144 = 10 :=
  TriplingOneFamilySparseRequests.sparse_profile
    (fuel := Nat.size) (rays := TriplingMersenneSupport.paperRequests) h

open TriplingNineStackedThree in
private theorem rt_free9_mod (n : ℕ) : Free9 (n%576) ↔ Free9 n := by
  have divs : TriplingClockTwoNine.marks.all (fun c => decide (c.1 ∣ 576)) = true := by decide
  constructor
  · intro h c hc
    simpa only [Nat.mod_mod_of_dvd n (of_decide_eq_true (List.all_eq_true.mp divs c hc))] using h c hc
  · intro h c hc
    simpa only [Nat.mod_mod_of_dvd n (of_decide_eq_true (List.all_eq_true.mp divs c hc))] using h c hc

open TriplingNineStackedThree in
private theorem rt_free_mod (n : ℕ) : Free (n%576) ↔ Free n := by
  simp only [Free, rt_free9_mod, Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576)]

open TriplingNineStackedThree in
private theorem rt_tier_mod (n : ℕ) : tier (n%576)=tier n := by
  simp only [tier,Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576),
    Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576),Nat.mod_mod]

open TriplingNineStackedThree in
private theorem rt_bottom_data (n : ℕ) : Bottom n → Free n ∧ tier n=0 := by
  have finite : ∀ i : Fin 576, Bottom i.val → Free i.val ∧ tier i.val=0 := by decide +kernel
  simpa only [Bottom, rt_free_mod, rt_tier_mod, Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576),
    Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576), Nat.mod_mod]
    using finite ⟨n%576,Nat.mod_lt _ (by decide)⟩

open TriplingNineStackedThree in
private theorem rt_target5 (n : ℕ) : n%144=10 → Free n ∧ tier n=5 := by
  have finite : ∀ i : Fin 576, i.val%144=10 → Free i.val ∧ tier i.val=5 := by decide +kernel
  simpa only [rt_free_mod, rt_tier_mod, Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576), Nat.mod_mod]
    using finite ⟨n%576,Nat.mod_lt _ (by decide)⟩

/-- On a bottom row the stacked rank is the identity. -/
private theorem rt_rank_bottom {n : ℕ} (h : TriplingNineStackedThree.Bottom n) :
    TriplingNineStackedThree.rank n = n := by
  obtain ⟨fr, ti⟩ := rt_bottom_data n h
  show (if TriplingNineStackedThree.Free n then
      TriplingNineStackedThree.weight (TriplingNineStackedThree.tier n) * n
    else TriplingNineStackedThree.weight 5 * (152 * n)) = n
  rw [if_pos fr, ti]
  show 1 * n = n
  exact one_mul n

/-- On `10 mod 144` the stacked rank is `weight 5 * n`. -/
private theorem rt_rank_five {n : ℕ} (h : n % 144 = 10) :
    TriplingNineStackedThree.rank n = TriplingNineStackedThree.weight 5 * n := by
  obtain ⟨fr, ti⟩ := rt_target5 n h
  show (if TriplingNineStackedThree.Free n then
      TriplingNineStackedThree.weight (TriplingNineStackedThree.tier n) * n
    else TriplingNineStackedThree.weight 5 * (152 * n)) = _
  rw [if_pos fr, ti]

private theorem rt_V_S {B : ℕ} (h : TriplingMersenneSupport.S B) :
    OneFamilyChainEndToEnd.V B = B :=
  TriplingOneFamilySparseRequests.rank_at_sparse h

private theorem rt_V_off {d : ℕ} (h : d % 144 ≠ 10) :
    OneFamilyChainEndToEnd.V d = 9*196609*d := by
  have hs : ¬ TriplingOneFamilySparseRequests.sparse Nat.size
      TriplingMersenneSupport.paperRequests d = true := fun hh => h (S_mod144 hh)
  show (if TriplingOneFamilySparseRequests.sparse Nat.size
      TriplingMersenneSupport.paperRequests d = true then d else 9*196609*d) = _
  rw [if_neg hs]

/-- (3) Theorem A: the width-576 window. -/
theorem bottom_window {c B : ℕ} (hc : 577 ≤ c) (bot : TriplingNineStackedThree.Bottom c)
    (hB : TriplingMersenneSupport.S B)
    (compat : ∀ d, 0 < d → d % 9 = 1 → TriplingNineStackedThree.rank d <
      TriplingNineStackedThree.rank c → OneFamilyChainEndToEnd.V d < OneFamilyChainEndToEnd.V B) :
    9*196609*(c-576) < B := by
  have botd : TriplingNineStackedThree.Bottom (c-576) := by
    unfold TriplingNineStackedThree.Bottom at bot ⊢; omega
  have pos : 0 < c-576 := by omega
  have m9 : (c-576) % 9 = 1 := by
    unfold TriplingNineStackedThree.Bottom at botd; omega
  have off : (c-576) % 144 ≠ 10 := by
    unfold TriplingNineStackedThree.Bottom at botd; omega
  have lt : TriplingNineStackedThree.rank (c-576) < TriplingNineStackedThree.rank c := by
    rw [rt_rank_bottom botd, rt_rank_bottom bot]; omega
  have key := compat (c-576) pos m9 lt
  rwa [rt_V_off off, rt_V_S hB] at key

/-- (4) Theorem B: no compatibility from a point of S at the stacked rank. -/
theorem stacked_not_compat {B : ℕ} (hB : TriplingMersenneSupport.S B) (pos : 0 < B) :
    ∃ d, 0 < d ∧ d % 9 = 1 ∧ TriplingNineStackedThree.rank d < TriplingNineStackedThree.rank B ∧
      OneFamilyChainEndToEnd.V B ≤ OneFamilyChainEndToEnd.V d := by
  have h144 := S_mod144 hB
  refine ⟨244 + 576*((B+575)/576), by omega, by omega, ?_, ?_⟩
  · have bot : TriplingNineStackedThree.Bottom (244 + 576*((B+575)/576)) := by
      unfold TriplingNineStackedThree.Bottom; omega
    rw [rt_rank_bottom bot, rt_rank_five h144]
    have hw : 100 ≤ TriplingNineStackedThree.weight 5 := by
      show 100 ≤ 24583*2308*3073*3641^2
      norm_num
    have hB10 : 10 ≤ B := by omega
    have hd : 244 + 576*((B+575)/576) ≤ B + 819 := by omega
    nlinarith
  · rw [rt_V_S hB, rt_V_off (by omega)]
    omega

#print axioms transfer_of_compat
#print axioms S_mod144
#print axioms bottom_window
#print axioms stacked_not_compat

end CollatzConjecture.RankTransferTest
