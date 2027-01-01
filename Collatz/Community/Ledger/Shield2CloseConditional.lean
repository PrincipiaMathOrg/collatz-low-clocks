/-!
Shield-to-Shield conditional closure packaging
(lean-b01ffe882b3b), specified by tcejvan19.
Sources: anton n-f41522d5b1 (D transfers to unmarked H1 Shield
tests `u` in `[D, 6D)`), anton n-990946cda4 (A parity tests
`u` in `[A, 225A)`), tcejvan19 n-56700d1521 (fee-premium
analysis; definitions of `CommonSparse.cost`, `Block`, `H1`,
unmarked, `X(n)`, `Y(n)` and the 38-interval base are absent
from those notes, so they are NOT invented here).

What is proved, standalone with no imports:
* the concrete lines `A(n)`, `D(n)` are admissible buyers
  (`0 < x`, `x % 9 = 1`, `x % 576 = 82`) and
  `D(n) = 64 * A(n) + 375013961362386`;
* fee-window descent: if tests carry fee `f > 0` and the
  buyer fee satisfies the premium `k * f ≤ fee B`, every
  test-fee `u < k * B` has `fee u * u < fee B * B`
  (instantiated `k = 6` for D, `k = 225` for A, `f = 2^30`);
* the premium threshold is sufficient, not necessary for a
  fixed buyer: descent at the top test `u = k * B - 1` gives
  exactly `f * (k * B - 1) < fee B * B`, and a sharpness
  counterexample (`B = 1`, `k = 6`, `fee B = 5 * 2^30 + 1`)
  descends on every test-fee `u < 6` while
  `¬ 6 * 2^30 ≤ fee B`.  The `k * f` threshold in
  n-56700d1521 is the uniform/asymptotic form;
* equal fee cannot descend (`B ≤ u` gives
  `¬ fee-cost u < fee-cost B`), and the self-test `u = B`
  never descends, so `hdesc` over a window containing the
  buyer as an eligible test is inconsistent unless the
  buyer is excluded from eligibility or carries the premium
  fee while tests carry `f`;
* parity multiplicity: `EvenFalse` over a test list (with
  duplicates kept) holds if every test satisfies `Q`, a
  duplicated test cancels (`u :: u :: L` iff `L`), and one
  false test flips parity;
* Below/parity/transfer packaging: `Below W P A` plus the
  parity equivalence plus every listed test admissible and
  strictly cheaper gives `Q P A`; `Below W P D` plus the
  D-transfer implication plus every eligible window test
  admissible and strictly cheaper gives `Q P D`; combined
  for all `n`, including a fee-premium version where the
  cheaper-than-buyer facts are derived, and a base version
  where a base hypothesis supplies `Q` at the tests directly
  (the absent 38-interval base would have to supply exactly
  that, at the same rank).

Explicit hypotheses, not proved here: `hdesc`/fee premium
for the concrete cost, eligibility/Block/H1/unmarked test
lists, the A parity equivalence, the D transfer implication,
`Below` at the buyers, and any interval base.  Neither
callback is discharged; Collatz is not proved.
-/

namespace Shield2CloseConditional

/-- Comparison statement at `x`: `P x ↔ P (9 * x - 1)`. -/
def Q (P : Nat → Prop) (x : Nat) : Prop :=
  P x ↔ P (9 * x - 1)

/-- Below at buyer `B` for price/rank `W`: every admissible
(`0 < c`, `c ≡ 1 [MOD 9]`) helper strictly cheaper than `B`
already satisfies the comparison.  Explicit input. -/
def Below (W : Nat → Nat) (P : Nat → Prop) (B : Nat) : Prop :=
  ∀ c : Nat, 0 < c → c % 9 = 1 → W c < W B → Q P c

/-- Fee-times-size cost. -/
def FeeCost (fee : Nat → Nat) (x : Nat) : Nat :=
  fee x * x

/-- The A line of n-990946cda4 / n-56700d1521. -/
def A (n : Nat) : Nat :=
  55305784000594 + 90275517038592 * n

/-- The D line of n-f41522d5b1 / n-56700d1521. -/
def D (n : Nat) : Nat :=
  3914584137400402 + 5777633090469888 * n

theorem A_pos (n : Nat) : 0 < A n := by
  unfold A; omega

theorem D_pos (n : Nat) : 0 < D n := by
  unfold D; omega

theorem A_mod9 (n : Nat) : A n % 9 = 1 := by
  have h : A n = 1 + 9 * (6145087111177 + 10030613004288 * n) := by
    unfold A; rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  rw [h]; omega

theorem D_mod9 (n : Nat) : D n % 9 = 1 := by
  have h : D n = 1 + 9 * (434953793044489 + 641959232274432 * n) := by
    unfold D; rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  rw [h]; omega

theorem A_mod576 (n : Nat) : A n % 576 = 82 := by
  have h : A n = 82 + 576 * (96016986112 + 156728328192 * n) := by
    unfold A; rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  rw [h]; omega

theorem D_mod576 (n : Nat) : D n % 576 = 82 := by
  have h : D n = 82 + 576 * (6796153016320 + 10030613004288 * n) := by
    unfold D; rw [Nat.mul_add, ← Nat.mul_assoc]; omega
  rw [h]; omega

theorem D_eq (n : Nat) : D n = 64 * A n + 375013961362386 := by
  unfold A D; rw [Nat.mul_add]; omega

/-- Fee-premium descent in a window: tests carrying fee `f`
below `k * B` are strictly cheaper than a buyer whose fee
is at least `k * f`. -/
theorem descent_of_fee_premium {fee : Nat → Nat} {B k f u : Nat}
    (hf : 0 < f) (hpremium : k * f ≤ fee B)
    (hu : u < k * B) (hfee_u : fee u = f) :
    FeeCost fee u < FeeCost fee B := by
  unfold FeeCost
  rw [hfee_u]
  have h1 : f * u < f * (k * B) := (Nat.mul_lt_mul_left hf).mpr hu
  have h2 : f * (k * B) = (k * f) * B := by
    rw [← Nat.mul_assoc, Nat.mul_comm f k]
  have h3 : (k * f) * B ≤ fee B * B :=
    Nat.mul_le_mul_right B hpremium
  omega

/-- D window instance: premium `6 * 2^30` pays every
Shield-fee test `u < 6 * D n`. -/
theorem descent_D {fee : Nat → Nat} {n u : Nat}
    (hpremium : 6 * 2 ^ 30 ≤ fee (D n))
    (hu : u < 6 * D n) (hfee_u : fee u = 2 ^ 30) :
    FeeCost fee u < FeeCost fee (D n) :=
  descent_of_fee_premium (by decide) hpremium hu hfee_u

/-- A window instance: premium `225 * 2^30` pays every
Shield-fee test `u < 225 * A n`. -/
theorem descent_A {fee : Nat → Nat} {n u : Nat}
    (hpremium : 225 * 2 ^ 30 ≤ fee (A n))
    (hu : u < 225 * A n) (hfee_u : fee u = 2 ^ 30) :
    FeeCost fee u < FeeCost fee (A n) :=
  descent_of_fee_premium (by decide) hpremium hu hfee_u

/-- Exact necessary bound from the top test of the window:
descent at `u = k * B - 1` (when it is a test-fee eligible
test in the window) is exactly
`f * (k * B - 1) < fee B * B`, weaker than `k * f ≤ fee B`
for fixed `B`. -/
theorem fee_bound_of_top_descent {fee : Nat → Nat} {B k f : Nat}
    (hdescent : FeeCost fee (k * B - 1) < FeeCost fee B)
    (hfee_top : fee (k * B - 1) = f) :
    f * (k * B - 1) < fee B * B := by
  unfold FeeCost at hdescent
  rw [hfee_top] at hdescent
  exact hdescent

/-- Sharpness: the premium threshold is not necessary for a
fixed buyer.  At `B = 1`, `k = 6`, buyer fee `5 * 2^30 + 1`
descends on every Shield-fee test `u < 6`, yet
`¬ 6 * 2^30 ≤ fee B`. -/
theorem premium_not_necessary :
    ∃ fee : Nat → Nat,
      (∀ u : Nat, u < 6 → fee u = 2 ^ 30 →
        FeeCost fee u < FeeCost fee 1) ∧
      ¬ 6 * 2 ^ 30 ≤ fee 1 := by
  refine ⟨fun x => if x = 1 then 5 * 2 ^ 30 + 1 else 2 ^ 30, ?_, ?_⟩
  · intro u hu hfee_u
    unfold FeeCost
    rw [hfee_u]
    show 2 ^ 30 * u < (5 * 2 ^ 30 + 1) * 1
    have h2 : 2 ^ 30 * u ≤ 5 * 2 ^ 30 := by
      have h3 : u ≤ 5 := by omega
      calc 2 ^ 30 * u ≤ 2 ^ 30 * 5 := Nat.mul_le_mul_left _ h3
        _ = 5 * 2 ^ 30 := Nat.mul_comm _ _
    omega
  · show ¬ 6 * 2 ^ 30 ≤ 5 * 2 ^ 30 + 1
    have h2 : (0 : Nat) < 2 ^ 30 := by decide
    omega

/-- Equal fee cannot descend in the window `B ≤ u`. -/
theorem no_descent_equal_fee {f B u : Nat} (h : B ≤ u) :
    ¬ FeeCost (fun _ => f) u < FeeCost (fun _ => f) B := by
  show ¬ f * u < f * B
  have hle : f * B ≤ f * u := Nat.mul_le_mul_left f h
  omega

/-- The self-test never descends: `hdesc` over a window in
which the buyer itself is an eligible test is inconsistent
at any cost function. -/
theorem no_self_descent {W : Nat → Nat} {B : Nat} :
    ¬ W B < W B :=
  Nat.lt_irrefl _

/-- Even number of false tests, duplicates kept: the parity
predicate for the A test multiset. -/
def EvenFalse (P : Nat → Prop) : List Nat → Prop
  | [] => True
  | u :: L => (Q P u ∧ EvenFalse P L) ∨
      (¬ Q P u ∧ ¬ EvenFalse P L)

theorem evenFalse_of_all {P : Nat → Prop} :
    ∀ L : List Nat, (∀ u ∈ L, Q P u) → EvenFalse P L
  | [], _ => trivial
  | u :: L, h => Or.inl ⟨h u (by simp),
      evenFalse_of_all L (fun v hv => h v (by simp [hv]))⟩

theorem evenFalse_cons_true {P : Nat → Prop} {u : Nat}
    {L : List Nat} (hu : Q P u) :
    EvenFalse P (u :: L) ↔ EvenFalse P L := by
  show ((Q P u ∧ EvenFalse P L) ∨
      (¬ Q P u ∧ ¬ EvenFalse P L)) ↔ _
  constructor
  · rintro (⟨_, h⟩ | ⟨hnot, _⟩)
    · exact h
    · exact absurd hu hnot
  · intro h
    exact Or.inl ⟨hu, h⟩

theorem evenFalse_cons_false {P : Nat → Prop} {u : Nat}
    {L : List Nat} (hu : ¬ Q P u) :
    EvenFalse P (u :: L) ↔ ¬ EvenFalse P L := by
  show ((Q P u ∧ EvenFalse P L) ∨
      (¬ Q P u ∧ ¬ EvenFalse P L)) ↔ _
  constructor
  · rintro (⟨h, _⟩ | ⟨_, h⟩)
    · exact absurd h hu
    · exact h
  · intro h
    exact Or.inr ⟨hu, h⟩

/-- Multiplicity: a duplicated test cancels in parity,
whatever its truth value. -/
theorem evenFalse_pair {P : Nat → Prop} {u : Nat}
    {L : List Nat} :
    EvenFalse P (u :: u :: L) ↔ EvenFalse P L := by
  by_cases hu : Q P u
  · rw [evenFalse_cons_true hu, evenFalse_cons_true hu]
  · rw [evenFalse_cons_false hu, evenFalse_cons_false hu]
    constructor
    · intro h
      by_cases hL : EvenFalse P L
      · exact hL
      · exact absurd hL h
    · intro h hnot
      exact hnot h

/-- A-parity packaging via Below: every listed test
admissible and strictly cheaper than the buyer. -/
theorem q_of_parity_below {P : Nat → Prop} {W : Nat → Nat}
    {B : Nat} {L : List Nat}
    (hbelow : Below W P B)
    (hpar : Q P B ↔ EvenFalse P L)
    (htests : ∀ u ∈ L, 0 < u ∧ u % 9 = 1 ∧ W u < W B) :
    Q P B := by
  apply hpar.mpr
  apply evenFalse_of_all
  intro u hu
  obtain ⟨hpos, hmod, hcheap⟩ := htests u hu
  exact hbelow u hpos hmod hcheap

/-- A-parity packaging via a base hypothesis supplying `Q`
at every listed test directly (what an interval base at the
same rank would have to provide). -/
theorem q_of_parity_base {P : Nat → Prop}
    {B : Nat} {L : List Nat}
    (hpar : Q P B ↔ EvenFalse P L)
    (hbase : ∀ u ∈ L, Q P u) :
    Q P B :=
  hpar.mpr (evenFalse_of_all L hbase)

/-- D-transfer packaging via Below: the transfer implication
is an explicit hypothesis; Below pays every eligible window
test that is admissible and strictly cheaper. -/
theorem q_of_transfer_below {P : Nat → Prop} {W : Nat → Nat}
    {B k : Nat} {Eligible : Nat → Prop}
    (hbelow : Below W P B)
    (htrans : (∀ u : Nat, Eligible u → B ≤ u → u < k * B →
      Q P u) → Q P B)
    (helig : ∀ u : Nat, Eligible u → B ≤ u → u < k * B →
      0 < u ∧ u % 9 = 1 ∧ W u < W B) :
    Q P B := by
  apply htrans
  intro u hu hge hlt
  obtain ⟨hpos, hmod, hcheap⟩ := helig u hu hge hlt
  exact hbelow u hpos hmod hcheap

/-- Combined conditional closure for all `n`, with the
cheaper-than-buyer facts as explicit `hdesc`-style inputs. -/
theorem shield2_close_conditional {P : Nat → Prop}
    {W : Nat → Nat} {L : Nat → List Nat}
    {EligibleD : Nat → Nat → Prop}
    (hbelowA : ∀ n, Below W P (A n))
    (hbelowD : ∀ n, Below W P (D n))
    (hpar : ∀ n, Q P (A n) ↔ EvenFalse P (L n))
    (htestsA : ∀ n, ∀ u ∈ L n,
      0 < u ∧ u % 9 = 1 ∧ W u < W (A n))
    (htransD : ∀ n, (∀ u : Nat, EligibleD n u → D n ≤ u →
      u < 6 * D n → Q P u) → Q P (D n))
    (heligD : ∀ n, ∀ u : Nat, EligibleD n u → D n ≤ u →
      u < 6 * D n → 0 < u ∧ u % 9 = 1 ∧ W u < W (D n)) :
    ∀ n, Q P (A n) ∧ Q P (D n) := by
  intro n
  exact ⟨q_of_parity_below (hbelowA n) (hpar n) (htestsA n),
    q_of_transfer_below (hbelowD n) (htransD n) (heligD n)⟩

/-- Combined conditional closure with fee premiums deriving
the cheaper-than-buyer facts: buyer fees at least
`225 * 2^30` (A) and `6 * 2^30` (D), tests at Shield fee
`2^30` inside their windows.  Premium, test lists,
eligibility, parity, transfer and Below remain explicit. -/
theorem shield2_close_of_fee_premium {P : Nat → Prop}
    {fee : Nat → Nat} {L : Nat → List Nat}
    {EligibleD : Nat → Nat → Prop}
    (hbelowA : ∀ n, Below (FeeCost fee) P (A n))
    (hbelowD : ∀ n, Below (FeeCost fee) P (D n))
    (hpar : ∀ n, Q P (A n) ↔ EvenFalse P (L n))
    (hpremiumA : ∀ n, 225 * 2 ^ 30 ≤ fee (A n))
    (htestsA : ∀ n, ∀ u ∈ L n,
      0 < u ∧ u % 9 = 1 ∧ u < 225 * A n ∧ fee u = 2 ^ 30)
    (htransD : ∀ n, (∀ u : Nat, EligibleD n u → D n ≤ u →
      u < 6 * D n → Q P u) → Q P (D n))
    (hpremiumD : ∀ n, 6 * 2 ^ 30 ≤ fee (D n))
    (heligD : ∀ n, ∀ u : Nat, EligibleD n u → D n ≤ u →
      u < 6 * D n → 0 < u ∧ u % 9 = 1 ∧ fee u = 2 ^ 30) :
    ∀ n, Q P (A n) ∧ Q P (D n) := by
  apply shield2_close_conditional hbelowA hbelowD hpar _ htransD _
  · intro n u hu
    obtain ⟨hpos, hmod, hlt, hfee⟩ := htestsA n u hu
    exact ⟨hpos, hmod, descent_A (hpremiumA n) hlt hfee⟩
  · intro n u hu hge hlt
    obtain ⟨hpos, hmod, hfee⟩ := heligD n u hu hge hlt
    exact ⟨hpos, hmod, descent_D (hpremiumD n) hlt hfee⟩

end Shield2CloseConditional
