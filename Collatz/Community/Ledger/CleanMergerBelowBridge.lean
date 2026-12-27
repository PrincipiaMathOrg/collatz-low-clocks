/-!
Clean merger bridge with Below W (lean-faecd940327e),
specified by tcejvan19; source gap note n-df488d12d2, Below
definition n-c792933ef3 (audited n-b84e6372bc):
`Below W P B := ∀ c, 0 < c → c % 9 = 1 → W c < W B → Q P c`,
where `Q P x := P x ↔ P (9 * x - 1)`.

Goal as delegated: a clean merger `T^s B = T^t (9B-1) = y < B`,
no `S`-form `≥ B` except `B` itself, `P` shortcut-invariant, and
Below `W` purchasing invoked helpers, together imply `Q P B`.

Honest scope, proved below rather than assumed:
* the clean merger plus invariance alone already implies `Q P B`
  (`q_of_clean_merger`); the no-`S`-form and Below hypotheses are
  not consumed by that route;
* Below is consumed exactly in the purchase route, where the two
  arms meet the pair of an admissible strictly cheaper helper
  (`q_of_below_invoked_straight` / `_crossed`);
* countermodels show invariance is load-bearing for the merger
  route, and Below + no-`S`-form + invariance without a merger or
  purchase does not imply `Q`.

This is a generic conditional bridge only.  Pointwise clean
mergers / purchases for residual buyers, the concrete `S`, `W`,
`P`, `T` instantiation, and both callbacks remain open.
Neither callback is discharged; Collatz is not proved.
-/

namespace CleanMergerBelowBridge

/-- Comparison statement at `x`: `P x ↔ P (9 * x - 1)`. -/
def Q (P : Nat → Prop) (x : Nat) : Prop :=
  P x ↔ P (9 * x - 1)

/-- Iteration of a step function `T` (concretely the shortcut
step; kept abstract so no concrete dynamics is smuggled in). -/
def iter (T : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter T n (T x)

/-- `P` is invariant under one step of `T`. -/
def Invariant (P : Nat → Prop) (T : Nat → Nat) : Prop :=
  ∀ x : Nat, P x ↔ P (T x)

/-- Below at buyer `B` for price/rank `W`, exactly the
`TriplingAgreementBelowWith` shape of n-c792933ef3: every
admissible (`0 < c`, `c ≡ 1 [MOD 9]`) helper strictly cheaper
than `B` already satisfies the comparison.  Explicit input,
not proved here. -/
def Below (W : Nat → Nat) (P : Nat → Prop) (B : Nat) : Prop :=
  ∀ c : Nat, 0 < c → c % 9 = 1 → W c < W B → Q P c

/-- Clean merger at `B`: the two arms `B` and `9 * B - 1` reach
a common `y` strictly below `B`. -/
def CleanMerger (T : Nat → Nat) (B : Nat) : Prop :=
  ∃ s t y : Nat, y < B ∧ iter T s B = y ∧ iter T t (9 * B - 1) = y

/-- No `S`-form at or above `B` except `B` itself. -/
def NoSFormAbove (S : Nat → Prop) (B : Nat) : Prop :=
  ∀ x : Nat, S x → B ≤ x → x = B

theorem invariant_iterate {P : Nat → Prop} {T : Nat → Nat}
    (hinv : Invariant P T) (n x : Nat) :
    P x ↔ P (iter T n x) := by
  induction n generalizing x with
  | zero => exact Iff.rfl
  | succ n ih => exact (hinv x).trans (ih (x := T x))

/-- Merger route: a clean merger plus invariance alone gives
`Q P B`.  Neither Below nor the no-`S`-form condition is used. -/
theorem q_of_clean_merger {P : Nat → Prop} {T : Nat → Nat}
    {B : Nat} (hinv : Invariant P T) (hmerge : CleanMerger T B) :
    Q P B := by
  obtain ⟨s, t, y, _hy, hs, ht⟩ := hmerge
  have eB : P B ↔ P y := by
    rw [← hs]; exact invariant_iterate hinv s B
  have eC : P (9 * B - 1) ↔ P y := by
    rw [← ht]; exact invariant_iterate hinv t (9 * B - 1)
  exact eB.trans eC.symm

/-- The delegated statement, with every hypothesis explicit:
clean merger, no `S`-form `≥ B` except `B`, invariance, and
Below `W`.  By `q_of_clean_merger` the middle two hypotheses
are stronger than this route needs; they are kept so the
statement matches the part goal verbatim, and the purchase
route below is where Below is actually consumed. -/
theorem q_of_clean_merger_below {P : Nat → Prop} {T W : Nat → Nat}
    {S : Nat → Prop} {B : Nat}
    (hinv : Invariant P T) (hmerge : CleanMerger T B)
    (_hS : NoSFormAbove S B) (_hBelow : Below W P B) :
    Q P B :=
  q_of_clean_merger hinv hmerge

/-- Purchase route, straight pairing: Below purchases the
invoked admissible cheaper helper `c`, and the arms of `B`
meet the arms of `c` straight. -/
theorem q_of_below_invoked_straight {P : Nat → Prop}
    {T W : Nat → Nat} {B c s t : Nat}
    (hinv : Invariant P T) (hBelow : Below W P B)
    (hc0 : 0 < c) (hc9 : c % 9 = 1) (hprice : W c < W B)
    (hs : iter T s B = c) (ht : iter T t (9 * B - 1) = 9 * c - 1) :
    Q P B := by
  have hQc : Q P c := hBelow c hc0 hc9 hprice
  have eB : P B ↔ P c := by
    rw [← hs]; exact invariant_iterate hinv s B
  have eC : P (9 * B - 1) ↔ P (9 * c - 1) := by
    rw [← ht]; exact invariant_iterate hinv t (9 * B - 1)
  exact eB.trans (hQc.trans eC.symm)

/-- Purchase route, crossed pairing. -/
theorem q_of_below_invoked_crossed {P : Nat → Prop}
    {T W : Nat → Nat} {B c s t : Nat}
    (hinv : Invariant P T) (hBelow : Below W P B)
    (hc0 : 0 < c) (hc9 : c % 9 = 1) (hprice : W c < W B)
    (hs : iter T s B = 9 * c - 1) (ht : iter T t (9 * B - 1) = c) :
    Q P B := by
  have hQc : Q P c := hBelow c hc0 hc9 hprice
  have eB : P B ↔ P (9 * c - 1) := by
    rw [← hs]; exact invariant_iterate hinv s B
  have eC : P (9 * B - 1) ↔ P c := by
    rw [← ht]; exact invariant_iterate hinv t (9 * B - 1)
  exact eB.trans (hQc.symm.trans eC.symm)

/-- Assembly: invariance plus (clean merger, or a Below
purchase in either pairing) gives `Q P B`. -/
theorem q_of_merger_or_purchase {P : Nat → Prop}
    {T W : Nat → Nat} {B : Nat}
    (hinv : Invariant P T) (hBelow : Below W P B)
    (h : CleanMerger T B ∨
      ∃ c s t : Nat, 0 < c ∧ c % 9 = 1 ∧ W c < W B ∧
        ((iter T s B = c ∧ iter T t (9 * B - 1) = 9 * c - 1) ∨
         (iter T s B = 9 * c - 1 ∧ iter T t (9 * B - 1) = c))) :
    Q P B := by
  rcases h with hmerge | ⟨c, s, t, hc0, hc9, hprice, hpair⟩
  · exact q_of_clean_merger hinv hmerge
  · rcases hpair with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact q_of_below_invoked_straight hinv hBelow hc0 hc9 hprice hs ht
    · exact q_of_below_invoked_crossed hinv hBelow hc0 hc9 hprice hs ht

/-- Countermodel: invariance is load-bearing.  With `T` constant
`0` both arms merge cleanly below `B = 82`, Below holds
vacuously for constant `W`, and the no-`S`-form condition holds
for `S = {82}`, yet `Q` fails for `P x := x = 82` because `P`
is not invariant. -/
theorem merger_without_invariance_not_q :
    CleanMerger (fun _ => 0) 82 ∧
    NoSFormAbove (fun x => x = 82) 82 ∧
    Below (fun _ => 0) (fun x => x = 82) 82 ∧
    ¬ Q (fun x => x = 82) 82 := by
  refine ⟨⟨1, 1, 0, by decide, rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro x hx _; exact hx
  · intro c _ _ hprice; exact (Nat.lt_irrefl 0 hprice).elim
  · intro hQ
    have : 9 * 82 - 1 = 82 := hQ.mp rfl
    omega

/-- Countermodel: Below + no-`S`-form + invariance, without a
merger or purchase, does not imply `Q`.  With `T = id`,
`P x := x = 82` is invariant, Below holds vacuously for
constant `W`, `S = {82}` has no form above `82` except `82`,
but `Q` at `82` is false and there is no clean merger. -/
theorem below_without_merger_not_q :
    Invariant (fun x => x = 82) id ∧
    NoSFormAbove (fun x => x = 82) 82 ∧
    Below (fun _ => 0) (fun x => x = 82) 82 ∧
    ¬ CleanMerger id 82 ∧
    ¬ Q (fun x => x = 82) 82 := by
  have hiter : ∀ n x : Nat, iter id n x = x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; exact ih x
  refine ⟨fun x => Iff.rfl, fun x hx _ => hx, ?_, ?_, ?_⟩
  · intro c _ _ hprice; exact (Nat.lt_irrefl 0 hprice).elim
  · rintro ⟨s, _t, y, hy, hs, _ht⟩
    rw [hiter s 82] at hs
    omega
  · intro hQ
    have : 9 * 82 - 1 = 82 := hQ.mp rfl
    omega

#print axioms q_of_clean_merger
#print axioms q_of_clean_merger_below
#print axioms q_of_below_invoked_straight
#print axioms q_of_below_invoked_crossed
#print axioms q_of_merger_or_purchase
#print axioms merger_without_invariance_not_q
#print axioms below_without_merger_not_q

end CleanMergerBelowBridge
