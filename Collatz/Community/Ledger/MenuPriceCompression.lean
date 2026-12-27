import Collatz.Community.Ledger.DonorPriceCompression

/-! # Least common rank for finite AND/OR purchase menus

Part lean-881f543ffdac. This generalizes `DonorPriceCompression` (one donor `f x` per marked caller)
to a finite nonempty list `menus x` of alternative purchases at each marked `x`. Each purchase is a
finite list of helpers, all of which are bought together (AND); the alternatives are OR.

Hypotheses (on the supplied, already filtered menu table):
* `Affordable`: every listed helper `y` of every menu at a marked `x` has `W y < W x`;
* `Nonempty`: `menus x ≠ []` at every marked `x`;
* `Eligible`: every listed helper is positive and `≡ 1 (mod 9)`;
* `Transport`: for every shortcut-invariant `P`, `Q P` at all helpers of one menu gives `Q P x`.

The rank: `walk` with fuel `k` returns `W x` off `S`; on `S` it returns the minimum over menus
of the maximum over helpers of `walk (k-1) y + 1`, where an empty purchase costs `0`.
`best x = walk (W x + 1) x`, which is stationary in the fuel (`stationary`), so it is computable
by bounded executable fuel.

* `fixed`: on `S`, `best x = min over menus of (max over helpers of best y + 1)`; `off`: `best = W` off `S`.
* `best_le`: `best ≤ W`.
* `usable`: each marked `x` has an attaining menu whose helpers are all strictly `best`-cheaper.
* `least`: `best x ≤ U x` for EVERY `U` with `W ≤ U` off `S` and, at each marked `x`, at least
  one menu with all helpers strictly `U`-cheaper. So `best` is the pointwise least such rank.
* `best_uniform`, `best_budgets`: through `RepricingEquivalence`, `Uniform` is unchanged at every
  caller, and `TriplingAgreementBelowWith` is unchanged at every unmarked caller.
* `unary_eq`: with `menus x = [[f x]]` this is exactly `DonorPriceCompression.best`;
  `two_books`: with two alternative books the price is the minimum of the two book prices.

The minimum is over the supplied finite sound menu table. It is not an optimum over all
possible orbit evidence.
-/

namespace CollatzConjecture.MenuPriceCompression
open TwoHelperRankReplay (Q)
open TriplingRankWall (Uniform)

/-- Maximum of `g` over a purchase; the empty purchase costs `0`. -/
def mx (g : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | y :: m => max (g y) (mx g m)

/-- Minimum of `h` over a nonempty list of alternatives (`0` on the empty list). -/
def mn (h : List ℕ → ℕ) : List (List ℕ) → ℕ
  | [] => 0
  | [m] => h m
  | m :: m' :: r => min (h m) (mn h (m' :: r))

theorem mx_ge {g : ℕ → ℕ} : ∀ {m : List ℕ} {y : ℕ}, y ∈ m → g y ≤ mx g m
  | [], _, h => absurd h (List.not_mem_nil)
  | z :: m, y, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact (mx_ge h).trans (le_max_right _ _)

theorem mx_le {g : ℕ → ℕ} {c : ℕ} : ∀ {m : List ℕ}, (∀ y ∈ m, g y ≤ c) → mx g m ≤ c
  | [], _ => Nat.zero_le _
  | z :: m, h => max_le (h z List.mem_cons_self) (mx_le (fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem mx_congr {g g' : ℕ → ℕ} : ∀ {m : List ℕ}, (∀ y ∈ m, g y = g' y) → mx g m = mx g' m
  | [], _ => rfl
  | z :: m, h => by
    simp only [mx]
    rw [h z List.mem_cons_self, mx_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem mn_le {h : List ℕ → ℕ} : ∀ {ms : List (List ℕ)} {m : List ℕ}, m ∈ ms → mn h ms ≤ h m
  | [], _, e => absurd e (List.not_mem_nil)
  | [a], m, e => by
    rcases List.mem_singleton.mp e with rfl
    exact le_refl _
  | a :: b :: r, m, e => by
    simp only [mn]
    rcases List.mem_cons.mp e with rfl | e
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (mn_le e)

theorem mn_attained {h : List ℕ → ℕ} : ∀ {ms : List (List ℕ)}, ms ≠ [] → ∃ m ∈ ms, mn h ms = h m
  | [], ne => absurd rfl ne
  | [a], _ => ⟨a, List.mem_singleton_self a, rfl⟩
  | a :: b :: r, _ => by
    obtain ⟨m, hm, e⟩ := mn_attained (h := h) (ms := b :: r) (List.cons_ne_nil _ _)
    simp only [mn]
    rcases le_total (h a) (mn h (b :: r)) with le | le
    · exact ⟨a, List.mem_cons_self, min_eq_left le⟩
    · exact ⟨m, List.mem_cons_of_mem _ hm, (min_eq_right le).trans e⟩

theorem mn_congr {h h' : List ℕ → ℕ} : ∀ {ms : List (List ℕ)}, (∀ m ∈ ms, h m = h' m) →
    mn h ms = mn h' ms
  | [], _ => rfl
  | [a], e => e a (List.mem_singleton_self a)
  | a :: b :: r, e => by
    simp only [mn]
    rw [e a List.mem_cons_self, mn_congr (fun m hm => e m (List.mem_cons_of_mem _ hm))]

variable (S : ℕ → Prop) [DecidablePred S] (menus : ℕ → List (List ℕ)) (W : ℕ → ℕ)

/-- Fuel-bounded evaluator of the menu price. -/
def walk : ℕ → ℕ → ℕ
  | 0, x => W x
  | k+1, x => if S x then mn (fun m => mx (fun y => walk k y + 1) m) (menus x) else W x

def best (x : ℕ) : ℕ := walk S menus W (W x + 1) x

def Affordable : Prop := ∀ x, S x → ∀ m ∈ menus x, ∀ y ∈ m, W y < W x
def Nonempty : Prop := ∀ x, S x → menus x ≠ []
def Eligible : Prop := ∀ x, S x → ∀ m ∈ menus x, ∀ y ∈ m, 0 < y ∧ y % 9 = 1
def Transport : Prop := ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
  ∀ x, S x → ∀ m ∈ menus x, (∀ y ∈ m, Q P y) → Q P x

variable {S menus W}

theorem walk_off {x : ℕ} (off : ¬S x) : ∀ k, walk S menus W k x = W x
  | 0 => rfl
  | k+1 => by simp only [walk, if_neg off]

/-- Any fuel beyond `W x` gives the same value. -/
theorem stationary (aff : Affordable S menus W) :
    ∀ x k, W x + 1 ≤ k → walk S menus W k x = walk S menus W (W x + 1) x := by
  suffices all : ∀ j x, W x = j → ∀ k, j + 1 ≤ k → walk S menus W k x = walk S menus W (j+1) x by
    intro x k h
    exact all (W x) x rfl k h
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro x eq k hk
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    by_cases hit : S x
    · simp only [walk, if_pos hit]
      apply mn_congr
      intro m hm
      apply mx_congr
      intro y hy
      have small : W y < j := eq ▸ aff x hit m hm y hy
      have a := ih (W y) small y rfl k' (by omega)
      have b := ih (W y) small y rfl j (by omega)
      rw [a, b]
    · rw [walk_off hit, walk_off hit]

theorem off {x : ℕ} (h : ¬S x) : best S menus W x = W x := walk_off h _

theorem fixed (aff : Affordable S menus W) {x : ℕ} (hit : S x) :
    best S menus W x = mn (fun m => mx (fun y => best S menus W y + 1) m) (menus x) := by
  show walk S menus W (W x + 1) x = _
  rw [walk.eq_2, if_pos hit]
  apply mn_congr
  intro m hm
  apply mx_congr
  intro y hy
  have small := aff x hit m hm y hy
  rw [stationary aff y (W x) (by omega)]
  rfl

theorem best_le (aff : Affordable S menus W) (ne : Nonempty S menus) :
    ∀ x, best S menus W x ≤ W x := by
  suffices all : ∀ j x, W x = j → best S menus W x ≤ W x from fun x => all _ x rfl
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro x eq
    by_cases hit : S x
    · obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ (ne x hit)
      rw [fixed aff hit]
      refine (mn_le hm).trans (mx_le ?_)
      intro y hy
      have small := aff x hit m hm y hy
      have := ih (W y) (by omega) y rfl
      omega
    · rw [off hit]

/-- An attaining menu: every helper is strictly cheaper at the new price. -/
theorem usable (aff : Affordable S menus W) (ne : Nonempty S menus) {x : ℕ} (hit : S x) :
    ∃ m ∈ menus x, ∀ y ∈ m, best S menus W y < best S menus W x := by
  obtain ⟨m, hm, e⟩ := mn_attained (h := fun m => mx (fun y => best S menus W y + 1) m) (ne x hit)
  refine ⟨m, hm, fun y hy => ?_⟩
  have := mx_ge (g := fun y => best S menus W y + 1) hy
  rw [fixed aff hit, e]
  omega

/-- `best` is the pointwise least rank that agrees with or exceeds `W` off `S` and
    has one usable menu at every mark. -/
theorem least (aff : Affordable S menus W) {U : ℕ → ℕ}
    (outside : ∀ n, ¬S n → W n ≤ U n)
    (admissible : ∀ x, S x → ∃ m ∈ menus x, ∀ y ∈ m, U y < U x) :
    ∀ x, best S menus W x ≤ U x := by
  suffices all : ∀ j x, W x = j → best S menus W x ≤ U x from fun x => all _ x rfl
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro x eq
    by_cases hit : S x
    · obtain ⟨m, hm, cheap⟩ := admissible x hit
      rw [fixed aff hit]
      refine (mn_le hm).trans (mx_le ?_)
      intro y hy
      have small := aff x hit m hm y hy
      have := ih (W y) (by omega) y rfl
      have := cheap y hy
      omega
    · rw [off hit]; exact outside x hit

theorem marked {V : ℕ → ℕ} (eligible : Eligible S menus) (transport : Transport S menus)
    {x : ℕ} (hit : S x) (cheap : ∃ m ∈ menus x, ∀ y ∈ m, V y < V x) : Uniform V x := by
  intro P inv below
  obtain ⟨m, hm, c⟩ := cheap
  exact transport P inv x hit m hm (fun y hy =>
    below y (eligible x hit m hm y hy).1 (eligible x hit m hm y hy).2 (c y hy))

theorem original (aff : Affordable S menus W) (ne : Nonempty S menus) {x : ℕ} (hit : S x) :
    ∃ m ∈ menus x, ∀ y ∈ m, W y < W x := by
  obtain ⟨m, hm⟩ := List.exists_mem_of_ne_nil _ (ne x hit)
  exact ⟨m, hm, aff x hit m hm⟩

theorem best_uniform (aff : Affordable S menus W) (ne : Nonempty S menus)
    (eligible : Eligible S menus) (transport : Transport S menus) (x : ℕ) :
    Uniform W x ↔ Uniform (best S menus W) x :=
  RepricingEquivalence.uniform (fun _ h => off h)
    (fun _ h => marked eligible transport h (original aff ne h))
    (fun _ h => marked eligible transport h (usable aff ne h)) x

theorem best_budgets (aff : Affordable S menus W) (ne : Nonempty S menus)
    (eligible : Eligible S menus) (transport : Transport S menus) {P : ℕ → Prop}
    (inv : ∀ n, P n ↔ P (shortcutStep n)) {x : ℕ} (unmarked : ¬S x) :
    TriplingAgreementBelowWith W P x ↔ TriplingAgreementBelowWith (best S menus W) P x :=
  RepricingEquivalence.off_budget (fun _ h => off h)
    (fun _ h => marked eligible transport h (original aff ne h) P inv)
    (fun _ h => marked eligible transport h (usable aff ne h) P inv) unmarked

/-- Two alternative books: the price is the cheaper of the two book prices. -/
theorem two_books (aff : Affordable S menus W) {x : ℕ} (hit : S x) {a b : List ℕ}
    (two : menus x = [a, b]) :
    best S menus W x = min (mx (fun y => best S menus W y + 1) a)
      (mx (fun y => best S menus W y + 1) b) := by
  rw [fixed aff hit, two]
  rfl

/-- One donor per mark: exactly the unary `DonorPriceCompression.best`. -/
theorem unary_eq {f : ℕ → ℕ} (old : DonorPriceCompression.Cheaper S f W) :
    ∀ x, best S (fun x => [[f x]]) W x = DonorPriceCompression.best S f W x := by
  have aff : Affordable S (fun x => [[f x]]) W := by
    intro x hit m hm y hy
    have hm' : m = [f x] := List.mem_singleton.mp hm
    subst hm'
    have hy' : y = f x := List.mem_singleton.mp hy
    subst hy'
    exact old x hit
  suffices all : ∀ j x, W x = j →
      best S (fun x => [[f x]]) W x = DonorPriceCompression.best S f W x from fun x => all _ x rfl
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro x eq
    by_cases hit : S x
    · rw [fixed aff hit, DonorPriceCompression.fixed_edge old hit]
      have small := old x hit
      have := ih (W (f x)) (by omega) (f x) rfl
      simp only [mn, mx]
      omega
    · rw [off hit]
      unfold DonorPriceCompression.best
      rw [DonorPriceCompression.rounds_outside _ _ hit]

#print axioms stationary
#print axioms fixed
#print axioms best_le
#print axioms usable
#print axioms least
#print axioms best_uniform
#print axioms best_budgets
#print axioms two_books
#print axioms unary_eq
end CollatzConjecture.MenuPriceCompression
