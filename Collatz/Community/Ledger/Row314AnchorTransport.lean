import Collatz.Community.Ledger.Row314AnchorFloorChains
import Collatz.Community.Ledger.Row314AnchorCylinders

/-! Row 314 anchor transport: one rule moves a Floor-bought ball to infinitely many balls.

A caller `h` (even, so `parent h ≡ 82 mod 576`) is `Bought` if it has a helper chain whose helpers
are `LowDonors`, on row 2098 mod 2304, not `Raised`, `Live`, and below `2^30·parent h`. At every
`Row314MiddleRaise.weight E L` such a helper costs exactly its value (`unit_of_low`), and the caller
costs at least `2^30` per unit (`caller_fee`). So the price never compares two caller fees.

**Handoff.** Suppose `n` is even and positive, `parent o ≤ parent n`, and for one clock `s`
`T^s (parent n) = parent o` and `T^s (9·parent n − 1) = 9·parent o − 1`, where `T` is `shortcutStep`.
Then `o`'s chain serves `n`, unchanged (`ball_handoff`). The helpers stay in the same Floor gates.
Only the caller clocks grow, by `s`.

**Transport law.** Some parity words `w` of length `s` with `o` odd steps lift both arms at once.
If `x ≡ r (mod 2^s)` and `2^s·y = 3^o·x + c₁`, then `T^s x = y` and `T^s (9x−1) = 9y−1`.
This holds exactly when `c(w') = 9c(w) + 3^o − 2^s` for the word `w'` of `9x−1`.
An exhaustive search for s ≤ 22 finds 141 such words with `r ≡ 18 mod 64` (H1 callers) and the
3-adic condition `c₁ ≡ 2^s mod 9`. The shortest is `(s,o,r,c₁) = (16,6,31634,7486)`, proved here as
`lift_step`. Its k-fold iterate (`lift_tower`) has clock `16k`.

**Cut.** `Cut h` holds when `h` hands off (any clock) to a ball of `Row314AnchorFloorChains.Cut`
(h* = −2/3) or to the 2^66 cell `Row314AnchorCylinders.M66`. `cut_pay` has the shape of
`Row314MiddleCombinedCuts.cut_pay`. -/

namespace CollatzConjecture.Row314AnchorTransport

open ThreeLowPairRank (Q)
open ThreeRow224Price (Live)
open Row314SmallerTransfers (Meets)
open Row314CommonRank (parent)
open Row314AnchorTwoHelper (Chain chain_pay)
open Row314LocalizedFootprints (LowDonors)
open private live_of from Collatz.Community.Ledger.Row314AnchorTwoHelper

/-! ### Meets is transitive; a chain moves along meets -/

theorem meets_trans {a b c : ℕ} (h1 : Meets a b) (h2 : Meets b c) : Meets a c := by
  obtain ⟨i, j, e1⟩ := h1
  obtain ⟨k, l, e2⟩ := h2
  refine ⟨k+i, j+l, ?_⟩
  rw [Function.iterate_add_apply, e1, ← Function.iterate_add_apply, Nat.add_comm k j,
    Function.iterate_add_apply, e2, ← Function.iterate_add_apply]

theorem meets_refl (a : ℕ) : Meets a a := ⟨0, 0, rfl⟩

/-- A chain for the caller `b` entered at `x` is a chain for `b'` entered at `x'`. This needs
`x'` to meet `x`, `9b−1` to meet `9b'−1`, and every helper to be priced below `b'`. -/
theorem chain_move {W : ℕ → ℕ} {b b' : ℕ} :
    ∀ (cs : List (ℕ × Bool)) {x x' : ℕ}, Chain W b x cs → Meets x' x → Meets (9*b-1) (9*b'-1) →
      (∀ p ∈ cs, W p.1 < W b') → Chain W b' x' cs
  | [], _, _, ch, m1, m2, _ => meets_trans m1 (meets_trans ch m2)
  | (c, side) :: rest, _, _, ch, m1, m2, pr => by
    obtain ⟨cp, cr, _, m, tail⟩ := ch
    exact ⟨cp, cr, pr (c, side) (by simp), meets_trans m1 m,
      chain_move rest tail (meets_refl _) m2 (fun q hq => pr q (List.mem_cons_of_mem _ hq))⟩

/-! ### Floor-bought callers -/

/-- A unit-fee Floor helper priced below `2^30·b`. -/
def FloorFare (b c : ℕ) : Prop :=
  LowDonors c ∧ c%2304=2098 ∧ ¬Row314OwnThreeFourFive.Raised c ∧ Live c ∧ c < 2^30*b

/-- `o` is bought: one Floor chain of unit helpers, valid at every `Row314MiddleRaise.weight E L`. -/
def Bought (o : ℕ) : Prop :=
  ∃ cs : List (ℕ × Bool), (∀ p ∈ cs, FloorFare (parent o) p.1) ∧
    ∀ (E : ℕ → Prop) (L : ℕ), Chain (Row314MiddleRaise.weight E L) (parent o) (parent o) cs

/-- The handoff relation: `n` even and positive, both arms of `parent n` reach both arms of `parent o` at one clock. -/
def Handoff (n o : ℕ) : Prop :=
  n%2=0 ∧ 0<n ∧ parent o ≤ parent n ∧ ∃ s, shortcutStep^[s] (parent n) = parent o ∧
    shortcutStep^[s] (9*parent n-1) = 9*parent o-1

theorem live_even {n : ℕ} (e : n%2=0) (p : 0<n) : Live (parent n) :=
  live_of n (by omega) (by omega) (by rw [show (4:ℕ)^11 = 4194304 by norm_num]; omega)

theorem row_even {n : ℕ} (e : n%2=0) : parent n % 576 = 82 := by
  show (82+288*n) % 576 = 82; omega

/-- **Ball handoff.** A Floor-bought ball hands its chain to every caller that lifts onto it. -/
theorem ball_handoff {n o : ℕ} (bought : Bought o) (hand : Handoff n o) : Bought n := by
  obtain ⟨e, pos, le, s, e1, e2⟩ := hand
  obtain ⟨cs, units, ch⟩ := bought
  have units' : ∀ p ∈ cs, FloorFare (parent n) p.1 := by
    intro p hp
    obtain ⟨low, five, nr, live, lt⟩ := units p hp
    exact ⟨low, five, nr, live, lt.trans_le (Nat.mul_le_mul_left _ le)⟩
  refine ⟨cs, units', fun E L => chain_move cs (ch E L) ⟨s, 0, e1⟩ ⟨0, s, e2.symm⟩ ?_⟩
  intro p hp
  obtain ⟨low, five, nr, live, lt⟩ := units' p hp
  exact Row314AnchorFloorChains.below_caller (row_even e) (live_even e pos) low five nr live lt E L

theorem bought_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L : ℕ)
    {h : ℕ} (bought : Bought h)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent h)) :
    Q P (parent h) := by
  obtain ⟨cs, -, ch⟩ := bought
  exact chain_pay inv (ch E L) below

/-! ### The transport law: a two-arm lift of clock 16, and its k-fold tower -/

/-- Word `w` of length 16 with 6 odd steps (`x ≡ 31634 mod 2^16`); `9x−1` has a word with the same
odd count and `c(w') = 9·7486 + 3^6 − 2^16 = 2567`. -/
theorem lift_step {x y : ℕ} (hx : x % 65536 = 31634) (hy : 65536*y = 729*x + 7486) :
    shortcutStep^[16] x = y ∧ shortcutStep^[16] (9*x-1) = 9*y-1 := by
  have p16 : (2:ℕ)^16 = 65536 := by norm_num
  obtain ⟨t, rfl⟩ : ∃ t, x = 31634 + 65536*t := ⟨x/65536, by omega⟩
  have ey : y = 352 + 729*t := by omega
  subst ey
  refine ⟨?_, ?_⟩
  · rw [show 31634 + 65536*t = 31634 + 2^16*t by rw [p16], shortcutIterate_add_pow,
      (by decide +kernel : shortcutStep^[16] 31634 = 352),
      (by decide +kernel : shortcutSlope 16 31634 = 729)]
  · rw [show 9*(31634+65536*t)-1 = 284705 + 2^16*(9*t) by rw [p16]; omega, shortcutIterate_add_pow,
      (by decide +kernel : shortcutStep^[16] 284705 = 3167),
      (by decide +kernel : shortcutSlope 16 284705 = 729)]
    omega

/-- **Tower.** A k-step lift sequence `x 0 ← x 1 ← … ← x k` gives one two-arm lift with clock `16k`. -/
theorem lift_tower (x : ℕ → ℕ) :
    ∀ k : ℕ, (∀ j < k, x (j+1) % 65536 = 31634 ∧ 65536 * x j = 729 * x (j+1) + 7486) →
      shortcutStep^[16*k] (x k) = x 0 ∧ shortcutStep^[16*k] (9 * x k - 1) = 9 * x 0 - 1 ∧
        x 0 ≤ x k
  | 0, _ => ⟨by simp, by simp, le_rfl⟩
  | k+1, hx => by
    obtain ⟨a, b, c⟩ := lift_tower x k (fun j hj => hx j (by omega))
    obtain ⟨r, e⟩ := hx k (by omega)
    obtain ⟨s1, s2⟩ := lift_step r e
    refine ⟨?_, ?_, ?_⟩
    · rw [show 16*(k+1) = 16*k+16 by ring, Function.iterate_add_apply, s1, a]
    · rw [show 16*(k+1) = 16*k+16 by ring, Function.iterate_add_apply, s2, b]
    · omega

/-- The tower is a handoff once its top is an even caller and its bottom a caller. -/
theorem tower_handoff {n o k : ℕ} (x : ℕ → ℕ) (e : n%2=0) (p : 0<n) (top : x k = parent n) (bot : x 0 = parent o)
    (hx : ∀ j < k, x (j+1) % 65536 = 31634 ∧ 65536 * x j = 729 * x (j+1) + 7486) : Handoff n o := by
  obtain ⟨a, b, c⟩ := lift_tower x k hx
  rw [top, bot] at a b c
  exact ⟨e, p, c, 16*k, a, b⟩

/-! ### The bases: the five Floor balls at h* = −2/3 and the 2^66 cell -/

section Bases
open Row314AnchorFloorChains

theorem bought_cut {o : ℕ} (cut : Row314AnchorFloorChains.Cut o) : Bought o := by
  rcases cut with ⟨c,b⟩|⟨c,b⟩|⟨c,b⟩|⟨c,b⟩|⟨c,b⟩
  · obtain ⟨z, rfl⟩ := (Ball0.class_iff o).mp ⟨c, b⟩
    refine ⟨_, ?_, fun E L => Ball0.chained E L z⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl
    · obtain ⟨_,_,f,r,l⟩ := Ball0.facts_cA z; exact ⟨Ball0.low_cA z, f, r, Ball0.live_cA z, l⟩
    · obtain ⟨_,_,f,r,l⟩ := Ball0.facts_cC z; exact ⟨Ball0.low_cC z, f, r, Ball0.live_cC z, l⟩
    · obtain ⟨_,_,f,r,l⟩ := Ball0.facts_cB z; exact ⟨Ball0.low_cB z, f, r, Ball0.live_cB z, l⟩
  · obtain ⟨z, rfl⟩ := (Ball1.class_iff o).mp ⟨c, b⟩
    refine ⟨_, ?_, fun E L => Ball1.chained E L z⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl
    · obtain ⟨_,_,f,r,l⟩ := Ball1.facts_cA z; exact ⟨Ball1.low_cA z, f, r, Ball1.live_cA z, l⟩
    · obtain ⟨_,_,f,r,l⟩ := Ball1.facts_cC z; exact ⟨Ball1.low_cC z, f, r, Ball1.live_cC z, l⟩
    · obtain ⟨_,_,f,r,l⟩ := Ball1.facts_cB z; exact ⟨Ball1.low_cB z, f, r, Ball1.live_cB z, l⟩
  · obtain ⟨z, rfl⟩ := (Ball3.class_iff o).mp ⟨c, b⟩
    refine ⟨_, ?_, fun E L => Ball3.chained E L z⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl
    · obtain ⟨_,_,f,r,l⟩ := Ball3.facts_cA z; exact ⟨Ball3.low_cA z, f, r, Ball3.live_cA z, l⟩
    · obtain ⟨_,_,f,r,l⟩ := Ball3.facts_cC z; exact ⟨Ball3.low_cC z, f, r, Ball3.live_cC z, l⟩
    · obtain ⟨_,_,f,r,l⟩ := Ball3.facts_cB z; exact ⟨Ball3.low_cB z, f, r, Ball3.live_cB z, l⟩
  · obtain ⟨z, rfl⟩ := (Ball4.class_iff o).mp ⟨c, b⟩
    refine ⟨_, ?_, fun E L => Ball4.chained E L z⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl
    · obtain ⟨_,_,f,r,l⟩ := Ball4.facts_cA z; exact ⟨Ball4.low_cA z, f, r, Ball4.live_cA z, l⟩
    · obtain ⟨_,_,f,r,l⟩ := Ball4.facts_cB z; exact ⟨Ball4.low_cB z, f, r, Ball4.live_cB z, l⟩
  · obtain ⟨z, rfl⟩ := (Ball5.class_iff o).mp ⟨c, b⟩
    refine ⟨_, ?_, fun E L => Ball5.chained E L z⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl
    · obtain ⟨_,_,f,r,l⟩ := Ball5.facts_cA z; exact ⟨Ball5.low_cA z, f, r, Ball5.live_cA z, l⟩
    · obtain ⟨_,_,f,r,l⟩ := Ball5.facts_cB z; exact ⟨Ball5.low_cB z, f, r, Ball5.live_cB z, l⟩

end Bases

section Cell
open Row314AnchorCylinders

theorem bought_m66 (z : ℕ) : Bought (M66.hh z) := by
  have unit : FloorFare (parent (M66.hh z)) (M66.cc z) := by
    refine ⟨M66.helper_low z, ?_, ?_, M66.helper_live z, M66.helper_lt z⟩
    · rw [M66.cc_form]; omega
    · unfold Row314OwnThreeFourFive.Raised; rw [M66.cc_form]; omega
  refine ⟨[(M66.cc z, false)], fun p hp => ?_, fun E L => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst hp; exact unit
  · obtain ⟨low, five, nr, live, lt⟩ := unit
    have even : M66.hh z % 2 = 0 := (M66.caller z).2
    exact ⟨M66.helper_pos z, by rw [M66.cc_form]; omega,
      Row314AnchorFloorChains.below_caller (row_even even) (live_even even (by show 0 < 49191317529892137642+73786976294838206464*z; omega)) low five nr live lt E L,
      ⟨48, 72, M66.low_arm z⟩, ⟨95, 71, (M66.high_arm z).symm⟩⟩

end Cell

/-! ### The cut -/

/-- Callers that hand off (at any clock) to a Floor ball at h* = −2/3 or to the 2^66 cell. -/
def Cut (h : ℕ) : Prop :=
  ∃ o, Handoff h o ∧ (Row314AnchorFloorChains.Cut o ∨ ∃ z, o = Row314AnchorCylinders.M66.hh z)

theorem cut_bought {h : ℕ} (cut : Cut h) : Bought h := by
  obtain ⟨o, hand, base | ⟨z, rfl⟩⟩ := cut
  · exact ball_handoff (bought_cut base) hand
  · exact ball_handoff (bought_m66 z) hand

theorem cut_pay_at {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (E : ℕ → Prop) (L : ℕ)
    {h : ℕ} (cut : Cut h)
    (below : Row314CommonRank.Below (Row314MiddleRaise.weight E L) P (parent h)) :
    Q P (parent h) :=
  bought_pay inv E L (cut_bought cut) below

/-- The same at the current Middle rank, in the shape of `Row314MiddleCombinedCuts.cut_pay`. -/
theorem cut_pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (L : ℕ) {h : ℕ} (cut : Cut h)
    (below : TriplingAgreementBelowWith (Row314MiddleFootprints.weight L) P (Row314TariffBottom.parent h)) :
    P (Row314TariffBottom.parent h) ↔ P (9 * Row314TariffBottom.parent h - 1) :=
  cut_pay_at inv Row314MiddleFootprints.Allowed L cut below

/-- Every level of the clock-16 tower over a base ball is in the cut. -/
theorem tower_cut {n o k : ℕ} (x : ℕ → ℕ) (e : n%2=0) (p : 0<n) (top : x k = parent n) (bot : x 0 = parent o)
    (hx : ∀ j < k, x (j+1) % 65536 = 31634 ∧ 65536 * x j = 729 * x (j+1) + 7486)
    (base : Row314AnchorFloorChains.Cut o ∨ ∃ z, o = Row314AnchorCylinders.M66.hh z) : Cut n :=
  ⟨o, tower_handoff x e p top bot hx, base⟩

#print axioms ball_handoff
#print axioms lift_tower
#print axioms bought_cut
#print axioms bought_m66
#print axioms cut_pay
#print axioms tower_cut
end CollatzConjecture.Row314AnchorTransport
