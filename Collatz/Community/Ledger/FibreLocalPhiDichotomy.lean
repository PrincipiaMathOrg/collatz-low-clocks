import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Fibre-local Phi dichotomy (abstract core)

Formalizes jackrichardson's note `n-00ae18c8f1` abstractly.  This is
verification/formalization of that argument, not a new mechanism, and it
discharges neither row-314 callback.

Plain meaning.  Suppose a transport map `Phi` depends only on `h` modulo
some modulus `M` (the congruence case; an itinerary prefix of length `L`
is likewise implied by `h` modulo `2^L`, and capped valuation data by a
fixed modulus, all absorbed into `M` in the source).  Then:

* every fibre of `Phi` contains a whole residue class modulo `M`, and in
  particular the lacunary set `{h0 + M * 2^k}`;
* that lacunary set is infinite, has no 3-term (hence no infinite)
  arithmetic progression, and its exponents below any bound `H` number at
  most `Nat.log 2 H + 1` -- logarithmic counting.  So a collision
  `Phi x = Phi y` is compatible with counting bounds and AP-freeness;
* fibres contain pairs at arbitrary gap, so a collision carries no
  order/rank information;
* a fibre-determined donor mechanism whose paid edge is valid on the
  whole fibre proves `Q` on the whole residue class (fibre-wide `Q`);
  otherwise some point of the same fibre fails `Q`, so the mechanism
  used data beyond the `Phi`-value.  This is the dichotomy.

Connection to Collatz: with `Q h` read as `Q (82 + 288 * h)` at
`Row314ResidualBuyerRank.rank` and `Phi` a congruence/itinerary-prefix
transport, this excludes fibre-local collision mechanisms for the
anti-concentration/counting input (D) of `n-fb8cf12bb6`; it does not
prove that input, and counting/AP-freeness alone imply neither
`noDivergentOrbit` nor `noNontrivialCycle`.  Remaining explicit links:
identification of an actual `Phi` with the congruence/itinerary class
(including the parity-word and capped-valuation reductions to a fixed
modulus), a genuinely non-local collision mechanism or direct `Q(B)`
input, and both callbacks.  Neither callback is discharged and Collatz
is not proved.
-/

namespace FibreLocalPhiDichotomy

/-- The lacunary subset of a residue class: `h0 + M * 2^k`. -/
def Lacunary (h0 M : ℕ) : Set ℕ :=
  {h | ∃ k : ℕ, h = h0 + M * 2 ^ k}

theorem mem_lacunary (h0 M k : ℕ) : h0 + M * 2 ^ k ∈ Lacunary h0 M :=
  ⟨k, rfl⟩

/-- A map factoring through `h % M` is constant on each residue class
modulo `M`: the fibre through `h0` contains the whole class. -/
theorem phi_eq_of_mod_eq {α : Type*} {Phi : ℕ → α} {f : ℕ → α} {M : ℕ}
    (hPhi : ∀ h, Phi h = f (h % M)) {h h0 : ℕ} (hmod : h % M = h0 % M) :
    Phi h = Phi h0 := by
  rw [hPhi h, hPhi h0, hmod]

/-- In particular the whole lacunary set lies in one fibre. -/
theorem phi_lacunary_eq {α : Type*} {Phi : ℕ → α} {f : ℕ → α} {M h0 : ℕ}
    (hPhi : ∀ h, Phi h = f (h % M)) (k : ℕ) :
    Phi (h0 + M * 2 ^ k) = Phi h0 := by
  apply phi_eq_of_mod_eq hPhi
  rw [Nat.add_mul_mod_self_left]

/-- The lacunary set is infinite when `M > 0`. -/
theorem lacunary_infinite {h0 M : ℕ} (hM : 0 < M) :
    (Lacunary h0 M).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨h0 + M * 2 ^ a, mem_lacunary h0 M a, ?_⟩
  have h1 : a < 2 ^ a := Nat.lt_two_pow_self
  have h2 : 2 ^ a ≤ M * 2 ^ a := Nat.le_mul_of_pos_left _ hM
  omega

/-- Exponents are strictly monotone along the lacunary set. -/
theorem exponent_lt_of_lt {h0 M a b : ℕ} (_hM : 0 < M)
    (h : h0 + M * 2 ^ a < h0 + M * 2 ^ b) : a < b := by
  by_contra hba
  simp only [not_lt] at hba
  have hpow : 2 ^ b ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hba
  have := Nat.mul_le_mul_left M hpow
  omega

/-- No 3-term arithmetic progression in the lacunary set: if
`x < y < z` are lacunary with exponents `a < b < c`, then
`x + z = 2 * y` would give `2 ^ a + 2 ^ c = 2 ^ (b + 1)`, but the left
side exceeds `2 ^ c ≥ 2 ^ (b + 1)`. -/
theorem no_three_term_ap {h0 M : ℕ} (hM : 0 < M) {x y z : ℕ}
    (hx : x ∈ Lacunary h0 M) (hy : y ∈ Lacunary h0 M)
    (hz : z ∈ Lacunary h0 M) (hxy : x < y) (hyz : y < z) :
    x + z ≠ 2 * y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  obtain ⟨c, rfl⟩ := hz
  have hab : a < b := exponent_lt_of_lt hM hxy
  have hbc : b < c := exponent_lt_of_lt hM hyz
  intro hsum
  have hpow : 2 ^ a + 2 ^ c = 2 * 2 ^ b := by
    apply Nat.mul_left_cancel hM
    have : M * (2 ^ a + 2 ^ c) = M * (2 * 2 ^ b) := by
      linear_combination hsum
    exact this
  have hle : 2 ^ (b + 1) ≤ 2 ^ c :=
    Nat.pow_le_pow_right (by norm_num) hbc
  rw [pow_succ] at hle
  have hpos : 0 < 2 ^ a := pow_pos (by norm_num) a
  omega

/-- Hence no infinite arithmetic progression either. -/
theorem no_infinite_ap {h0 M : ℕ} (hM : 0 < M) :
    ∀ a d : ℕ, 0 < d → ¬ ∀ k : ℕ, a + d * k ∈ Lacunary h0 M := by
  intro a d hd hall
  have h0 := hall 0
  have h1 := hall 1
  have h2 := hall 2
  simp only [mul_zero, add_zero, mul_one] at h0 h1
  exact no_three_term_ap hM h0 h1 h2 (by omega) (by omega) (by ring)

/-- Logarithmic counting, exponent form: an element `h0 + M * 2 ^ k`
below `H` has `k ≤ Nat.log 2 H`. -/
theorem exponent_le_log {h0 M H k : ℕ} (hM : 0 < M)
    (h : h0 + M * 2 ^ k ≤ H) : k ≤ Nat.log 2 H := by
  apply Nat.le_log_of_pow_le (by norm_num)
  have h1 : 2 ^ k ≤ M * 2 ^ k := Nat.le_mul_of_pos_left _ hM
  omega

/-- Logarithmic counting, cardinality form: at most `Nat.log 2 H + 1`
exponents give elements below `H`. -/
theorem counting_card_le {h0 M H : ℕ} (hM : 0 < M) :
    ((Finset.range (H + 1)).filter
      (fun k => h0 + M * 2 ^ k ≤ H)).card ≤ Nat.log 2 H + 1 := by
  apply le_trans (Finset.card_le_card ?_)
    (by rw [Finset.card_range])
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
  have := exponent_le_log hM hk.2
  omega

/-- Fibres contain lacunary pairs at arbitrary gap: a collision carries
no order or rank information. -/
theorem exists_lacunary_gap_gt {h0 M : ℕ} (hM : 0 < M) (D : ℕ) :
    ∃ x y : ℕ, x ∈ Lacunary h0 M ∧ y ∈ Lacunary h0 M ∧ x + D < y := by
  refine ⟨h0 + M * 2 ^ (D + 1), h0 + M * 2 ^ (D + 2),
    mem_lacunary h0 M _, mem_lacunary h0 M _, ?_⟩
  have h1 : D < 2 ^ (D + 1) :=
    lt_trans Nat.lt_two_pow_self (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have h2 : 2 ^ (D + 1) ≤ M * 2 ^ (D + 1) := Nat.le_mul_of_pos_left _ hM
  have h3 : 2 ^ (D + 2) = 2 * 2 ^ (D + 1) := by ring
  have h4 : M * 2 ^ (D + 2) = M * 2 ^ (D + 1) + M * 2 ^ (D + 1) := by
    rw [h3]; ring
  omega

/-- The same gap statement inside one fibre of a congruence transport. -/
theorem exists_fibre_gap_gt {α : Type*} {Phi : ℕ → α} {f : ℕ → α}
    {M h0 : ℕ} (hM : 0 < M) (hPhi : ∀ h, Phi h = f (h % M)) (D : ℕ) :
    ∃ x y : ℕ, Phi x = Phi h0 ∧ Phi y = Phi h0 ∧ x + D < y := by
  obtain ⟨x, y, ⟨a, rfl⟩, ⟨b, rfl⟩, hgap⟩ := exists_lacunary_gap_gt hM D
  exact ⟨_, _, phi_lacunary_eq hPhi a, phi_lacunary_eq hPhi b, hgap⟩

/-- A donor depending only on the `Phi`-value is constant on fibres. -/
theorem donor_constant_on_fibre {α β : Type*} {Phi : ℕ → α}
    {donor : ℕ → β} {C : α → β} (hdonor : ∀ h, donor h = C (Phi h))
    {x y : ℕ} (hxy : Phi x = Phi y) : donor x = donor y := by
  rw [hdonor x, hdonor y, hxy]

/-- The dichotomy: either the paid edge is valid on the whole fibre --
in which case, for a congruence transport, `Q` holds on the whole
residue class (`fibre_wide_Q` below) -- or some point of the same fibre
fails `Q`, so the mechanism used data beyond the `Phi`-value. -/
theorem fibre_dichotomy {α : Type*} {Phi : ℕ → α} {Q : ℕ → Prop}
    (h0 : ℕ) :
    (∀ h, Phi h = Phi h0 → Q h) ∨
      ∃ h, Phi h = Phi h0 ∧ ¬ Q h := by
  by_cases h : ∀ h, Phi h = Phi h0 → Q h
  · exact Or.inl h
  · obtain ⟨h, hh⟩ := not_forall.mp h
    exact Or.inr ⟨h, not_imp.mp hh⟩

/-- Fibre-wide `Q`: if the edge is valid on the whole fibre of a
congruence transport, `Q` holds on the entire residue class, in
particular at every lacunary point.  This is callback-strength on that
class, not a consequence of a single collision. -/
theorem fibre_wide_Q {α : Type*} {Phi : ℕ → α} {f : ℕ → α} {M h0 : ℕ}
    {Q : ℕ → Prop} (hPhi : ∀ h, Phi h = f (h % M))
    (hedge : ∀ h, Phi h = Phi h0 → Q h) :
    (∀ h, h % M = h0 % M → Q h) ∧ ∀ k, Q (h0 + M * 2 ^ k) :=
  ⟨fun h hmod => hedge h (phi_eq_of_mod_eq hPhi hmod),
   fun k => hedge _ (phi_lacunary_eq hPhi k)⟩

#print axioms phi_eq_of_mod_eq
#print axioms phi_lacunary_eq
#print axioms lacunary_infinite
#print axioms no_three_term_ap
#print axioms no_infinite_ap
#print axioms exponent_le_log
#print axioms counting_card_le
#print axioms exists_lacunary_gap_gt
#print axioms exists_fibre_gap_gt
#print axioms donor_constant_on_fibre
#print axioms fibre_dichotomy
#print axioms fibre_wide_Q

end FibreLocalPhiDichotomy
