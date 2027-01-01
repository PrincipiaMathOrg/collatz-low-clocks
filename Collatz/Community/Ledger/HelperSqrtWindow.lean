import Mathlib
import Collatz.Community.Ledger.SublinearPhiCatalogueBridge

/-!
# The exact backward square-root window of an `H` helper

Part lean-636ecb1992fc, on the landed `TriplingMersenneSupport.S`,
`SublinearPhiGainDichotomy.VH` (`n + phiH n`, `phiH = -⌊√n⌋` on `H : n % 576 = 82`) and the
actual one-family rank `OneFamilyChainEndToEnd.V` (n-463ff5f3fd).

For `c` in `H` (so `c % 144 = 82`), and genuine sparse buyers `B` (so `B % 144 = 10`):

* `window_iff`: `(∃ B, S B ∧ B < c ∧ VH c < VH B) ↔
   (∃ k, 72 + 144 k < Nat.sqrt c ∧ S (c - (72 + 144 k)))`.
  Every gap `d = c - B` is `72 mod 144`, and `d < √c ≤ c` keeps `B = c - d` positive.
* `window`, `mem_window`, `window_length_eq`: the candidate gaps before `S` filtering are the
  list `72 + 144 k`, `k < windowLen (√c)`, of length `0` if `√c ≤ 72`, else `1 + (√c - 73)/144`.
  `window_test`: the comparison exists iff `S (c - d)` for some `d` in that finite list.
* `witness_new`: every witnessed `B` is positive, `c ∉ S`, and `V B ≤ V c` (the comparison is
  unaffordable at the original actual `V`); `witness_is_extra` places it in the `H` branch of
  `SublinearPhiCatalogueBridge.extra_iff`.

The statement is restricted to this witnessed window domain (`H c`, `B ∈ S`, `B < c`), not to
all of `H`.
-/

namespace CollatzConjecture.HelperSqrtWindow

open SublinearPhiGainDichotomy (SRow H VH)
open TriplingMersenneSupport (S)
open OneFamilyChainEndToEnd (V)

theorem helper_row {c : ℕ} (hc : H c) : c % 144 = 82 := by
  have h : c % 576 = 82 := hc
  omega

theorem buyer_row {B : ℕ} (sB : S B) : B % 144 = 10 :=
  SublinearPhiCatalogueBridge.actual_row sB

/-- Every gap from a genuine buyer below an `H` helper is `72 mod 144`. -/
theorem gap_row {B c : ℕ} (hc : H c) (sB : S B) (lt : B < c) : (c - B) % 144 = 72 := by
  have h1 := helper_row hc
  have h2 := buyer_row sB
  omega

/-- **Exact backward window.** -/
theorem window_iff (c : ℕ) (hc : H c) :
    (∃ B, S B ∧ B < c ∧ VH c < VH B) ↔
      (∃ k, 72 + 144 * k < Nat.sqrt c ∧ S (c - (72 + 144 * k))) := by
  constructor
  · rintro ⟨B, sB, lt, gain⟩
    have gap := (SublinearPhiGainDichotomy.discount_gain_iff
      (SublinearPhiCatalogueBridge.actual_row sB) hc lt.le).mp gain
    have hrow := gap_row hc sB lt
    refine ⟨(c - B) / 144, ?_, ?_⟩
    · have e : 72 + 144 * ((c - B) / 144) = c - B := by omega
      rw [e]
      exact gap
    · have e : c - (72 + 144 * ((c - B) / 144)) = B := by omega
      rw [e]
      exact sB
  · rintro ⟨k, hk, sB⟩
    have hsq : Nat.sqrt c ≤ c := Nat.sqrt_le_self c
    refine ⟨c - (72 + 144 * k), sB, by omega, ?_⟩
    apply (SublinearPhiGainDichotomy.discount_gain_iff
      (SublinearPhiCatalogueBridge.actual_row sB) hc (by omega)).mpr
    have e : c - (c - (72 + 144 * k)) = 72 + 144 * k := by omega
    rw [e]
    exact hk

/-! ### The finite candidate list -/

/-- Number of candidate gaps `72 + 144 k < s`. -/
def windowLen (s : ℕ) : ℕ := if s ≤ 72 then 0 else 1 + (s - 73) / 144

theorem lt_windowLen_iff (s k : ℕ) : 72 + 144 * k < s ↔ k < windowLen s := by
  unfold windowLen
  split_ifs <;> omega

/-- The candidate gaps before genuine `S` filtering. -/
def window (c : ℕ) : List ℕ := (List.range (windowLen (Nat.sqrt c))).map (fun k => 72 + 144 * k)

theorem window_length (c : ℕ) : (window c).length = windowLen (Nat.sqrt c) := by
  simp [window]

theorem window_length_eq (c : ℕ) :
    (window c).length = if Nat.sqrt c ≤ 72 then 0 else 1 + (Nat.sqrt c - 73) / 144 := by
  rw [window_length]
  rfl

theorem mem_window (c d : ℕ) :
    d ∈ window c ↔ ∃ k, d = 72 + 144 * k ∧ 72 + 144 * k < Nat.sqrt c := by
  simp only [window, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, rfl, (lt_windowLen_iff _ _).mpr hk⟩
  · rintro ⟨k, rfl, hk⟩
    exact ⟨k, (lt_windowLen_iff _ _).mp hk, rfl⟩

theorem window_nil_of_small (c : ℕ) (h : Nat.sqrt c ≤ 72) : window c = [] := by
  have : (window c).length = 0 := by rw [window_length_eq, if_pos h]
  exact List.eq_nil_of_length_eq_zero this

/-- **Finite test.** The backward comparison exists iff some candidate gap lands in `S`. -/
theorem window_test (c : ℕ) (hc : H c) :
    (∃ B, S B ∧ B < c ∧ VH c < VH B) ↔ ∃ d ∈ window c, S (c - d) := by
  rw [window_iff c hc]
  constructor
  · rintro ⟨k, hk, s⟩
    exact ⟨72 + 144 * k, (mem_window c _).mpr ⟨k, rfl, hk⟩, s⟩
  · rintro ⟨d, hd, s⟩
    obtain ⟨k, rfl, hk⟩ := (mem_window c d).mp hd
    exact ⟨k, hk, s⟩

/-! ### Witnessed comparisons are new at the actual rank -/

theorem witness_new {B c : ℕ} (hc : H c) (sB : S B) (lt : B < c) :
    0 < B ∧ ¬ S c ∧ V B ≤ V c := by
  have h2 := buyer_row sB
  refine ⟨by omega, fun sc => ?_, ?_⟩
  · have h1 := helper_row hc
    have h3 := buyer_row sc
    omega
  · rw [SublinearPhiCatalogueBridge.actual_rank_at_S sB]
    exact le_trans lt.le (SublinearPhiCatalogueBridge.actual_rank_floor c)

/-- A witnessed comparison is exactly an `H`-branch extra comparison of `extra_iff`. -/
theorem witness_is_extra {B c : ℕ} (hc : H c) (sB : S B) (lt : B < c) (gain : VH c < VH B) :
    ¬ S c ∧ B ≤ 1769481 * c ∧ (c < B ∨ H c ∧ B ≤ c ∧ c - B < Nat.sqrt c) :=
  (SublinearPhiCatalogueBridge.extra_iff sB).mp ⟨gain, (witness_new hc sB lt).2.2⟩

end CollatzConjecture.HelperSqrtWindow

#print axioms CollatzConjecture.HelperSqrtWindow.window_iff
#print axioms CollatzConjecture.HelperSqrtWindow.window_test
#print axioms CollatzConjecture.HelperSqrtWindow.window_length_eq
#print axioms CollatzConjecture.HelperSqrtWindow.witness_new
#print axioms CollatzConjecture.HelperSqrtWindow.witness_is_extra
