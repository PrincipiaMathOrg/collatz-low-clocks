import Collatz.Community.Ledger.OneFamilyCashIntegerTail
import Collatz.Community.Ledger.OneFamilyCashFractionalSearchBound

namespace CollatzConjecture.OneFamilyCashFractionalAdapter

open OneFamilyCashIntegerTail (FractionPrefix prefix_positive prefix_size)
open OneFamilyCashFractionalSearchBound (OddBlock ReverseSearch
  finite_at_fixed_half_count)

/-- A fractional prefix segment whose bottom (integer-entry) end sits at
absolute depth `d0`. `PrefixAbove 0` is exactly `FractionPrefix`. -/
inductive PrefixAbove : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop
  | nil (d0 a : ℕ) : PrefixAbove d0 0 0 0 a a
  | double {d0 f j d a z : ℕ} :
      PrefixAbove d0 f j d a z → PrefixAbove d0 (f + 1) j (d + 1) a z
  | odd {d0 f j d a next z : ℕ} :
      3 * next = a + 2 ^ (d0 + d) → PrefixAbove d0 f j d next z →
        PrefixAbove d0 f (j + 1) (d + 1) a z

theorem prefixAbove_length {d0 f j d a z : ℕ}
    (seg : PrefixAbove d0 f j d a z) : f + j = d := by
  induction seg with
  | nil _ => rfl
  | @double f j d a z rest ih => omega
  | @odd f j d a next z move rest ih => omega

private theorem pow_two_mod_three (x : ℕ) :
    (2 : ℕ) ^ x % 3 = 1 ∨ (2 : ℕ) ^ x % 3 = 2 := by
  induction x with
  | zero => exact Or.inl rfl
  | succ x ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> decide

theorem prefixAbove_start_pos {d0 f j d a z : ℕ}
    (seg : PrefixAbove d0 f j d a z) : 0 < z → 0 < a := by
  induction seg with
  | nil a => intro hz; exact hz
  | @double f j d a z rest ih => intro hz; exact ih hz
  | @odd f j d a next z move rest ih =>
    intro hz
    have hnext : 0 < next := ih hz
    rcases pow_two_mod_three (d0 + d) with hm | hm <;> omega

theorem prefixAbove_size {d0 f j d a z : ℕ}
    (seg : PrefixAbove d0 f j d a z) :
    ∀ (M : ℕ), 0 < M → a ≤ 2 ^ (d0 + d) * M → z ≤ 2 ^ (d0 + f) * M := by
  induction seg with
  | nil _ => intro M _ bound; simpa using bound
  | @double f j d a z rest ih =>
    intro M hM bound
    have e1 : (2 : ℕ) ^ (d0 + (d + 1)) * M = 2 ^ (d0 + d) * (2 * M) := by
      rw [show d0 + (d + 1) = (d0 + d) + 1 from by omega, pow_succ]; ring
    rw [e1] at bound
    have h := ih (2 * M) (by omega) bound
    have e2 : (2 : ℕ) ^ (d0 + (f + 1)) * M = 2 ^ (d0 + f) * (2 * M) := by
      rw [show d0 + (f + 1) = (d0 + f) + 1 from by omega, pow_succ]; ring
    rwa [e2]
  | @odd f j d a next z move rest ih =>
    intro M hM bound
    have hpow : (2 : ℕ) ^ (d0 + (d + 1)) = 2 * 2 ^ (d0 + d) := by
      rw [show d0 + (d + 1) = (d0 + d) + 1 from by omega, pow_succ]; ring
    rw [hpow] at bound
    have hX : 2 ^ (d0 + d) ≤ 2 ^ (d0 + d) * M := Nat.le_mul_of_pos_right _ hM
    have hbound2 : (2 * 2 ^ (d0 + d)) * M = 2 * (2 ^ (d0 + d) * M) := by ring
    rw [hbound2] at bound
    exact ih M hM (by omega)

/-- Oddness propagates downward from the top of a segment: every state at
positive absolute depth has odd numerator when the top numerator is odd. -/
theorem prefixAbove_end_odd {d0 f j d a z : ℕ}
    (seg : PrefixAbove d0 f j d a z) : a % 2 = 1 → 1 ≤ d0 → z % 2 = 1 := by
  induction seg with
  | nil a => intro ha _; exact ha
  | @double f j d a z rest ih => intro ha hd0; exact ih ha hd0
  | @odd f j d a next z move rest ih =>
    intro ha hd0
    have h2 : (2 : ℕ) ^ (d0 + d) % 2 = 0 := by
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
        (show d0 + d ≠ 0 by omega)
      rw [hm, pow_succ]; omega
    have hnext : next % 2 = 1 := by omega
    exact ih hnext hd0

theorem oddBlock_append {k d x z : ℕ} (h : OddBlock k d x z) :
    2 ^ (d + k) < 3 * z → OddBlock (k + 1) d x (3 * z - 2 ^ (d + k)) := by
  induction h with
  | nil d a =>
    intro hlt
    simpa using OddBlock.step (by simpa using hlt)
      (OddBlock.nil (d + 1) (3 * a - 2 ^ d))
  | @step k d a z hpos sub ih =>
    intro hlt
    rw [show d + (k + 1) = d + 1 + k from by omega] at hlt ⊢
    exact OddBlock.step hpos (ih hlt)

/-- A pure odd segment reverses to a single odd block. -/
theorem oddBlock_of_prefixAbove {d0 f j d a z : ℕ}
    (seg : PrefixAbove d0 f j d a z) :
    f = 0 → j = d → 0 < z → OddBlock j d0 z a := by
  induction seg with
  | nil a => intro _ _ _; exact OddBlock.nil _ _
  | @double f j d a z rest ih => intro hf _ _; exfalso; omega
  | @odd f j d a next z move rest ih =>
    intro hf hd hzpos
    have hd' : j = d := by omega
    have hnextpos : 0 < next := prefixAbove_start_pos rest hzpos
    have hapos : 0 < a :=
      prefixAbove_start_pos (PrefixAbove.odd move rest) hzpos
    have hblock := ih hf hd' hzpos
    have happ := oddBlock_append hblock (by rw [hd']; omega)
    have heq : 3 * next - 2 ^ (d0 + j) = a := by rw [hd']; omega
    rwa [heq] at happ

/-- Strip the bottom odd block and its separating double from a segment
with at least one double. -/
theorem strip_bottom {d0 f j d a z : ℕ} (seg : PrefixAbove d0 f j d a z) :
    0 < f → ∃ k a1 f' j' du,
      PrefixAbove d0 0 k k a1 z ∧ PrefixAbove (d0 + k + 1) f' j' du a a1 ∧
      f = f' + 1 ∧ d0 + d = (d0 + k + 1) + du := by
  induction seg with
  | nil _ => intro hf; exfalso; omega
  | @double f j d a z rest ih =>
    intro _
    by_cases hf0 : f = 0
    · subst hf0
      have hd : j = d := by have h := prefixAbove_length rest; omega
      subst hd
      exact ⟨j, a, 0, 0, 0, rest, PrefixAbove.nil _ _, rfl, by omega⟩
    · obtain ⟨k, a1, f', j', du, lower, upper, hf', hd⟩ := ih (by omega)
      exact ⟨k, a1, f' + 1, j', du + 1, lower, PrefixAbove.double upper,
        by omega, by omega⟩
  | @odd f j d a next z move rest ih =>
    intro hf
    obtain ⟨k, a1, f', j', du, lower, upper, hf', hd⟩ := ih hf
    exact ⟨k, a1, f', j' + 1, du + 1, lower,
      PrefixAbove.odd (by rw [← hd]; exact move) upper, hf', by omega⟩

/-- Main induction on the double count, stripping bottom blocks. The
budget `F` is the total reverse D budget; `F - f` is the number of D
moves above the segment, which bounds the top magnitude. -/
theorem reverseSearch_of_prefixAbove : ∀ (f : ℕ) {d0 j d a z : ℕ}
    (seg : PrefixAbove d0 f j d a z) (F : ℕ),
    f ≤ F → z ≠ 2 ^ d0 → 0 < z → a ≤ 2 ^ (d0 + d + (F - f)) →
    (a % 2 = 1 ∨ d0 + d = 0) → 0 < a →
    ReverseSearch F d0 z (d0 + d) a := by
  intro f
  induction f with
  | zero =>
    intro d0 j d a z seg F _ hoff hpos hmag _ hposa
    have hd : d = j := by have h := prefixAbove_length seg; omega
    subst hd
    exact ReverseSearch.last (oddBlock_of_prefixAbove seg rfl rfl hpos) hoff
      hposa (by simpa using hmag)
  | succ f ih =>
    intro d0 j d a z seg F hfF hoff hpos hmag haodd hposa
    obtain ⟨k, a1, f', j', du, lower, upper, hf', hd⟩ :=
      strip_bottom seg (by omega)
    have hf'eq : f' = f := by omega
    rw [hf'eq] at upper
    obtain ⟨F', hF⟩ : ∃ F', F = F' + 1 := ⟨F - 1, by omega⟩
    subst hF
    have hlen : f + 1 + j = d := prefixAbove_length seg
    have haodd_a : a % 2 = 1 := by
      rcases haodd with h | h
      · exact h
      · exfalso; omega
    have ha1odd : a1 % 2 = 1 := prefixAbove_end_odd upper haodd_a (by omega)
    have hMpow : a ≤ 2 ^ ((d0 + k + 1) + du) * 2 ^ (F' - f) := by
      rw [← pow_add]
      have e : (d0 + k + 1) + du + (F' - f) =
          d0 + d + ((F' + 1) - (f + 1)) := by omega
      rw [e]; exact hmag
    have ha1le : a1 ≤ 2 ^ (d0 + k + 1 + f) * 2 ^ (F' - f) :=
      prefixAbove_size upper _ (by positivity) hMpow
    have hcap : a1 ≤ 2 ^ (d0 + k + (F' + 1)) := by
      refine ha1le.trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have hposa1 : 0 < a1 := prefixAbove_start_pos lower hpos
    have hoffupper : a1 ≠ 2 ^ (d0 + k + 1) := by
      have h2 : (2 : ℕ) ^ (d0 + k + 1) % 2 = 0 := by
        rw [pow_succ]; omega
      intro he; omega
    have hmagupper : a ≤ 2 ^ ((d0 + k + 1) + du + (F' - f)) := by
      have e : (d0 + k + 1) + du + (F' - f) =
          d0 + d + ((F' + 1) - (f + 1)) := by omega
      rw [e]; exact hmag
    have sub := ih upper F' (by omega) hoffupper hposa1 hmagupper
      (Or.inl haodd_a) hposa
    rw [← hd] at sub
    exact ReverseSearch.more (oddBlock_of_prefixAbove lower rfl rfl hpos) hoff
      hposa1 hcap sub

theorem toPrefixAbove {f j d a z : ℕ} (trail : FractionPrefix f j d a z) :
    PrefixAbove 0 f j d a z := by
  induction trail with
  | nil a => exact PrefixAbove.nil 0 a
  | @double f j d a z rest ih => exact PrefixAbove.double ih
  | @odd f j d a next z move rest ih =>
    exact PrefixAbove.odd (by simpa using move) ih

theorem cycle_ne_one {M : ℕ} (cycle : M = 5 ∨ M = 7 ∨ M = 10) : M ≠ 1 := by
  rcases cycle with rfl | rfl | rfl <;> decide

/-- The adapter: a genuine fractional prefix ending in the signed cycle
induces a reverse search with the same fractional D budget. -/
theorem fractionPrefix_to_reverseSearch {f j tau M : ℕ}
    (trail : FractionPrefix f j tau 1 M) (cycle : M = 5 ∨ M = 7 ∨ M = 10) :
    ReverseSearch f 0 M tau 1 := by
  have hseg := toPrefixAbove trail
  have h := reverseSearch_of_prefixAbove f hseg f le_rfl
    (by simpa using cycle_ne_one cycle)
    (prefix_positive trail (by decide))
    (by simp only [Nat.sub_self, zero_add, add_zero]
        exact Nat.one_le_pow _ _ (by decide))
    (Or.inl (by decide)) (by decide)
  simpa using h

/-- Finite fractional clock at every fixed half budget. -/
theorem fractionPrefix_clock_bound {f j tau M : ℕ}
    (trail : FractionPrefix f j tau 1 M) (cycle : M = 5 ∨ M = 7 ∨ M = 10) :
    tau < 3 ^ (f + 1) * f :=
  finite_at_fixed_half_count (fractionPrefix_to_reverseSearch trail cycle)

end CollatzConjecture.OneFamilyCashFractionalAdapter
