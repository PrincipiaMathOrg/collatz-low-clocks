import Collatz.Community.Ledger.TriplingMersenneSupport
import Collatz.Community.Ledger.SparseExponentialFamily

/-! One-gate helper of the S ray in the paper sparse set (part lean-b5869bcc9464).

For `t % 2187 = 796`, `N = 37 + 162 t` and `c = (2^(N+11) - 17110)/59049`:
`TriplingMersenneSupport.S c`. Route: `paperRequests[0]? = some ⟨615,576,154,144⟩`,
`c = 154 + 144 (312 + 512 q) ≡ 10 (mod 144)`, source `4c - 1`. Writing
`2^(N-2) = 531441 q + 324959`, the source orbit is exact and affine in `q`:
`4c-1 ↦ 6c-1 ↦ 9c-1`, then the word `OHOOOOHOHHOOH` (13 steps, `2^13 T^13 x = 3^8 x + 15479`)
to `2^(N-2) - 1`, then `T^[j] (2^(N-2)-1) = 3^j 2^(N-2-j) - 1` (`SparseExponentialFamily.odd_run`).
Every state at clocks `0..Nat.size (4c-1)` is `≥ 4c-1`, and `Nat.size (4c-1) ≤ N - 2`, so
`drops (4c-1) (Nat.size (4c-1)) (4c-1) = false` and `sparse_of_request` applies.
-/
namespace CollatzConjecture.TriplingOneGateHelperSupport
open TriplingOneFamilySparseRequests TriplingMersenneSupport SparseExponentialFamily

theorem T_eq (s : ℕ) : shortcutStep s = if s % 2 = 0 then s / 2 else (3 * s + 1) / 2 := by
  split_ifs with h
  · have := step_even (s / 2)
    rwa [show 2 * (s / 2) = s by omega] at this
  · have := step_odd ((s + 1) / 2) (by omega)
    rw [show 2 * ((s + 1) / 2) - 1 = s by omega] at this
    rw [this]; omega

/-- Constant parts of the first 16 source states (`q = 0`). -/
def A : ℕ → ℕ
  | 0 => 180327
  | 1 => 270491
  | 2 => 405737
  | 3 => 608606
  | 4 => 304303
  | 5 => 456455
  | 6 => 684683
  | 7 => 1027025
  | 8 => 1540538
  | 9 => 770269
  | 10 => 1155404
  | 11 => 577702
  | 12 => 288851
  | 13 => 433277
  | 14 => 649916
  | 15 => 324958
  | _ => 0

/-- Slopes in `q` of the first 16 source states. -/
def B : ℕ → ℕ
  | 0 => 294912
  | 1 => 442368
  | 2 => 663552
  | 3 => 995328
  | 4 => 497664
  | 5 => 746496
  | 6 => 1119744
  | 7 => 1679616
  | 8 => 2519424
  | 9 => 1259712
  | 10 => 1889568
  | 11 => 944784
  | 12 => 472392
  | 13 => 708588
  | 14 => 1062882
  | 15 => 531441
  | _ => 0

theorem step_AB (i : ℕ) (hi : i < 15) (q : ℕ) :
    shortcutStep (A i + B i * q) = A (i + 1) + B (i + 1) * q := by
  interval_cases i <;> (simp only [A, B]; rw [T_eq]; split_ifs <;> omega)

theorem iter_AB (q : ℕ) : ∀ i, i ≤ 15 →
    shortcutStep^[i] (A 0 + B 0 * q) = A i + B i * q := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    rw [Function.iterate_succ_apply', ih (by omega), step_AB i (by omega)]

theorem AB_ge (q : ℕ) (i : ℕ) (hi : i ≤ 15) : A 0 + B 0 * q ≤ A i + B i * q := by
  interval_cases i <;> simp only [A, B] <;> omega

/-- The residue of `2^(N-2)` modulo `3^12` on the class `t ≡ 796 (mod 2187)`. -/
theorem pow_mod_class (t : ℕ) (ht : t % 2187 = 796) :
    2 ^ (35 + 162 * t) % 531441 = 324959 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = 796 + 2187 * s := ⟨t / 2187, by omega⟩
  clear ht
  have h1 : 2 ^ 354294 % 531441 = 1 := by decide +kernel
  induction s with
  | zero => decide +kernel
  | succ s ih =>
    rw [show 35 + 162 * (796 + 2187 * (s + 1)) = (35 + 162 * (796 + 2187 * s)) + 354294 by ring,
      pow_add, Nat.mul_mod, ih, h1]
    all_goals norm_num

/-- The source ray `⟨615,576,154,144⟩` is the first paper request. -/
theorem first_request :
    (⟨615, 576, 154, 144⟩ : RequestRay) ∈ paperRequests :=
  List.mem_of_getElem? (show paperRequests[0]? = some ⟨615, 576, 154, 144⟩ from rfl)

/-- The one-gate helper of the S ray lies in the paper sparse set. -/
theorem helper_in_S (t : ℕ) (ht : t % 2187 = 796) :
    S ((2 ^ (37 + 162 * t + 11) - 17110) / 59049) := by
  have hY := pow_mod_class t ht
  obtain ⟨Y, hYdef⟩ : ∃ Y, 2 ^ (35 + 162 * t) = Y := ⟨_, rfl⟩
  rw [hYdef] at hY
  obtain ⟨q, hq⟩ : ∃ q, Y = 531441 * q + 324959 := ⟨Y / 531441, by omega⟩
  have e : 2 ^ (37 + 162 * t + 11) = 8192 * Y := by
    rw [← hYdef, show 37 + 162 * t + 11 = 13 + (35 + 162 * t) by ring, pow_add]; norm_num
  have hc : (2 ^ (37 + 162 * t + 11) - 17110) / 59049 = 45082 + 73728 * q := by
    rw [e, hq]; omega
  rw [hc]
  show sparse Nat.size paperRequests (45082 + 73728 * q) = true
  have hpar : parent ⟨615, 576, 154, 144⟩ (312 + 512 * q) = 45082 + 73728 * q := by
    show 154 + 144 * (312 + 512 * q) = 45082 + 73728 * q; omega
  have hsrc : source ⟨615, 576, 154, 144⟩ (312 + 512 * q) = A 0 + B 0 * q := by
    show 615 + 576 * (312 + 512 * q) = A 0 + B 0 * q
    simp only [A, B]; omega
  rw [← hpar]
  apply sparse_of_request first_request (by decide) (by rw [hpar]; omega)
  rw [hsrc]
  have hsz : Nat.size (A 0 + B 0 * q) ≤ 35 + 162 * t := by
    apply Nat.size_le.2
    rw [hYdef, hq]; simp only [A, B]; omega
  apply drops_false_of_ge
  intro i hi
  rcases (show i ≤ 15 ∨ 15 < i by omega) with h | h
  · rw [iter_AB q i h]; exact AB_ge q i h
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 15 := ⟨i - 15, by omega⟩
    have hj : j ≤ 35 + 162 * t := by omega
    have h15 : A 15 + B 15 * q = 2 ^ (35 + 162 * t) - 1 := by
      rw [hYdef, hq]; simp only [A, B]; omega
    rw [Function.iterate_add_apply, iter_AB q 15 le_rfl, h15, odd_run t j hj]
    have h3 : 2 ^ j ≤ 3 ^ j := Nat.pow_le_pow_left (by norm_num) j
    have h4 : 2 ^ j * 2 ^ (35 + 162 * t - j) ≤ 3 ^ j * 2 ^ (35 + 162 * t - j) :=
      Nat.mul_le_mul_right _ h3
    have e2 : 2 ^ j * 2 ^ (35 + 162 * t - j) = 2 ^ (35 + 162 * t) := by
      rw [← pow_add, Nat.add_sub_cancel' hj]
    have h0 : A 0 + B 0 * q < 2 ^ (35 + 162 * t) := by
      rw [hYdef, hq]; simp only [A, B]; omega
    omega

#print axioms helper_in_S
end CollatzConjecture.TriplingOneGateHelperSupport
