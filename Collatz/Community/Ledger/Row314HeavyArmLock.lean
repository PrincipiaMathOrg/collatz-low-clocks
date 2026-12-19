import Collatz.Ledger.MixedResiduesMore
import Mathlib

/-!
# Maximal Mod-81 Lock Automaton, Heavy Cantor Lock, and H1 `(110)^n` Arm Lock

Foundational obstruction module for Principia parts `lean-ba9fb3c40f80` and
`think-a9d4d8cb7889` (`Row314Ray40ThreeGates.open_steps_iff` / `Row314CycleLockNoReroute`):

1. **Maximal Mod-81 Lock & Universal Core-Jump Exclusion** (`LockState81`,
   `lockState81_no_incident`, `lockState81_no_core_jump`):
   Any vertex `x` whose residue mod `81` lies in the `11`-state closed lock SCC
   `{13, 17, 20, 26, 38, 47, 49, 65, 71, 74, 76}` avoids all incident comparisons
   (`x % 81 ≠ 8` and `x % 9 ≠ 1`) AND admits NO `Row314CoreJump` of any price
   (`x + 1 = 2^a * 3^e * w` with `2 ≤ a + e` never gives `2^(a+e-2) * w ≡ 1 (mod 9)`).

2. **Heavy Cantor Lock Automaton `{A = 011, B = 1011}^*`** (`FollowsAB`,
   `cantor_lock_automaton`, `cantor_block_witness`, `cantor_words_disjoint`):
   Infinitely many distinct binary cylinders starting at `x % 81 = 71` (with
   odd density `≥ 2/3` and positive Hausdorff dimension solving `2^{-3s} + 2^{-4s} = 1`)
   stay trapped inside `LockState81` for their entire length, generalizing the single
   periodic cycle `(110)^n`.

3. **Complete H1 `(110)^n` Arm Lock (`lean-ba9fb3c40f80`)** (`lower_arm_no_incident`,
   `upper_arm_no_incident`, `lower_arm_no_core_jump`, `upper_arm_no_core_jump`):
   Proves exact `k = 0..6` mod-81 residues for both H1 arms (`107 + 729q` and `935 + 6561q`),
   shows both enter the mod-81 lock by `k = 5, 6` with `2^(3n-6) ∣ T^6 x₀ + 5`, and
   proves zero incident comparisons and zero core jumps for ALL `k < 3*n`.

4. **Guard Compatibility (`Source` vs. Locks)** (`guard_live314_on_lock`,
   `lock_implies_guard_mod64`):
   Proves that for BOTH H1 lock families `(2*q) % 64 ∈ {32, 40}`, `Row314SeedContraction.Live314 (2*q)`
   (`Guard (2*q)`) holds unconditionally and `(82 + 288*(2*q)) % 256 = 82` (disjoint from
   `Row314BatchJointFrontier.Quarter`).
-/

namespace CollatzConjecture.Row314HeavyArmLock

open Function

set_option maxRecDepth 32000
set_option maxHeartbeats 4000000

/-! ## Section 1: Shortcut Helpers & Maximal Mod-81 Lock Automaton -/

private theorem shortcutStep_even_eq {n : ℕ} (h : n % 2 = 0) :
    shortcutStep n = n / 2 := by
  unfold shortcutStep
  rw [ite_eq_left (Nat.even_iff.mpr h)]

private theorem shortcutStep_odd_eq {n : ℕ} (h : n % 2 = 1) :
    shortcutStep n = (3 * n + 1) / 2 := by
  unfold shortcutStep
  rw [ite_eq_right (by rw [Nat.even_iff]; omega)]

def LockState81 (r : ℕ) : Prop :=
  r = 13 ∨ r = 17 ∨ r = 20 ∨ r = 26 ∨ r = 38 ∨ r = 47 ∨
  r = 49 ∨ r = 65 ∨ r = 71 ∨ r = 74 ∨ r = 76

theorem lockState81_no_incident {x : ℕ} (h : LockState81 (x % 81)) :
    x % 81 ≠ 8 ∧ x % 9 ≠ 1 := by
  rcases h with h | h | h | h | h | h | h | h | h | h | h <;> omega

private theorem not_dvd_two_pow_mul {a w : ℕ} (hw : ¬ 3 ∣ w) : ¬ 3 ∣ 2 ^ a * w := by
  intro hd
  have hcop : Nat.Coprime 3 (2 ^ a) := (by decide : Nat.Coprime 3 2).pow_right a
  exact hw (hcop.dvd_of_dvd_mul_left hd)

private theorem exact_v3_from_bound {x a e w : ℕ}
    (hx : x + 1 = 2 ^ a * 3 ^ e * w) (hw : ¬ 3 ∣ w) (h81 : ¬ 81 ∣ x + 1) :
    e < 4 ∧ 3 ^ e ∣ x + 1 ∧ ¬ 3 ^ (e + 1) ∣ x + 1 := by
  have hde : 3 ^ e ∣ x + 1 := ⟨2 ^ a * w, by rw [hx]; ring⟩
  have hlt : e < 4 := by
    by_contra hge
    have h4 : 4 ≤ e := Nat.le_of_not_lt hge
    exact h81 ((show (81 : ℕ) = 3 ^ 4 by norm_num) ▸ (Nat.pow_dvd_pow 3 h4).trans hde)
  have hndvd : ¬ 3 ^ (e + 1) ∣ x + 1 := by
    intro hd
    rw [hx, show 2 ^ a * 3 ^ e * w = 3 ^ e * (2 ^ a * w) by ring, pow_succ] at hd
    have h3pos : 0 < 3 ^ e := Nat.pow_pos (by decide)
    exact not_dvd_two_pow_mul hw (Nat.dvd_of_mul_dvd_mul_left h3pos hd)
  exact ⟨hlt, hde, hndvd⟩

private theorem core_mod9_mul_eq {x a e w : ℕ}
    (htwo : 2 ≤ a + e) (hx : x + 1 = 2 ^ a * 3 ^ e * w) (hc : (2 ^ (a + e - 2) * w) % 9 = 1) :
    (2 ^ e * (x + 1)) % (9 * 3 ^ e) = 4 * 3 ^ e := by
  have h1 : 2 ^ (a + e) * w = 4 * (2 ^ (a + e - 2) * w) := by
    rw [show a + e = 2 + (a + e - 2) by omega, pow_add, mul_assoc]
    norm_num
  have h2 : 2 ^ e * (x + 1) = 3 ^ e * (2 ^ (a + e) * w) := by
    rw [hx, pow_add]
    ring
  rw [h2, h1]
  have hmod : (4 * (2 ^ (a + e - 2) * w)) % 9 = 4 := by omega
  have hm := Nat.mul_mod_mul_left (3 ^ e) (4 * (2 ^ (a + e - 2) * w)) 9
  rw [hmod] at hm
  rw [Nat.mul_comm 9 (3 ^ e), Nat.mul_comm 4 (3 ^ e)]
  exact hm

theorem lockState81_no_core_jump {x a e w : ℕ} (h : LockState81 (x % 81))
    (htwo : 2 ≤ a + e) (hx : x + 1 = 2 ^ a * 3 ^ e * w) :
    (2 ^ (a + e - 2) * w) % 9 ≠ 1 := by
  intro hc
  by_cases hw3 : 3 ∣ w
  · obtain ⟨w', rfl⟩ := hw3
    rw [show 2 ^ (a + e - 2) * (3 * w') = 3 * (2 ^ (a + e - 2) * w') by ring] at hc
    omega
  have h81_ndvd : ¬ 81 ∣ x + 1 := by
    rcases h with r | r | r | r | r | r | r | r | r | r | r <;> omega
  obtain ⟨hlt, hd, hnd⟩ := exact_v3_from_bound hx hw3 h81_ndvd
  have heq := core_mod9_mul_eq htwo hx hc
  rcases (show e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 by omega) with rfl | rfl | rfl | rfl
  · simp at heq
    rcases h with r | r | r | r | r | r | r | r | r | r | r <;> omega
  · simp only [pow_one, show 9 * 3 = 27 by norm_num, show 4 * 3 = 12 by norm_num] at heq
    have d3 : 3 ∣ x + 1 := by simpa using hd
    have nd9 : ¬ 9 ∣ x + 1 := by simpa using hnd
    have hx81 : x % 81 = 20 ∨ x % 81 = 38 ∨ x % 81 = 47 ∨ x % 81 = 65 ∨ x % 81 = 74 := by
      rcases h with r | r | r | r | r | r | r | r | r | r | r <;> omega
    rcases hx81 with r | r | r | r | r <;> omega
  · simp only [show (2 : ℕ) ^ 2 = 4 by norm_num, show (3 : ℕ) ^ 2 = 9 by norm_num,
      show 9 * 9 = 81 by norm_num, show 4 * 9 = 36 by norm_num] at heq
    have d9 : 9 ∣ x + 1 := by simpa using hd
    have nd27 : ¬ 27 ∣ x + 1 := by simpa using hnd
    have hx81 : x % 81 = 17 ∨ x % 81 = 71 := by
      rcases h with r | r | r | r | r | r | r | r | r | r | r <;> omega
    rcases hx81 with r | r <;> omega
  · simp only [show (2 : ℕ) ^ 3 = 8 by norm_num, show (3 : ℕ) ^ 3 = 27 by norm_num,
      show 9 * 27 = 243 by norm_num, show 4 * 27 = 108 by norm_num] at heq
    have d27 : 27 ∣ x + 1 := by simpa using hd
    have hx81 : x % 81 = 26 := by
      rcases h with r | r | r | r | r | r | r | r | r | r | r <;> omega
    omega

/-! ## Section 2: Heavy Cantor Lock Automaton `{A = 011, B = 1011}^*` -/

private theorem blockA_step_exact (m : ℕ) :
    shortcutStep (8 * m + 6) = 4 * m + 3 ∧
    shortcutStep^[2] (8 * m + 6) = 6 * m + 5 ∧
    shortcutStep^[3] (8 * m + 6) = 9 * m + 8 := by
  have e0 : shortcutStep (8 * m + 6) = 4 * m + 3 := by
    rw [shortcutStep_even_eq (by omega)]; omega
  have e1 : shortcutStep (4 * m + 3) = 6 * m + 5 := by
    rw [shortcutStep_odd_eq (by omega)]; omega
  have e2 : shortcutStep (6 * m + 5) = 9 * m + 8 := by
    rw [shortcutStep_odd_eq (by omega)]; omega
  refine ⟨e0, ?_, ?_⟩
  · change shortcutStep (shortcutStep (8 * m + 6)) = 6 * m + 5
    rw [e0, e1]
  · change shortcutStep (shortcutStep (shortcutStep (8 * m + 6))) = 9 * m + 8
    rw [e0, e1, e2]

private theorem blockB_step_exact (m : ℕ) :
    shortcutStep (16 * m + 9) = 24 * m + 14 ∧
    shortcutStep^[2] (16 * m + 9) = 12 * m + 7 ∧
    shortcutStep^[3] (16 * m + 9) = 18 * m + 11 ∧
    shortcutStep^[4] (16 * m + 9) = 27 * m + 17 := by
  have e0 : shortcutStep (16 * m + 9) = 24 * m + 14 := by
    rw [shortcutStep_odd_eq (by omega)]; omega
  have e1 : shortcutStep (24 * m + 14) = 12 * m + 7 := by
    rw [shortcutStep_even_eq (by omega)]; omega
  have e2 : shortcutStep (12 * m + 7) = 18 * m + 11 := by
    rw [shortcutStep_odd_eq (by omega)]; omega
  have e3 : shortcutStep (18 * m + 11) = 27 * m + 17 := by
    rw [shortcutStep_odd_eq (by omega)]; omega
  refine ⟨e0, ?_, ?_, ?_⟩
  · change shortcutStep (shortcutStep (16 * m + 9)) = 12 * m + 7
    rw [e0, e1]
  · change shortcutStep (shortcutStep (shortcutStep (16 * m + 9))) = 18 * m + 11
    rw [e0, e1, e2]
  · change shortcutStep (shortcutStep (shortcutStep (shortcutStep (16 * m + 9)))) = 27 * m + 17
    rw [e0, e1, e2, e3]

def oddCountAlong : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, x => (if x % 2 = 1 then 1 else 0) + oddCountAlong k (shortcutStep x)

private theorem oddCountAlong_add (m n x : ℕ) :
    oddCountAlong (m + n) x = oddCountAlong m x + oddCountAlong n (shortcutStep^[m] x) := by
  induction m generalizing x with
  | zero => simp [oddCountAlong]
  | succ m ih =>
    rw [Nat.succ_add, oddCountAlong, oddCountAlong, ih (shortcutStep x), iterate_succ_apply]
    omega

theorem blockA_step {x : ℕ} (h81 : x % 81 = 71) (h8 : x % 8 = 6) :
    shortcutStep^[3] x % 81 = 71 ∧ 8 * (shortcutStep^[3] x + 10) = 9 * (x + 10) ∧
    (∀ k < 3, LockState81 (shortcutStep^[k] x % 81)) ∧
    oddCountAlong 3 x = 2 := by
  have hform : x = 8 * (x / 8) + 6 := by omega
  obtain ⟨e1, e2, e3⟩ := blockA_step_exact (x / 8)
  rw [← hform] at e1 e2 e3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e3]; omega
  · rw [e3]; omega
  · intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h81))))))))
    · rw [iterate_one, e1]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))))))
    · rw [e2]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))))))
  · have h0e : x % 2 = 0 := by omega
    have h1o : shortcutStep x % 2 = 1 := by rw [e1]; omega
    have h2o : shortcutStep^[2] x % 2 = 1 := by rw [e2]; omega
    simp only [oddCountAlong]
    rw [h0e, h1o, show shortcutStep (shortcutStep x) = shortcutStep^[2] x from rfl, h2o]
    norm_num

theorem blockB_step {x : ℕ} (h81 : x % 81 = 71) (h16 : x % 16 = 9) :
    shortcutStep^[4] x % 81 = 71 ∧ 16 * shortcutStep^[4] x = 27 * x + 29 ∧
    (∀ k < 4, LockState81 (shortcutStep^[k] x % 81)) ∧
    oddCountAlong 4 x = 3 := by
  have hform : x = 16 * (x / 16) + 9 := by omega
  obtain ⟨e1, e2, e3, e4⟩ := blockB_step_exact (x / 16)
  rw [← hform] at e1 e2 e3 e4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e4]; omega
  · rw [e4]; omega
  · intro k hk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h81))))))))
    · rw [iterate_one, e1]
      exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
    · rw [e2]
      exact Or.inl (by omega)
    · rw [e3]
      exact Or.inr (Or.inr (Or.inl (by omega)))
  · have h0o : x % 2 = 1 := by omega
    have h1e : shortcutStep x % 2 = 0 := by rw [e1]; omega
    have h2o : shortcutStep^[2] x % 2 = 1 := by rw [e2]; omega
    have h3o : shortcutStep^[3] x % 2 = 1 := by rw [e3]; omega
    simp only [oddCountAlong]
    rw [h0o, h1e,
      show shortcutStep (shortcutStep x) = shortcutStep^[2] x from rfl, h2o,
      show shortcutStep (shortcutStep^[2] x) = shortcutStep^[3] x from rfl, h3o]
    norm_num

def FollowsAB : List Bool → ℕ → Prop
  | [], _ => True
  | false :: W, x => x % 8 = 6 ∧ FollowsAB W (shortcutStep^[3] x)
  | true :: W, x => x % 16 = 9 ∧ FollowsAB W (shortcutStep^[4] x)

def wordLen : List Bool → ℕ
  | [] => 0
  | false :: W => 3 + wordLen W
  | true :: W => 4 + wordLen W

def wordOdd : List Bool → ℕ
  | [] => 0
  | false :: W => 2 + wordOdd W
  | true :: W => 3 + wordOdd W

theorem cantor_lock_automaton (W : List Bool) :
    ∀ x, x % 81 = 71 → FollowsAB W x →
      (∀ k < wordLen W, LockState81 (shortcutStep^[k] x % 81)) ∧
      oddCountAlong (wordLen W) x = wordOdd W ∧
      2 * wordLen W ≤ 3 * wordOdd W := by
  induction W with
  | nil =>
    intro x _ _
    refine ⟨fun k hk => by simp [wordLen] at hk, by simp [wordLen, wordOdd, oddCountAlong], by simp [wordLen]⟩
  | cons b W ih =>
    intro x h81 hF
    cases b
    · obtain ⟨hA81, _, hAlock, hAodd⟩ := blockA_step h81 hF.1
      obtain ⟨hWlock, hWodd, _⟩ := ih (shortcutStep^[3] x) hA81 hF.2
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        simp only [wordLen] at hk
        rcases lt_or_ge k 3 with hk3 | hkge
        · exact hAlock k hk3
        · have := hWlock (k - 3) (by omega)
          rwa [← iterate_add_apply, show k - 3 + 3 = k by omega] at this
      · simp only [wordLen, wordOdd]
        rw [oddCountAlong_add, hAodd, hWodd]
      · simp only [wordLen, wordOdd]
        omega
    · obtain ⟨hB81, _, hBlock, hBodd⟩ := blockB_step h81 hF.1
      obtain ⟨hWlock, hWodd, _⟩ := ih (shortcutStep^[4] x) hB81 hF.2
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        simp only [wordLen] at hk
        rcases lt_or_ge k 4 with hk4 | hkge
        · exact hBlock k hk4
        · have := hWlock (k - 4) (by omega)
          rwa [← iterate_add_apply, show k - 4 + 4 = k by omega] at this
      · simp only [wordLen, wordOdd]
        rw [oddCountAlong_add, hBodd, hWodd]
      · simp only [wordLen, wordOdd]
        omega

/-- Distinct equal-block-length Cantor words are mutually disjoint (every block `A` starts even
    and every block `B` starts odd). -/
theorem cantor_words_disjoint {W₁ W₂ : List Bool} (hlen : W₁.length = W₂.length) (hne : W₁ ≠ W₂) :
    ∀ x, ¬ (FollowsAB W₁ x ∧ FollowsAB W₂ x) := by
  induction W₁ generalizing W₂ with
  | nil =>
    cases W₂ with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons b₁ t₁ ih =>
    cases W₂ with
    | nil => simp at hlen
    | cons b₂ t₂ =>
      intro x ⟨h1, h2⟩
      cases b₁ <;> cases b₂
      · refine ih (by simpa using hlen) (fun heq => hne (by subst heq; rfl)) (shortcutStep^[3] x) ⟨h1.2, h2.2⟩
      · have : x % 8 = 6 := h1.1
        have : x % 16 = 9 := h2.1
        omega
      · have : x % 16 = 9 := h1.1
        have : x % 8 = 6 := h2.1
        omega
      · refine ih (by simpa using hlen) (fun heq => hne (by subst heq; rfl)) (shortcutStep^[4] x) ⟨h1.2, h2.2⟩

private theorem mul_inv_add_mod {M a inva r b : ℕ} (hMgt1 : 1 < M) (hr : r < M)
    (hinv : a * inva % M = 1) :
    (a * ((inva * (r + M - b % M)) % M) + b) % M = r := by
  have hMpos : 0 < M := lt_trans Nat.zero_lt_one hMgt1
  have hu_mod : (inva * (r + M - b % M)) % M ≡ inva * (r + M - b % M) [MOD M] :=
    Nat.mod_modEq _ M
  have hmul : a * ((inva * (r + M - b % M)) % M) + b ≡
      (a * inva) * (r + M - b % M) + b [MOD M] := by
    calc a * ((inva * (r + M - b % M)) % M) + b
        ≡ a * (inva * (r + M - b % M)) + b [MOD M] := (hu_mod.mul_left a).add_right b
      _ = (a * inva) * (r + M - b % M) + b := by ring
  have hinv_mod : a * inva ≡ 1 [MOD M] := by
    change (a * inva) % M = 1 % M
    rw [hinv, Nat.mod_eq_of_lt hMgt1]
  have h1 : (a * inva) * (r + M - b % M) + b ≡ 1 * (r + M - b % M) + b [MOD M] :=
    (hinv_mod.mul_right _).add_right b
  have hbm : b % M ≤ M := le_of_lt (Nat.mod_lt b hMpos)
  have hbmod : b % M ≤ b := Nat.mod_le b M
  have hsum : 1 * (r + M - b % M) + b = r + M * (1 + b / M) := by
    have hbd : b - b % M = M * (b / M) := by have := Nat.div_add_mod b M; omega
    calc 1 * (r + M - b % M) + b
        = r + (M - b % M) + b := by omega
      _ = r + M + (b - b % M) := by omega
      _ = r + M + M * (b / M) := by rw [hbd]
      _ = r + M * (1 + b / M) := by ring
  have hmod_r : 1 * (r + M - b % M) + b ≡ r [MOD M] := by
    rw [hsum]
    change (r + M * (1 + b / M)) % M = r % M
    exact Nat.add_mul_mod_self_left r M (1 + b / M)
  have hres : a * ((inva * (r + M - b % M)) % M) + b ≡ r [MOD M] :=
    (hmul.trans h1).trans hmod_r
  change (a * ((inva * (r + M - b % M)) % M) + b) % M = r % M at hres
  rwa [Nat.mod_eq_of_lt hr] at hres

/-- Every Cantor word `W` admits a full congruence witness `r < 2 ^ wordLen W` (any `x ≡ r`
    follows `W`). -/
theorem cantor_block_witness (W : List Bool) :
    ∃ r, r < 2 ^ wordLen W ∧ ∀ x, x % 2 ^ wordLen W = r → FollowsAB W x := by
  induction W with
  | nil =>
    exact ⟨0, by simp [wordLen], fun _ _ => trivial⟩
  | cons b W ih =>
    obtain ⟨r, hr, hW⟩ := ih
    let M := 2 ^ wordLen W
    have hMpos : 0 < M := Nat.pow_pos (by decide)
    cases b
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hMpos) with hM1 | hMgt1
      · have hlen0 : 2 ^ wordLen (false :: W) = 8 := by
          simp only [wordLen, pow_add]
          rw [show 2 ^ wordLen W = 1 from hM1.symm]
          norm_num
        refine ⟨6, by rw [hlen0]; decide, fun x hx => ?_⟩
        have hx8 : x % 8 = 6 := by rwa [hlen0] at hx
        refine ⟨hx8, hW _ ?_⟩
        rw [show 2 ^ wordLen W = 1 from hM1.symm, Nat.mod_one]
        omega
      · have hcop : Nat.Coprime 9 M := (by decide : Nat.Coprime 9 2).pow_right _
        obtain ⟨inv9, _, hinv9⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hMgt1
        let u := (inv9 * (r + M - 8 % M)) % M
        let r' := 8 * u + 6
        have hu : u < M := Nat.mod_lt _ hMpos
        have hr' : r' < 2 ^ wordLen (false :: W) := by
          simp only [wordLen, pow_add]; omega
        refine ⟨r', hr', fun x hx => ?_⟩
        have hpow8 : 2 ^ wordLen (false :: W) = 8 * M := by
          simp only [M, wordLen, pow_add]; norm_num
        have hmod8M : x % (8 * M) = r' := by rwa [← hpow8]
        have hx_decomp : x = 8 * (M * (x / (8 * M)) + u) + 6 := by
          calc x = 8 * M * (x / (8 * M)) + x % (8 * M) := (Nat.div_add_mod x (8 * M)).symm
            _ = 8 * M * (x / (8 * M)) + (8 * u + 6) := by rw [hmod8M]
            _ = 8 * (M * (x / (8 * M)) + u) + 6 := by ring
        have hx8 : x % 8 = 6 := by omega
        have hx3 : shortcutStep^[3] x = 9 * (x / 8) + 8 := by
          have hform : x = 8 * (x / 8) + 6 := by omega
          obtain ⟨_, _, e3⟩ := blockA_step_exact (x / 8)
          rwa [← hform] at e3
        have hxdiv : x / 8 % M = u := by
          have hq : x / 8 = M * (x / (8 * M)) + u := by
            conv_lhs => rw [hx_decomp]
            rw [Nat.mul_add_div (by decide)]
            simp
          rw [hq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hu]
        refine ⟨hx8, hW _ ?_⟩
        rw [hx3]
        have h9mod : (9 * (x / 8) + 8) % 2 ^ wordLen W = (9 * ((x / 8) % M) + 8) % M := by
          change (9 * (x / 8) + 8) % M = (9 * ((x / 8) % M) + 8) % M
          simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        rw [h9mod, hxdiv]
        exact mul_inv_add_mod hMgt1 hr hinv9 (b := 8)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hMpos) with hM1 | hMgt1
      · have hlen0 : 2 ^ wordLen (true :: W) = 16 := by
          simp only [wordLen, pow_add]
          rw [show 2 ^ wordLen W = 1 from hM1.symm]
          norm_num
        refine ⟨9, by rw [hlen0]; decide, fun x hx => ?_⟩
        have hx16 : x % 16 = 9 := by rwa [hlen0] at hx
        refine ⟨hx16, hW _ ?_⟩
        rw [show 2 ^ wordLen W = 1 from hM1.symm, Nat.mod_one]
        omega
      · have hcop : Nat.Coprime 27 M := (by decide : Nat.Coprime 27 2).pow_right _
        obtain ⟨inv27, _, hinv27⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hMgt1
        let u := (inv27 * (r + M - 17 % M)) % M
        let r' := 16 * u + 9
        have hu : u < M := Nat.mod_lt _ hMpos
        have hr' : r' < 2 ^ wordLen (true :: W) := by
          simp only [wordLen, pow_add]; omega
        refine ⟨r', hr', fun x hx => ?_⟩
        have hpow16 : 2 ^ wordLen (true :: W) = 16 * M := by
          simp only [M, wordLen, pow_add]; norm_num
        have hmod16M : x % (16 * M) = r' := by rwa [← hpow16]
        have hx_decomp : x = 16 * (M * (x / (16 * M)) + u) + 9 := by
          calc x = 16 * M * (x / (16 * M)) + x % (16 * M) := (Nat.div_add_mod x (16 * M)).symm
            _ = 16 * M * (x / (16 * M)) + (16 * u + 9) := by rw [hmod16M]
            _ = 16 * (M * (x / (16 * M)) + u) + 9 := by ring
        have hx16 : x % 16 = 9 := by omega
        have hx4 : shortcutStep^[4] x = 27 * (x / 16) + 17 := by
          have hform : x = 16 * (x / 16) + 9 := by omega
          obtain ⟨_, _, _, e4⟩ := blockB_step_exact (x / 16)
          rwa [← hform] at e4
        have hxdiv : x / 16 % M = u := by
          have hq : x / 16 = M * (x / (16 * M)) + u := by
            conv_lhs => rw [hx_decomp]
            rw [Nat.mul_add_div (by decide)]
            simp
          rw [hq, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hu]
        refine ⟨hx16, hW _ ?_⟩
        rw [hx4]
        have h27mod : (27 * (x / 16) + 17) % 2 ^ wordLen W = (27 * ((x / 16) % M) + 17) % M := by
          change (27 * (x / 16) + 17) % M = (27 * ((x / 16) % M) + 17) % M
          simp only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
        rw [h27mod, hxdiv]
        exact mul_inv_add_mod hMgt1 hr hinv27 (b := 17)

/-! ## Section 3: Exact H1 `(110)^n` Arm Lock (`lean-ba9fb3c40f80`) -/

private theorem block110_step_exact (m : ℕ) :
    shortcutStep (8 * m + 3) = 12 * m + 5 ∧
    shortcutStep^[2] (8 * m + 3) = 18 * m + 8 ∧
    shortcutStep^[3] (8 * m + 3) = 9 * m + 4 := by
  have e1 : shortcutStep (8 * m + 3) = 12 * m + 5 := by
    rw [shortcutStep_odd_eq (by omega)]; omega
  have e2 : shortcutStep (12 * m + 5) = 18 * m + 8 := by
    rw [shortcutStep_odd_eq (by omega)]; omega
  have e3 : shortcutStep (18 * m + 8) = 9 * m + 4 := by
    rw [shortcutStep_even_eq (by omega)]; omega
  refine ⟨e1, ?_, ?_⟩
  · change shortcutStep (shortcutStep (8 * m + 3)) = 18 * m + 8
    rw [e1, e2]
  · change shortcutStep (shortcutStep (shortcutStep (8 * m + 3))) = 9 * m + 4
    rw [e1, e2, e3]

private theorem block110_step {x : ℕ} (h81 : x % 81 = 76) (h8 : (x + 5) % 8 = 0) :
    shortcutStep^[3] x % 81 = 76 ∧ 8 * (shortcutStep^[3] x + 5) = 9 * (x + 5) ∧
    shortcutStep x % 81 = 74 ∧ shortcutStep^[2] x % 81 = 71 := by
  have hform : x = 8 * (x / 8) + 3 := by omega
  obtain ⟨e1, e2, e3⟩ := block110_step_exact (x / 8)
  rw [← hform] at e1 e2 e3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e3]; omega
  · rw [e3]; omega
  · rw [e1]; omega
  · rw [e2]; omega

theorem cycle110_lock (m : ℕ) :
    ∀ x, x % 81 = 76 → 2 ^ (3 * m) ∣ x + 5 →
      ∀ k < 3 * m, LockState81 (shortcutStep^[k] x % 81) := by
  induction m with
  | zero => intro x _ _ k hk; omega
  | succ m ih =>
    intro x h81 hd k hk
    have d8 : 8 ∣ 2 ^ (3 * (m + 1)) :=
      ⟨2 ^ (3 * m), by rw [show 3 * (m + 1) = 3 + 3 * m by ring, pow_add]; norm_num⟩
    have h8 : (x + 5) % 8 = 0 := Nat.mod_eq_zero_of_dvd (d8.trans hd)
    obtain ⟨b3, b4, b1, b2⟩ := block110_step h81 h8
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | rfl | big
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h81)))))))))
    · rw [iterate_one]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b1)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl b2))))))))
    · obtain ⟨t, ht⟩ := hd
      have dy : 2 ^ (3 * m) ∣ shortcutStep^[3] x + 5 := by
        refine ⟨9 * t, ?_⟩
        have p : 2 ^ (3 * (m + 1)) = 8 * 2 ^ (3 * m) := by
          rw [show 3 * (m + 1) = 3 + 3 * m by ring, pow_add]; norm_num
        rw [p] at ht
        have : 8 * (shortcutStep^[3] x + 5) = 8 * (2 ^ (3 * m) * (9 * t)) := by
          rw [b4, ht]; ring
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
      have := ih (shortcutStep^[3] x) b3 dy (k - 3) (by omega)
      rwa [← iterate_add_apply, show k - 3 + 3 = k by omega] at this

private theorem lower_step_exact (t : ℕ) :
    let x := 11771 + 46656 * t
    shortcutStep^[1] x = 17657 + 69984 * t ∧
    shortcutStep^[2] x = 26486 + 104976 * t ∧
    shortcutStep^[3] x = 13243 + 52488 * t ∧
    shortcutStep^[4] x = 19865 + 78732 * t ∧
    shortcutStep^[5] x = 29798 + 118098 * t ∧
    shortcutStep^[6] x = 14899 + 59049 * t := by
  have e1 : shortcutStep (11771 + 46656 * t) = 17657 + 69984 * t := by
    rw [shortcutStep_odd_eq (by omega)]; omega
  have e2 : shortcutStep (17657 + 69984 * t) = 26486 + 104976 * t := by
    rw [shortcutStep_odd_eq (by omega)]; omega
  have e3 : shortcutStep (26486 + 104976 * t) = 13243 + 52488 * t := by
    rw [shortcutStep_even_eq (by omega)]; omega
  have e4 : shortcutStep (13243 + 52488 * t) = 19865 + 78732 * t := by
    rw [shortcutStep_odd_eq (by omega)]; omega
  have e5 : shortcutStep (19865 + 78732 * t) = 29798 + 118098 * t := by
    rw [shortcutStep_odd_eq (by omega)]; omega
  have e6 : shortcutStep (29798 + 118098 * t) = 14899 + 59049 * t := by
    rw [shortcutStep_even_eq (by omega)]; omega
  refine ⟨e1, ?_, ?_, ?_, ?_, ?_⟩
  · change shortcutStep (shortcutStep _) = _; rw [e1, e2]
  · change shortcutStep (shortcutStep (shortcutStep _)) = _; rw [e1, e2, e3]
  · change shortcutStep (shortcutStep (shortcutStep (shortcutStep _))) = _; rw [e1, e2, e3, e4]
  · change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep _)))) = _
    rw [e1, e2, e3, e4, e5]
  · change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep _))))) = _
    rw [e1, e2, e3, e4, e5, e6]

private theorem upper_step_exact (t : ℕ) :
    let x := 132155 + 419904 * t
    shortcutStep^[1] x = 198233 + 629856 * t ∧
    shortcutStep^[2] x = 297350 + 944784 * t ∧
    shortcutStep^[3] x = 148675 + 472392 * t ∧
    shortcutStep^[4] x = 223013 + 708588 * t ∧
    shortcutStep^[5] x = 334520 + 1062882 * t ∧
    shortcutStep^[6] x = 167260 + 531441 * t := by
  have e1 : shortcutStep (132155 + 419904 * t) = 198233 + 629856 * t := by
    rw [shortcutStep_odd_eq (by omega)]; omega
  have e2 : shortcutStep (198233 + 629856 * t) = 297350 + 944784 * t := by
    rw [shortcutStep_odd_eq (by omega)]; omega
  have e3 : shortcutStep (297350 + 944784 * t) = 148675 + 472392 * t := by
    rw [shortcutStep_even_eq (by omega)]; omega
  have e4 : shortcutStep (148675 + 472392 * t) = 223013 + 708588 * t := by
    rw [shortcutStep_odd_eq (by omega)]; omega
  have e5 : shortcutStep (223013 + 708588 * t) = 334520 + 1062882 * t := by
    rw [shortcutStep_odd_eq (by omega)]; omega
  have e6 : shortcutStep (334520 + 1062882 * t) = 167260 + 531441 * t := by
    rw [shortcutStep_even_eq (by omega)]; omega
  refine ⟨e1, ?_, ?_, ?_, ?_, ?_⟩
  · change shortcutStep (shortcutStep _) = _; rw [e1, e2]
  · change shortcutStep (shortcutStep (shortcutStep _)) = _; rw [e1, e2, e3]
  · change shortcutStep (shortcutStep (shortcutStep (shortcutStep _))) = _; rw [e1, e2, e3, e4]
  · change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep _)))) = _
    rw [e1, e2, e3, e4, e5]
  · change shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep (shortcutStep _))))) = _
    rw [e1, e2, e3, e4, e5, e6]

private theorem lower_prefix6 {n q : ℕ} (hn : 2 ≤ n) (hd : 2 ^ (3 * n) ∣ (107 + 729 * q) + 5) :
    let x := 107 + 729 * q
    (x % 81 = 26 ∧ shortcutStep^[1] x % 81 = 80 ∧ shortcutStep^[2] x % 81 = 80 ∧
      shortcutStep^[3] x % 81 = 40 ∧ shortcutStep^[4] x % 81 = 20 ∧
      shortcutStep^[5] x % 81 = 71 ∧ shortcutStep^[6] x % 81 = 76) ∧
    64 * (shortcutStep^[6] x + 5) = 81 * (x + 5) ∧
    2 ^ (3 * n - 6) ∣ shortcutStep^[6] x + 5 ∧
    (2 * q) % 64 = 32 ∧
    ∃ t, q = 64 * t + 16 := by
  have hd64 : 64 ∣ (107 + 729 * q) + 5 := (Nat.pow_dvd_pow 2 (by omega : 6 ≤ 3 * n)).trans hd
  have h64 : ((107 + 729 * q) + 5) % 64 = 0 := Nat.mod_eq_zero_of_dvd hd64
  have hq : q = 64 * (q / 64) + 16 := by omega
  have h2q : (2 * q) % 64 = 32 := by omega
  let t := q / 64
  have hx : 107 + 729 * q = 11771 + 46656 * t := by rw [hq]; ring
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := lower_step_exact t
  have hlin : 64 * (shortcutStep^[6] (107 + 729 * q) + 5) = 81 * ((107 + 729 * q) + 5) := by
    rw [hx, s6]; ring
  refine ⟨?_, hlin, ?_, h2q, ⟨t, hq⟩⟩
  · rw [hx, s1, s2, s3, s4, s5, s6]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · obtain ⟨u, hu⟩ := hd
    refine ⟨81 * u, ?_⟩
    have hp : 2 ^ (3 * n) = 64 * 2 ^ (3 * n - 6) := by
      rw [← show 6 + (3 * n - 6) = 3 * n by omega, pow_add]
      norm_num
    rw [hp] at hu
    have hmul : 64 * (shortcutStep^[6] (107 + 729 * q) + 5) = 64 * (2 ^ (3 * n - 6) * (81 * u)) := by
      rw [hlin, hu]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmul

private theorem upper_prefix6 {n q : ℕ} (hn : 2 ≤ n) (hd : 2 ^ (3 * n) ∣ (935 + 6561 * q) + 5) :
    let x := 935 + 6561 * q
    (x % 81 = 44 ∧ shortcutStep^[1] x % 81 = 26 ∧ shortcutStep^[2] x % 81 = 80 ∧
      shortcutStep^[3] x % 81 = 40 ∧ shortcutStep^[4] x % 81 = 20 ∧
      shortcutStep^[5] x % 81 = 71 ∧ shortcutStep^[6] x % 81 = 76) ∧
    64 * (shortcutStep^[6] x + 5) = 81 * (x + 5) ∧
    2 ^ (3 * n - 6) ∣ shortcutStep^[6] x + 5 ∧
    (2 * q) % 64 = 40 ∧
    ∃ t, q = 64 * t + 20 := by
  have hd64 : 64 ∣ (935 + 6561 * q) + 5 := (Nat.pow_dvd_pow 2 (by omega : 6 ≤ 3 * n)).trans hd
  have h64 : ((935 + 6561 * q) + 5) % 64 = 0 := Nat.mod_eq_zero_of_dvd hd64
  have hq : q = 64 * (q / 64) + 20 := by omega
  have h2q : (2 * q) % 64 = 40 := by omega
  let t := q / 64
  have hx : 935 + 6561 * q = 132155 + 419904 * t := by rw [hq]; ring
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := upper_step_exact t
  have hlin : 64 * (shortcutStep^[6] (935 + 6561 * q) + 5) = 81 * ((935 + 6561 * q) + 5) := by
    rw [hx, s6]; ring
  refine ⟨?_, hlin, ?_, h2q, ⟨t, hq⟩⟩
  · rw [hx, s1, s2, s3, s4, s5, s6]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  · obtain ⟨u, hu⟩ := hd
    refine ⟨81 * u, ?_⟩
    have hp : 2 ^ (3 * n) = 64 * 2 ^ (3 * n - 6) := by
      rw [← show 6 + (3 * n - 6) = 3 * n by omega, pow_add]
      norm_num
    rw [hp] at hu
    have hmul : 64 * (shortcutStep^[6] (935 + 6561 * q) + 5) = 64 * (2 ^ (3 * n - 6) * (81 * u)) := by
      rw [hlin, hu]; ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) hmul

/-- Lower H1 arm enters the `(110)` lock at step 6 with exact prefix residues `[26, 80, 80, 40, 20, 71, 76]`
    and has zero incident comparisons for all `k < 3*n`. -/
theorem lower_arm_no_incident {n q : ℕ} (hn : 2 ≤ n) (hd : 2 ^ (3 * n) ∣ (107 + 729 * q) + 5) :
    ∀ k < 3 * n,
      shortcutStep^[k] (107 + 729 * q) % 81 ≠ 8 ∧ shortcutStep^[k] (107 + 729 * q) % 9 ≠ 1 := by
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6⟩, _, hd6, _, _⟩ := lower_prefix6 hn hd
  intro k hk
  rcases lt_or_ge k 6 with hk6 | hkge
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
      hk | hk | hk | hk | hk | hk
    · rw [hk]; simp only [Function.iterate_zero_apply]; omega
    · rw [hk]; omega
    · rw [hk]; omega
    · rw [hk]; omega
    · rw [hk]; omega
    · rw [hk]; omega
  · have hlock := cycle110_lock (n - 2) (shortcutStep^[6] (107 + 729 * q)) r6
      (by rwa [show 3 * (n - 2) = 3 * n - 6 by omega]) (k - 6) (by omega)
    rw [← iterate_add_apply, show k - 6 + 6 = k by omega] at hlock
    exact lockState81_no_incident hlock

/-- Upper H1 arm enters the `(110)` lock at step 6 with exact prefix residues `[44, 26, 80, 40, 20, 71, 76]`
    and has zero incident comparisons for all `k < 3*n`. -/
theorem upper_arm_no_incident {n q : ℕ} (hn : 2 ≤ n) (hd : 2 ^ (3 * n) ∣ (935 + 6561 * q) + 5) :
    ∀ k < 3 * n,
      shortcutStep^[k] (935 + 6561 * q) % 81 ≠ 8 ∧ shortcutStep^[k] (935 + 6561 * q) % 9 ≠ 1 := by
  obtain ⟨⟨r0, r1, r2, r3, r4, r5, r6⟩, _, hd6, _, _⟩ := upper_prefix6 hn hd
  intro k hk
  rcases lt_or_ge k 6 with hk6 | hkge
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
      hk | hk | hk | hk | hk | hk
    · rw [hk]; simp only [Function.iterate_zero_apply]; omega
    · rw [hk]; omega
    · rw [hk]; omega
    · rw [hk]; omega
    · rw [hk]; omega
    · rw [hk]; omega
  · have hlock := cycle110_lock (n - 2) (shortcutStep^[6] (935 + 6561 * q)) r6
      (by rwa [show 3 * (n - 2) = 3 * n - 6 by omega]) (k - 6) (by omega)
    rw [← iterate_add_apply, show k - 6 + 6 = k by omega] at hlock
    exact lockState81_no_incident hlock

private theorem core_mod9_of_linear_e (m : ℕ) {x a e w k : ℕ} (hk : ¬ 3 ∣ k)
    (hx : x + 1 = 2 ^ a * 3 ^ e * w) (heq : x + 1 = 3 ^ m * k) :
    ¬ 3 ∣ w → e = m ∧ 2 ^ a * w = k := by
  intro hw
  have h1 : 3 ^ e * (2 ^ a * w) = 3 ^ m * k := by rw [← heq, hx]; ring
  have hem : e = m := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hd : 3 ^ (e + 1) ∣ 3 ^ m * k := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 hlt) k
      rw [← h1, pow_succ] at hd
      exact not_dvd_two_pow_mul hw (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) hd)
    · have hd : 3 ^ (m + 1) ∣ 3 ^ e * (2 ^ a * w) := dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 hgt) _
      rw [h1, pow_succ] at hd
      exact hk (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) hd)
  subst hem
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h1⟩

private theorem no_core_of_mod81_e0 {x a e w : ℕ} (h81 : x % 81 = 40)
    (htwo : 2 ≤ a + e) (hx : x + 1 = 2 ^ a * 3 ^ e * w) :
    (2 ^ (a + e - 2) * w) % 9 ≠ 1 := by
  intro hc
  by_cases hw3 : 3 ∣ w
  · obtain ⟨w', rfl⟩ := hw3
    rw [show 2 ^ (a + e - 2) * (3 * w') = 3 * (2 ^ (a + e - 2) * w') by ring] at hc
    omega
  obtain ⟨rfl, hkw⟩ := core_mod9_of_linear_e 0 (by omega : ¬ 3 ∣ (x + 1)) hx (by ring) hw3
  have h1 : 4 * (2 ^ (a + 0 - 2) * w) = 2 ^ a * w := by
    rw [show a + 0 - 2 = a - 2 by omega, ← show 2 + (a - 2) = a by omega, pow_add, mul_assoc]
    norm_num
  rw [hkw] at h1
  omega

/-- On the lower H1 arm `107 + 729q`, no `Row314CoreJump` is available for ANY `k < 3*n`. -/
theorem lower_arm_no_core_jump {n q : ℕ} (hn : 2 ≤ n) (hd : 2 ^ (3 * n) ∣ (107 + 729 * q) + 5) :
    ∀ k < 3 * n, ∀ a e w, 2 ≤ a + e →
      shortcutStep^[k] (107 + 729 * q) + 1 = 2 ^ a * 3 ^ e * w →
      (2 ^ (a + e - 2) * w) % 9 ≠ 1 := by
  obtain ⟨⟨_, _, _, r3, r4, r5, r6⟩, _, hd6, _, ⟨t, rfl⟩⟩ := lower_prefix6 hn hd
  obtain ⟨s1, s2, _, _, _, _⟩ := lower_step_exact t
  have hx0 : 107 + 729 * (64 * t + 16) = 11771 + 46656 * t := by ring
  intro k hk a e w htwo hx hc
  by_cases hw3 : 3 ∣ w
  · obtain ⟨w', rfl⟩ := hw3
    rw [show 2 ^ (a + e - 2) * (3 * w') = 3 * (2 ^ (a + e - 2) * w') by ring] at hc
    omega
  rcases lt_or_ge k 6 with hk6 | hkge
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · have hlin : 107 + 729 * (64 * t + 16) + 1 = 3 ^ 3 * (436 + 1728 * t) := by ring
      obtain ⟨rfl, hw⟩ := core_mod9_of_linear_e 3 (by omega : ¬ 3 ∣ (436 + 1728 * t)) hx hlin hw3
      have ha : 1 ≤ a := by
        rcases Nat.eq_zero_or_pos a with rfl | hap
        · simp at hw; omega
        · exact hap
      have hmul : 4 * (2 ^ (a + 3 - 2) * w) = 8 * (2 ^ a * w) := by
        rw [show a + 3 - 2 = a + 1 by omega, pow_succ']; ring
      rw [hw] at hmul
      omega
    · have hlin : shortcutStep^[1] (107 + 729 * (64 * t + 16)) + 1 = 3 ^ 4 * (218 + 864 * t) := by
        rw [hx0, s1]; ring
      obtain ⟨rfl, hw⟩ := core_mod9_of_linear_e 4 (by omega : ¬ 3 ∣ (218 + 864 * t)) hx hlin hw3
      have hmul : 4 * (2 ^ (a + 4 - 2) * w) = 16 * (2 ^ a * w) := by
        rw [show a + 4 - 2 = a + 2 by omega, pow_add]; norm_num; ring
      rw [hw] at hmul
      omega
    · have hlin : shortcutStep^[2] (107 + 729 * (64 * t + 16)) + 1 = 3 ^ 5 * (109 + 432 * t) := by
        rw [hx0, s2]; ring
      obtain ⟨rfl, hw⟩ := core_mod9_of_linear_e 5 (by omega : ¬ 3 ∣ (109 + 432 * t)) hx hlin hw3
      have hmul : 4 * (2 ^ (a + 5 - 2) * w) = 32 * (2 ^ a * w) := by
        rw [show a + 5 - 2 = a + 3 by omega, pow_add]; norm_num; ring
      rw [hw] at hmul
      omega
    · exact no_core_of_mod81_e0 r3 htwo hx hc
    · exact lockState81_no_core_jump (Or.inr (Or.inr (Or.inl r4))) htwo hx hc
    · exact lockState81_no_core_jump
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl r5)))))))))
        htwo hx hc
  · have hlock := cycle110_lock (n - 2) (shortcutStep^[6] (107 + 729 * (64 * t + 16))) r6
      (by rwa [show 3 * (n - 2) = 3 * n - 6 by omega]) (k - 6) (by omega)
    rw [← iterate_add_apply, show k - 6 + 6 = k by omega] at hlock
    exact lockState81_no_core_jump hlock htwo hx hc

/-- On the upper H1 arm `935 + 6561q`, no `Row314CoreJump` is available for ANY `k < 3*n`. -/
theorem upper_arm_no_core_jump {n q : ℕ} (hn : 2 ≤ n) (hd : 2 ^ (3 * n) ∣ (935 + 6561 * q) + 5) :
    ∀ k < 3 * n, ∀ a e w, 2 ≤ a + e →
      shortcutStep^[k] (935 + 6561 * q) + 1 = 2 ^ a * 3 ^ e * w →
      (2 ^ (a + e - 2) * w) % 9 ≠ 1 := by
  obtain ⟨⟨_, _, _, r3, r4, r5, r6⟩, _, hd6, _, ⟨t, rfl⟩⟩ := upper_prefix6 hn hd
  obtain ⟨s1, s2, _, _, _, _⟩ := upper_step_exact t
  have hx0 : 935 + 6561 * (64 * t + 20) = 132155 + 419904 * t := by ring
  intro k hk a e w htwo hx hc
  by_cases hw3 : 3 ∣ w
  · obtain ⟨w', rfl⟩ := hw3
    rw [show 2 ^ (a + e - 2) * (3 * w') = 3 * (2 ^ (a + e - 2) * w') by ring] at hc
    omega
  rcases lt_or_ge k 6 with hk6 | hkge
  · rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · have hlin : 935 + 6561 * (64 * t + 20) + 1 = 3 ^ 2 * (14684 + 46656 * t) := by ring
      obtain ⟨rfl, hw⟩ := core_mod9_of_linear_e 2 (by omega : ¬ 3 ∣ (14684 + 46656 * t)) hx hlin hw3
      have hmul : 4 * (2 ^ (a + 2 - 2) * w) = 4 * (2 ^ a * w) := by
        rw [show a + 2 - 2 = a by omega]
      rw [hw] at hmul
      omega
    · have hlin : shortcutStep^[1] (935 + 6561 * (64 * t + 20)) + 1 = 3 ^ 3 * (7342 + 23328 * t) := by
        rw [hx0, s1]; ring
      obtain ⟨rfl, hw⟩ := core_mod9_of_linear_e 3 (by omega : ¬ 3 ∣ (7342 + 23328 * t)) hx hlin hw3
      have hmul : 4 * (2 ^ (a + 3 - 2) * w) = 8 * (2 ^ a * w) := by
        rw [show a + 3 - 2 = a + 1 by omega, pow_succ']; ring
      rw [hw] at hmul
      omega
    · have hlin : shortcutStep^[2] (935 + 6561 * (64 * t + 20)) + 1 = 3 ^ 4 * (3671 + 11664 * t) := by
        rw [hx0, s2]; ring
      obtain ⟨rfl, hw⟩ := core_mod9_of_linear_e 4 (by omega : ¬ 3 ∣ (3671 + 11664 * t)) hx hlin hw3
      have hmul : 4 * (2 ^ (a + 4 - 2) * w) = 16 * (2 ^ a * w) := by
        rw [show a + 4 - 2 = a + 2 by omega, pow_add]; norm_num; ring
      rw [hw] at hmul
      omega
    · exact no_core_of_mod81_e0 r3 htwo hx hc
    · exact lockState81_no_core_jump (Or.inr (Or.inr (Or.inl r4))) htwo hx hc
    · exact lockState81_no_core_jump
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl r5)))))))))
        htwo hx hc
  · have hlock := cycle110_lock (n - 2) (shortcutStep^[6] (935 + 6561 * (64 * t + 20))) r6
      (by rwa [show 3 * (n - 2) = 3 * n - 6 by omega]) (k - 6) (by omega)
    rw [← iterate_add_apply, show k - 6 + 6 = k by omega] at hlock
    exact lockState81_no_core_jump hlock htwo hx hc

/-! ## Section 4: `Source` Guard Compatibility (`Live314` & `Quarter` Disjointness) -/

/-- For every `q` with `(2 * q) % 64 = 32` (lower lock) or `(2 * q) % 64 = 40` (upper lock),
    the actual `Row314SeedContraction.Live314 (2 * q)` (`Guard (2 * q)`) predicate holds, and the
    parent `82 + 288 * (2 * q)` is congruent to `82 (mod 256)`, hence disjoint from
    `Row314BatchJointFrontier.Quarter` (`210 mod 256`). -/
theorem guard_live314_on_lock {q : ℕ} (hq : (2 * q) % 64 = 32 ∨ (2 * q) % 64 = 40) :
    ¬ (2 ^ 6 ∣ 46 + 162 * (2 * q) ∨ 2 ^ 7 ∣ 56 + 216 * (2 * q) ∨
      ∃ g w : ℕ, 3 * (82 + 288 * (2 * q)) = 278 + 4 ^ (g + 11) * w ∧ (3 ^ (g + 8) * w) % 32 = 19) ∧
    (82 + 288 * (2 * q)) % 256 = 82 := by
  refine ⟨?_, ?_⟩
  · rintro (h1 | h2 | ⟨g, w, heq, _⟩)
    · have : 64 ∣ 46 + 162 * (2 * q) := by simpa using h1
      rcases hq with h32 | h40 <;> omega
    · have h64 : 64 ∣ 56 + 216 * (2 * q) := (by decide : 64 ∣ 2 ^ 7).trans h2
      rcases hq with h32 | h40 <;> omega
    · have h64 : 64 ∣ 4 ^ (g + 11) * w := by
        apply dvd_mul_of_dvd_left _ w
        have h3 : (4 : ℕ) ^ 3 = 64 := by norm_num
        exact h3 ▸ Nat.pow_dvd_pow 4 (by omega)
      obtain ⟨z, hz⟩ := h64
      rw [hz] at heq
      rcases hq with h32 | h40 <;> omega
  · rcases hq with h32 | h40 <;> omega

theorem lock_implies_guard_mod64 {n q : ℕ} (hn : 2 ≤ n) :
    (2 ^ (3 * n) ∣ (107 + 729 * q) + 5 → (2 * q) % 64 = 32) ∧
    (2 ^ (3 * n) ∣ (935 + 6561 * q) + 5 → (2 * q) % 64 = 40) := by
  exact ⟨fun hd => (lower_prefix6 hn hd).2.2.2.1, fun hd => (upper_prefix6 hn hd).2.2.2.1⟩

#print axioms lockState81_no_incident
#print axioms lockState81_no_core_jump
#print axioms blockA_step
#print axioms blockB_step
#print axioms cantor_lock_automaton
#print axioms cantor_words_disjoint
#print axioms cantor_block_witness
#print axioms lower_arm_no_incident
#print axioms upper_arm_no_incident
#print axioms lower_arm_no_core_jump
#print axioms upper_arm_no_core_jump
#print axioms guard_live314_on_lock
#print axioms lock_implies_guard_mod64

end CollatzConjecture.Row314HeavyArmLock
