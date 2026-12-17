import Collatz.Ledger.ShortcutDualFlux

namespace CollatzConjecture.SRay796Transfer

set_option maxHeartbeats 4000000

private theorem step_def (n : ℕ) :
    shortcutStep n = if Even n then n / 2 else (3 * n + 1) / 2 := rfl

private theorem step_mod (n : ℕ) :
    shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  rw [step_def]; simp only [Nat.even_iff]

def oc : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, r => r % 2 + oc k (shortcutStep r)

theorem one_step (m r : ℕ) :
    shortcutStep (2 * m + r) = (if r % 2 = 0 then m else 3 * m) + shortcutStep r := by
  rw [step_mod, step_mod r]
  split_ifs <;> omega

theorem affine (k : ℕ) : ∀ q r : ℕ,
    shortcutStep^[k] (2 ^ k * q + r) = 3 ^ (oc k r) * q + shortcutStep^[k] r := by
  induction k with
  | zero => intro q r; simp [oc]
  | succ k ih =>
    intro q r
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, pow_succ,
      show 2 ^ k * 2 * q = 2 * (2 ^ k * q) by ring, one_step]
    by_cases h : r % 2 = 0
    · rw [if_pos h, ih]; simp only [oc, h, zero_add]
    · rw [if_neg h, show 3 * (2 ^ k * q) = 2 ^ k * (3 * q) by ring, ih]
      simp only [oc]
      rw [show r % 2 = 1 by omega, add_comm 1, pow_succ]
      ring

theorem iter_c : shortcutStep^[70] 739456740880175058970 = 3481885468916596 := by decide +kernel
theorem oc_c : oc 70 739456740880175058970 = 33 := by decide +kernel
theorem iter_B : shortcutStep^[83] 4656603157034127191460826 = 17561072329748897158 := by
  decide +kernel
theorem oc_B : oc 83 4656603157034127191460826 = 41 := by decide +kernel
theorem iter_9 : shortcutStep^[13] 4329 = 3469 := by decide +kernel
theorem oc_9 : oc 13 4329 = 8 := by decide +kernel

theorem c_mod {N c : ℕ} (hN : 83 ≤ N) (hc : 59049 * c + 17110 = 2 ^ (N + 11)) :
    c % 2 ^ 70 = 739456740880175058970 := by
  have e : 2 ^ (N + 11) = 2 ^ 70 * 2 ^ (N - 59) := by rw [← pow_add]; congr 1; omega
  rw [e] at hc
  generalize 2 ^ (N - 59) = M at hc
  norm_num at hc ⊢
  omega

theorem B_mod {N B : ℕ} (hN : 83 ≤ N) (hB : 27 * B + 2 = 2 ^ N) :
    B % 2 ^ 83 = 4656603157034127191460826 := by
  have e : 2 ^ N = 2 ^ 83 * 2 ^ (N - 83) := by rw [← pow_add]; congr 1; omega
  rw [e] at hB
  generalize 2 ^ (N - 83) = M at hB
  have hz : (27 * (B : ℤ) + 2) = 2 ^ 83 * (M : ℤ) := by exact_mod_cast hB
  have key : (B : ℤ) = 4656603157034127191460826 +
      9671406556917033397649408 * (2507401699941453103094291 * M - 7 * B - 1) := by
    linear_combination 2507401699941453103094291 * hz
  have : ((B % 2 ^ 83 : ℕ) : ℤ) = 4656603157034127191460826 := by
    push_cast
    rw [key]
    first
      | (rw [Int.add_mul_emod_self_left]; norm_num)
      | simp [Int.add_mul_emod_self_left]
      | omega
  exact_mod_cast this

theorem T70_c {N c : ℕ} (hN : 83 ≤ N) (hc : 59049 * c + 17110 = 2 ^ (N + 11)) :
    shortcutStep^[70] c = 3 ^ 33 * (c / 2 ^ 70) + 3481885468916596 := by
  have h := affine 70 (c / 2 ^ 70) (c % 2 ^ 70)
  rw [Nat.div_add_mod, c_mod hN hc, oc_c, iter_c] at h
  exact h

theorem T83_B {N B : ℕ} (hN : 83 ≤ N) (hB : 27 * B + 2 = 2 ^ N) :
    shortcutStep^[83] B = 3 ^ 41 * (B / 2 ^ 83) + 17561072329748897158 := by
  have h := affine 83 (B / 2 ^ 83) (B % 2 ^ 83)
  rw [Nat.div_add_mod, B_mod hN hB, oc_B, iter_B] at h
  exact h

/-- (b), first half: `196609 · T^70 c ≤ c`. -/
theorem bound_c {N c : ℕ} (hN : 83 ≤ N) (hc : 59049 * c + 17110 = 2 ^ (N + 11)) :
    196609 * shortcutStep^[70] c ≤ c := by
  rw [T70_c hN hc]
  have h := Nat.div_add_mod c (2 ^ 70)
  rw [c_mod hN hc] at h
  generalize c / 2 ^ 70 = q at h ⊢
  norm_num at h ⊢
  omega

/-- (b), second half: `196609 · T^83 B ≤ c`. -/
theorem bound_B {N B c : ℕ} (hN : 83 ≤ N) (hB : 27 * B + 2 = 2 ^ N)
    (hc : 59049 * c + 17110 = 2 ^ (N + 11)) :
    196609 * shortcutStep^[83] B ≤ c := by
  have rel : 59049 * c + 17110 = 2048 * (27 * B + 2) := by
    rw [hc, hB, pow_add]; ring
  rw [T83_B hN hB]
  have h := Nat.div_add_mod B (2 ^ 83)
  rw [B_mod hN hB] at h
  generalize B / 2 ^ 83 = q at h ⊢
  norm_num at h rel ⊢
  omega

/-- (a), first half: `T^13 (9c - 1) = 2^(N-2) - 1`. -/
theorem a_c {N c : ℕ} (hN : 83 ≤ N) (hc : 59049 * c + 17110 = 2 ^ (N + 11)) :
    shortcutStep^[13] (9 * c - 1) = 2 ^ (N - 2) - 1 := by
  have hm := c_mod hN hc
  have h9 : (9 * c - 1) % 2 ^ 13 = 4329 := by norm_num at hm ⊢; omega
  have h := affine 13 ((9 * c - 1) / 2 ^ 13) ((9 * c - 1) % 2 ^ 13)
  rw [Nat.div_add_mod, h9, oc_9, iter_9] at h
  rw [h]
  have e : 2 ^ (N + 11) = 2 ^ 13 * 2 ^ (N - 2) := by rw [← pow_add]; congr 1; omega
  rw [e] at hc
  have hd := Nat.div_add_mod (9 * c - 1) (2 ^ 13)
  rw [h9] at hd
  generalize (9 * c - 1) / 2 ^ 13 = q at hd ⊢
  generalize 2 ^ (N - 2) = P at hc ⊢
  norm_num at hd hc hm ⊢
  omega

/-- (a), second half: `T^2 (9B - 1) = 2^(N-2) - 1`. -/
theorem a_B {N B : ℕ} (hN : 83 ≤ N) (hB : 27 * B + 2 = 2 ^ N) :
    shortcutStep^[2] (9 * B - 1) = 2 ^ (N - 2) - 1 := by
  have e : 2 ^ N = 2 ^ 2 * 2 ^ (N - 2) := by rw [← pow_add]; congr 1; omega
  rw [e] at hB
  generalize 2 ^ (N - 2) = P at hB ⊢
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [step_mod (9 * B - 1)]
  split_ifs with h1
  · omega
  · rw [step_mod]
    split_ifs with h2 <;> omega

theorem iter_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    ∀ k n, P n ↔ P (shortcutStep^[k] n)
  | 0, _ => Iff.rfl
  | k + 1, n => by
    rw [Function.iterate_succ_apply]; exact (hp n).trans (iter_iff hp k _)

/-- (c): under labels at budget `c`, `Q(c)` is exactly `Q(B)`. -/
theorem transfer {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) {N B c : ℕ}
    (hN : 83 ≤ N) (hB : 27 * B + 2 = 2 ^ N) (hc : 59049 * c + 17110 = 2 ^ (N + 11))
    (lab : ∀ x, 0 < x → 196609 * x ≤ c → (P x ↔ P 1)) :
    (P c ↔ P (9 * c - 1)) ↔ (P B ↔ P (9 * B - 1)) := by
  have pos_c : 0 < shortcutStep^[70] c := by rw [T70_c hN hc]; positivity
  have pos_B : 0 < shortcutStep^[83] B := by rw [T83_B hN hB]; positivity
  have pc : P c ↔ P 1 := (iter_iff hp 70 c).trans (lab _ pos_c (bound_c hN hc))
  have pB : P B ↔ P 1 := (iter_iff hp 83 B).trans (lab _ pos_B (bound_B hN hB hc))
  have pu : P (9 * c - 1) ↔ P (9 * B - 1) := by
    rw [iter_iff hp 13 (9 * c - 1), a_c hN hc, ← a_B hN hB, ← iter_iff hp 2]
  rw [pc, pB, pu]

/-- The S-ray family `N = 37 + 162 t`, `t ≡ 796 mod 2187`. -/
def Nt (t : ℕ) : ℕ := 37 + 162 * t
def Bt (t : ℕ) : ℕ := (2 ^ Nt t - 2) / 27
def ct (t : ℕ) : ℕ := (2 ^ (Nt t + 11) - 17110) / 59049

theorem p162 : 2 ^ 162 % 27 = 1 := by decide +kernel
theorem p37 : 2 ^ 37 % 27 = 2 := by decide +kernel
theorem p354294 : 2 ^ 354294 % 3 ^ 12 = 1 := by decide +kernel
theorem p129000 : 2 ^ 129000 % 3 ^ 12 = 76159 := by decide +kernel

theorem family (t : ℕ) (ht : t % 2187 = 796) :
    83 ≤ Nt t ∧ 27 * Bt t + 2 = 2 ^ Nt t ∧ 59049 * ct t + 17110 = 2 ^ (Nt t + 11) ∧
    ct t % 144 = 10 ∧ ct t < Bt t := by
  obtain ⟨s, rfl⟩ : ∃ s, t = 796 + 2187 * s := ⟨t / 2187, by omega⟩
  have hN : Nt (796 + 2187 * s) = 37 + 162 * (796 + 2187 * s) := rfl
  have y27 : 2 ^ (37 + 162 * (796 + 2187 * s)) % 27 = 2 := by
    rw [pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 162), p162, one_pow, p37]
    norm_num
  have x312 : 2 ^ (37 + 162 * (796 + 2187 * s) + 11) % 3 ^ 12 = 76159 := by
    rw [show 37 + 162 * (796 + 2187 * s) + 11 = 129000 + 354294 * s by ring, pow_add, pow_mul,
      Nat.mul_mod, Nat.pow_mod (2 ^ 354294), p354294, one_pow, p129000]
    norm_num
  have rel : 2 ^ (37 + 162 * (796 + 2187 * s) + 11) = 2048 * 2 ^ (37 + 162 * (796 + 2187 * s)) := by
    rw [pow_add]; ring
  have big : 2 ^ 37 ≤ 2 ^ (37 + 162 * (796 + 2187 * s)) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold Bt ct
  rw [hN]
  rw [rel] at x312 ⊢
  generalize 2 ^ (37 + 162 * (796 + 2187 * s)) = Y at y27 x312 big ⊢
  norm_num at x312 big ⊢
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- The task statement, in the `t` coordinates. -/
theorem sray796 (t : ℕ) (ht : t % 2187 = 796) :
    shortcutStep^[13] (9 * ct t - 1) = 2 ^ (Nt t - 2) - 1 ∧
    shortcutStep^[2] (9 * Bt t - 1) = 2 ^ (Nt t - 2) - 1 ∧
    196609 * shortcutStep^[70] (ct t) ≤ ct t ∧
    196609 * shortcutStep^[83] (Bt t) ≤ ct t ∧
    ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
      (∀ x, 0 < x → 196609 * x ≤ ct t → (P x ↔ P 1)) →
      ((P (ct t) ↔ P (9 * ct t - 1)) ↔ (P (Bt t) ↔ P (9 * Bt t - 1))) := by
  obtain ⟨hN, hB, hc, -, -⟩ := family t ht
  exact ⟨a_c hN hc, a_B hN hB, bound_c hN hc, bound_B hN hB hc,
    fun P hp lab => transfer hp hN hB hc lab⟩

end CollatzConjecture.SRay796Transfer
