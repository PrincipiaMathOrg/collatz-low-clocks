import Collatz.Community.Ledger.TriplingOneFamilySparseRequests
import Collatz.Community.Ledger.TriplingPostCenterReflection
import Collatz.Community.Ledger.TriplingMersenneIndexPrecision

/-!
# Post-center tail: the chain `surv` counts actual sparse Mersenne indices

Part lean-2de3761279fe. The fair-bit chain `TriplingPostCenterMismatch.child` of n-c1d3deb826 on
states `(d, z)` is realized by two synchronized shortcut orbits `a, b` with `a = 3^d b + z`
(`z ≥ 0` at `d = 0`), the fresh bit being the parity of `b`; the arms are exchanged exactly when
the chain exchanges them (`sw`). Start: `x = 3^(250+4374j) = 1 + 8u`, arms `81u+10` and `u`
(after the three center steps), state `(4, 10)`; precision offset `k0 = 0` (`u mod 2^n` is
`j mod 2^n`, by `TriplingMersenneIndexPrecision.precision`).

* `step_inv`: the coupling invariant is preserved and the state follows `child`.
* `state_eq_walk`: the state after `n` steps is the chain read along the `n`-bit parity prefix.
* `cylinder_eq_iff`: the two arms agree after `n` steps on the whole cylinder `u + 2^n ℕ` iff
  that state is `(0, 0)`.
* `count_eq_surv`: among `j < 2^n`, exactly `surv n (4, 10)` indices have state `≠ (0, 0)`;
  `count_eq_surv_mul`: among `j < 2^(n+k)`, exactly `2^k · surv n (4, 10)`.
With `TriplingPostCenterReflection.reflection_lower` this bounds below the number of sparse
Mersenne indices with no synchronized (2;1,4) identity at clock `h = n + 3`.
-/

namespace CollatzConjecture.TriplingPostCenterIndex
open TriplingPostCenterMismatch

/-- A configuration: chain state `(d, z)` and the two arms `(a, b)`. -/
abbrev Cfg := (ℕ × ℤ) × ℕ × ℕ

/-- The arms are exchanged exactly when the chain exchanges them: at `d = 0` on an odd offset
read with bit `1`, and at `d = 1` when the new offset `(z-1)/2` is negative. -/
def sw (s : ℕ × ℤ) (e : Bool) : Prop := s.2 % 2 = 1 ∧ e = true ∧ (s.1 = 0 ∨ (s.1 = 1 ∧ s.2 < 1))

instance (s : ℕ × ℤ) (e : Bool) : Decidable (sw s e) := by unfold sw; infer_instance

/-- The fresh bit is the parity of the arm `b`. -/
def bit (b : ℕ) : Bool := decide (b % 2 = 1)

/-- One synchronized shortcut step of both arms, with the chain update. -/
def step (c : Cfg) : Cfg :=
  if sw c.1 (bit c.2.2) then (child c.1 (bit c.2.2), shortcutStep c.2.2, shortcutStep c.2.1)
  else (child c.1 (bit c.2.2), shortcutStep c.2.1, shortcutStep c.2.2)

/-- The coupling invariant `a = 3^d b + z`, with `z ≥ 0` at `d = 0`. -/
def Inv (c : Cfg) : Prop := (c.2.1 : ℤ) = 3 ^ c.1.1 * c.2.2 + c.1.2 ∧ (c.1.1 = 0 → 0 ≤ c.1.2)

theorem two_mul_step (n : ℕ) :
    (2 * shortcutStep n : ℤ) = if n % 2 = 0 then n else 3 * n + 1 := by
  unfold shortcutStep
  split_ifs with h1 h2 h2 <;> rw [Nat.even_iff] at h1 <;> omega

private theorem odd_pow3 (d : ℕ) : (3 : ℤ) ^ d % 2 = 1 := by
  exact Int.odd_iff.mp (Odd.pow (by decide))

theorem step_inv {c : Cfg} (h : Inv c) : Inv (step c) := by
  obtain ⟨⟨d, z⟩, a, b⟩ := c
  obtain ⟨hab, hz0⟩ := h
  simp only at hab hz0
  have ta := two_mul_step a
  have tb := two_mul_step b
  have p3 := odd_pow3 d
  unfold step Inv
  rcases Int.emod_two_eq_zero_or_one z with hz | hz
  · -- even offset: no exchange, same exponent
    have nsw : ¬ sw (d, z) (bit b) := by simp [sw, hz]
    rw [if_neg nsw]
    simp only
    have hpar : (a : ℤ) % 2 = (b : ℤ) % 2 := by
      rw [hab]; rcases Int.emod_two_eq_zero_or_one (b : ℤ) with hb | hb <;>
      simp [Int.add_emod, Int.mul_emod, hb, hz, p3]
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · have ha : a % 2 = 0 := by omega
      have e : bit b = false := by simp [bit, hb]
      rw [e, if_pos ha] at *
      rw [if_pos hb] at tb
      simp only [child, hz, if_true, Bool.false_eq_true, if_false]
      by_cases hd : d = 0
      · subst hd; simp only [if_true, pow_zero, one_mul] at hab ⊢
        have := hz0 rfl
        refine ⟨?_, fun _ => abs_nonneg _⟩
        rw [abs_of_nonneg (by omega)]; omega
      · simp only [hd, if_false]
        refine ⟨?_, by simp [hd]⟩
        have q : (z / 2) * 2 = z := Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hz)
        have : (2:ℤ) * shortcutStep a = 2 * (3 ^ d * shortcutStep b + z / 2) := by
          rw [ta]; linear_combination hab - 3 ^ d * tb - q
        linarith
    · have ha : a % 2 = 1 := by omega
      have e : bit b = true := by simp [bit, hb]
      rw [e]
      rw [if_neg (by omega)] at ta tb
      push_cast at ta tb
      simp only [child, hz, if_true]
      have q : (3 * z + 1 - 3 ^ d) / 2 * 2 = 3 * z + 1 - 3 ^ d :=
        Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero (by omega))
      by_cases hd : d = 0
      · subst hd; simp only [if_true, pow_zero, one_mul] at hab q ⊢
        have := hz0 rfl
        refine ⟨?_, fun _ => abs_nonneg _⟩
        rw [abs_of_nonneg (by omega)]; omega
      · simp only [hd, if_false]
        refine ⟨?_, by simp [hd]⟩
        have : (2:ℤ) * shortcutStep a = 2 * (3 ^ d * shortcutStep b + (3 * z + 1 - 3 ^ d) / 2) := by
          rw [ta]; linear_combination 3 * hab - 3 ^ d * tb - q
        linarith
  · -- odd offset
    have hz' : ¬ z % 2 = 0 := by omega
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb
    · -- bit 0: the exponent goes up
      have e : bit b = false := by simp [bit, hb]
      have ha : (a : ℤ) % 2 = 1 := by
        rw [hab]; simp [Int.add_emod, Int.mul_emod, show (b : ℤ) % 2 = 0 by omega, hz, p3]
      have nsw : ¬ sw (d, z) (bit b) := by simp [sw, e]
      rw [if_neg nsw, e]
      simp only [child, hz', if_false, Bool.false_eq_true]
      rw [if_neg (by omega)] at ta
      rw [if_pos hb] at tb
      push_cast at ta
      have q : (3 * z + 1) / 2 * 2 = 3 * z + 1 :=
        Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero (by omega))
      refine ⟨?_, by simp⟩
      have : (2:ℤ) * shortcutStep a = 2 * (3 ^ (d + 1) * shortcutStep b + (3 * z + 1) / 2) := by
        rw [ta, pow_succ]; linear_combination 3 * hab - 3 * 3 ^ d * tb - q
      linarith
    · -- bit 1
      have e : bit b = true := by simp [bit, hb]
      have ha : a % 2 = 0 := by
        have : (a : ℤ) % 2 = 0 := by
          rw [hab]; simp [Int.add_emod, Int.mul_emod, show (b : ℤ) % 2 = 1 by omega, hz, p3]
        omega
      rw [if_pos ha] at ta
      rw [if_neg (by omega)] at tb
      push_cast at tb
      rcases Nat.eq_zero_or_pos d with hd | hd
      · -- d = 0: the arms are exchanged
        subst hd
        have hs : sw ((0 : ℕ), z) (bit b) := ⟨hz, e, Or.inl rfl⟩
        rw [if_pos hs, e]
        simp only [child, hz', if_false, if_true]
        simp only [pow_zero, one_mul] at hab
        have q : (1 - 3 * z) / 2 * 2 = 1 - 3 * z :=
          Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero (by omega))
        refine ⟨?_, by simp⟩
        have : (2:ℤ) * shortcutStep b = 2 * (3 ^ 1 * shortcutStep a + (1 - 3 * z) / 2) := by
          rw [tb]; linear_combination (-3) * hab - 3 * ta - q
        linarith
      · obtain ⟨d1, rfl⟩ : ∃ d1, d = d1 + 1 := ⟨d - 1, by omega⟩
        have q : (z - 3 ^ d1) / 2 * 2 = z - 3 ^ d1 :=
          Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero (by
            have := odd_pow3 d1; omega))
        rw [pow_succ] at hab
        by_cases hd1 : d1 = 0
        · subst hd1
          simp only [pow_zero, one_mul] at hab q
          by_cases hz1 : z < 1
          · have hs : sw ((0 + 1 : ℕ), z) (bit b) := ⟨hz, e, Or.inr ⟨rfl, hz1⟩⟩
            rw [if_pos hs, e]
            simp only [child, hz', if_false, if_true, Nat.add_sub_cancel, pow_zero]
            refine ⟨?_, fun _ => abs_nonneg _⟩
            rw [abs_of_neg (by omega)]
            simp only [show (0 + 1 : ℕ) = 1 from rfl, one_ne_zero, if_false, pow_zero, one_mul]
            omega
          · have hs : ¬ sw ((0 + 1 : ℕ), z) (bit b) := by
              simp only [sw, not_and, not_or]; intro _ _; exact ⟨by omega, fun _ => hz1⟩
            rw [if_neg hs, e]
            simp only [child, hz', if_false, if_true, Nat.add_sub_cancel, pow_zero]
            refine ⟨?_, fun _ => abs_nonneg _⟩
            rw [abs_of_nonneg (by omega)]
            simp only [show (0 + 1 : ℕ) = 1 from rfl, one_ne_zero, if_false, pow_zero, one_mul]
            omega
        · have hs : ¬ sw ((d1 + 1 : ℕ), z) (bit b) := by
            simp only [sw, not_and, not_or]; intro _ _; exact ⟨by omega, fun h => absurd h (by omega)⟩
          rw [if_neg hs, e]
          simp only [child, hz', if_false, if_true, Nat.add_sub_cancel, hd1,
            Nat.add_one_ne_zero]
          refine ⟨?_, by simp [hd1]⟩
          have : (2:ℤ) * shortcutStep a = 2 * (3 ^ d1 * shortcutStep b + (z - 3 ^ d1) / 2) := by
            rw [ta]; linear_combination hab - 3 ^ d1 * tb - q
          linarith

theorem step_fst (c : Cfg) : (step c).1 = child c.1 (bit c.2.2) := by
  unfold step; split_ifs <;> rfl

/-- Same state and same parity of `b`: same next state, and the `b`-arms move affinely. -/
theorem step_diff {c c' : Cfg} (h : Inv c) (h' : Inv c') (hs : c.1 = c'.1)
    (hb : c.2.2 % 2 = c'.2.2 % 2) :
    (step c).1 = (step c').1 ∧
      ∃ g : ℕ, 2 * (((step c').2.2 : ℤ) - (step c).2.2) = 3 ^ g * ((c'.2.2 : ℤ) - c.2.2) := by
  obtain ⟨⟨d, z⟩, a, b⟩ := c
  obtain ⟨⟨d', z'⟩, a', b'⟩ := c'
  simp only [Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  obtain ⟨hab, -⟩ := h
  obtain ⟨hab', -⟩ := h'
  simp only at hab hab' hb ⊢
  have eb : bit b = bit b' := by simp [bit, hb]
  refine ⟨by rw [step_fst, step_fst, eb], ?_⟩
  have ta := two_mul_step a
  have ta' := two_mul_step a'
  have tb := two_mul_step b
  have tb' := two_mul_step b'
  unfold step
  simp only
  rw [← eb]
  split_ifs with hsw
  · obtain ⟨hz, he, hd⟩ := hsw
    have hbo : b % 2 = 1 := by simp [bit] at he; exact he
    have ha : a % 2 = 0 := by
      have : (a : ℤ) % 2 = 0 := by
        rw [hab]; simp [Int.add_emod, Int.mul_emod, show (b : ℤ) % 2 = 1 by omega, hz, odd_pow3]
      omega
    have ha' : a' % 2 = 0 := by
      have : (a' : ℤ) % 2 = 0 := by
        rw [hab']; simp [Int.add_emod, Int.mul_emod, show (b' : ℤ) % 2 = 1 by omega, hz, odd_pow3]
      omega
    rw [if_pos ha] at ta
    rw [if_pos ha'] at ta'
    rcases hd with hd | ⟨hd, -⟩
    · subst hd
      exact ⟨0, by simp only [pow_zero, one_mul] at hab hab' ⊢; linarith⟩
    · subst hd
      exact ⟨1, by simp only [pow_one] at hab hab' ⊢; linarith⟩
  · rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb0
    · rw [if_pos hb0] at tb
      rw [if_pos (by omega)] at tb'
      exact ⟨0, by simp only [pow_zero, one_mul]; linarith⟩
    · rw [if_neg (by omega)] at tb
      rw [if_neg (by omega)] at tb'
      push_cast at tb tb'
      exact ⟨1, by simp only [pow_one]; linarith⟩

/-- The parity prefix of the arm `b` along the synchronized run. -/
def bits : ℕ → Cfg → List Bool
  | 0, _ => []
  | n + 1, c => bit c.2.2 :: bits n (step c)

theorem bits_length (n : ℕ) (c : Cfg) : (bits n c).length = n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp [bits, ih]

/-- Reading a bit string with the chain. -/
def walk : List Bool → ℕ × ℤ → ℕ × ℤ
  | [], s => s
  | e :: w, s => walk w (child s e)

/-- The state after `n` synchronized steps is the chain read along the parity prefix. -/
theorem state_eq_walk (n : ℕ) (c : Cfg) : (step^[n] c).1 = walk (bits n c) c.1 := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, step_fst]; rfl

theorem inv_iterate (n : ℕ) {c : Cfg} (h : Inv c) : Inv (step^[n] c) := by
  induction n generalizing c with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply]; exact ih (step_inv h)

/-- Configurations whose `b`-arms differ by `2^n q`: same `n` bits, same state, and the
`b`-arms after `n` steps differ by `3^g q`. -/
theorem forward (n : ℕ) : ∀ (c c' : Cfg) (q : ℤ), Inv c → Inv c' → c.1 = c'.1 →
    (c'.2.2 : ℤ) - c.2.2 = 2 ^ n * q →
    bits n c = bits n c' ∧ (step^[n] c).1 = (step^[n] c').1 ∧
      ∃ g : ℕ, ((step^[n] c').2.2 : ℤ) - (step^[n] c).2.2 = 3 ^ g * q := by
  induction n with
  | zero =>
    intro c c' q _ _ hs hq
    exact ⟨rfl, hs, 0, by simpa using hq⟩
  | succ n ih =>
    intro c c' q h h' hs hq
    have hb : c.2.2 % 2 = c'.2.2 % 2 := by
      have e2 : (c'.2.2 : ℤ) - c.2.2 = 2 * (2 ^ n * q) := by rw [hq, pow_succ]; ring
      generalize 2 ^ n * q = Q at e2
      omega
    obtain ⟨hs1, g0, hg0⟩ := step_diff h h' hs hb
    have hq' : ((step c').2.2 : ℤ) - (step c).2.2 = 2 ^ n * (3 ^ g0 * q) := by
      rw [pow_succ] at hq
      have : (2 : ℤ) * (((step c').2.2 : ℤ) - (step c).2.2) = 2 * (2 ^ n * (3 ^ g0 * q)) := by
        rw [hg0, hq]; ring
      linarith
    obtain ⟨hbits, hst, g1, hg1⟩ := ih _ _ _ (step_inv h) (step_inv h') hs1 hq'
    have eb : bit c.2.2 = bit c'.2.2 := by simp [bit, hb]
    refine ⟨by simp only [bits, eb, hbits], ?_, g1 + g0, ?_⟩
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hst]
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hg1, pow_add]; ring

/-- Same state and same `n` bits: the `b`-arms agree modulo `2^n`. -/
theorem backward (n : ℕ) : ∀ (c c' : Cfg), Inv c → Inv c' → c.1 = c'.1 →
    bits n c = bits n c' → (2 : ℤ) ^ n ∣ (c'.2.2 : ℤ) - c.2.2 := by
  induction n with
  | zero => intro _ _ _ _ _ _; simp
  | succ n ih =>
    intro c c' h h' hs hbits
    simp only [bits, List.cons.injEq] at hbits
    obtain ⟨eb, hbits⟩ := hbits
    have hb : c.2.2 % 2 = c'.2.2 % 2 := by
      simp only [bit, decide_eq_decide] at eb; omega
    obtain ⟨hs1, g, hg⟩ := step_diff h h' hs hb
    have d1 := ih _ _ (step_inv h) (step_inv h') hs1 hbits
    have d2 : (2 : ℤ) ^ (n + 1) ∣ 3 ^ g * ((c'.2.2 : ℤ) - c.2.2) := by
      rw [← hg, pow_succ, mul_comm]; exact mul_dvd_mul_left 2 d1
    exact (IsCoprime.pow (show IsCoprime (2 : ℤ) 3 from ⟨-1, 1, by norm_num⟩)).dvd_of_dvd_mul_left d2

open TriplingPostCenterReflection TriplingMersenneIndexPrecision

/-- The synchronized post-center arms `81u+10` and `u` at the start state `(4, 10)`. -/
def start (u : ℕ) : Cfg := ((4, 10), 81 * u + 10, u)

theorem start_inv (u : ℕ) : Inv (start u) := by
  refine ⟨?_, by simp [start]⟩
  simp only [start]; push_cast; ring

theorem arms_eq_of_state {c : Cfg} (h : Inv c) (hs : c.1 = (0, 0)) : c.2.1 = c.2.2 := by
  obtain ⟨⟨d, z⟩, a, b⟩ := c
  simp only [Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl⟩ := hs
  have := h.1
  simp only [pow_zero, one_mul, add_zero] at this
  exact_mod_cast this

/-- **Equality on the whole cylinder.** The two arms after `n` synchronized steps agree for every
`u' ≡ u (mod 2^n)` iff the chain state read along the parity prefix of `u` is `(0, 0)`. -/
theorem cylinder_eq_iff (n u : ℕ) :
    (∀ t, (step^[n] (start (u + 2 ^ n * t))).2.1 = (step^[n] (start (u + 2 ^ n * t))).2.2) ↔
      walk (bits n (start u)) (4, 10) = (0, 0) := by
  rw [show ((4 : ℕ), (10 : ℤ)) = (start u).1 from rfl, ← state_eq_walk]
  constructor
  · intro hall
    obtain ⟨-, hst, g, hg⟩ := forward n (start u) (start (u + 2 ^ n * 1)) 1 (start_inv _)
      (start_inv _) rfl (by simp [start])
    have h0 := hall 0
    have h1 := hall 1
    simp only [mul_zero, add_zero] at h0
    obtain ⟨i0, -⟩ := inv_iterate n (start_inv u)
    obtain ⟨i1, -⟩ := inv_iterate n (start_inv (u + 2 ^ n * 1))
    rw [← hst] at i1
    rw [h0] at i0
    rw [h1] at i1
    generalize (step^[n] (start u)).1 = s at i0 i1 ⊢
    obtain ⟨d, z⟩ := s
    simp only at i0 i1
    generalize ((step^[n] (start u)).2.2 : ℤ) = B0 at i0 hg
    generalize ((step^[n] (start (u + 2 ^ n * 1))).2.2 : ℤ) = B1 at i1 hg
    have key : ((3 : ℤ) ^ d - 1) * (B1 - B0) = 0 := by linear_combination i0 - i1
    have ne : B1 - B0 ≠ 0 := by rw [hg]; positivity
    have p1 : (3 : ℤ) ^ d = 1 := by
      have := (mul_eq_zero.mp key).resolve_right ne; linarith
    have hd : d = 0 := by
      have : (3 : ℕ) ^ d = 1 := by exact_mod_cast p1
      exact (Nat.pow_eq_one.mp this).resolve_left (by norm_num)
    subst hd
    simp only [pow_zero, one_mul] at i0
    ext <;> simp <;> linarith
  · intro hs t
    obtain ⟨-, hst, -⟩ := forward n (start u) (start (u + 2 ^ n * t)) t (start_inv _)
      (start_inv _) rfl (by simp [start])
    exact arms_eq_of_state (inv_iterate n (start_inv _)) (hst ▸ hs)

/-! ## Counting: bit strings and indices -/

/-- All bit strings of length `n`. -/
def allL : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (allL n).image (List.cons false) ∪ (allL n).image (List.cons true)

theorem mem_allL (n : ℕ) (w : List Bool) : w ∈ allL n ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [allL]
  | succ n ih =>
    cases w with
    | nil => simp [allL]
    | cons e w => cases e <;> simp [allL, ih]

private theorem disjImg (A : Finset (List Bool)) :
    Disjoint (A.image (List.cons false)) (A.image (List.cons true)) := by
  rw [Finset.disjoint_left]
  intro w h1 h2
  simp only [Finset.mem_image] at h1 h2
  obtain ⟨x, -, rfl⟩ := h1
  obtain ⟨y, -, hy⟩ := h2
  simp at hy

private theorem disj (A : Finset (List Bool)) (p : List Bool → Prop) [DecidablePred p] :
    Disjoint ((A.image (List.cons false)).filter p) ((A.image (List.cons true)).filter p) :=
  (disjImg A).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)

theorem card_allL (n : ℕ) : (allL n).card = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allL, Finset.card_union_of_disjoint (disjImg _),
      Finset.card_image_of_injective _ (List.cons_injective),
      Finset.card_image_of_injective _ (List.cons_injective), ih, pow_succ]
    ring

theorem walk_zero (w : List Bool) : walk w (0, 0) = (0, 0) := by
  induction w with
  | nil => rfl
  | cons e w ih => simp only [walk, child_absorbing, ih]

private theorem filter_image_cons (A : Finset (List Bool)) (e : Bool) (p : List Bool → Prop)
    [DecidablePred p] :
    ((A.image (List.cons e)).filter p).card = (A.filter (fun w => p (e :: w))).card := by
  rw [Finset.filter_image, Finset.card_image_of_injective _ List.cons_injective]

/-- `surv n s` counts the length-`n` bit strings whose chain from `s` does not end at `(0, 0)`. -/
theorem surv_eq (n : ℕ) (s : ℕ × ℤ) :
    surv n s = ((allL n).filter (fun w => walk w s ≠ (0, 0))).card := by
  induction n generalizing s with
  | zero =>
    by_cases hs : s = (0, 0) <;> simp [surv, allL, walk, hs, Finset.filter_singleton]
  | succ n ih =>
    by_cases hs : s = (0, 0)
    · subst hs
      simp [surv, walk_zero]
    · rw [surv, if_neg hs, allL, Finset.filter_union, Finset.card_union_of_disjoint (disj _ _),
        filter_image_cons, filter_image_cons, ih, ih]
      rfl

/-- The post-center index of a Mersenne center power `x = 3^(250+4374 j) = 1 + 8u`. -/
def uIdx (j : ℕ) : ℕ := (centerPower j - 1) / 8

theorem center_eq (j : ℕ) : centerPower j = 8 * uIdx j + 1 := by
  have := center_mod_eight j
  unfold uIdx
  omega

/-- The parity prefix of `u` determines `j` modulo `2^n`. -/
theorem bits_inj (n : ℕ) {j j' : ℕ} (hj : j < 2 ^ n) (hj' : j' < 2 ^ n)
    (h : bits n (start (uIdx j)) = bits n (start (uIdx j'))) : j = j' := by
  have d := backward n (start (uIdx j)) (start (uIdx j')) (start_inv _) (start_inv _) rfl h
  simp only [start] at d
  have m : centerPower j ≡ centerPower j' [MOD 2 ^ (n + 3)] := by
    rw [center_eq, center_eq]
    apply Nat.ModEq.add_right
    rw [show 2 ^ (n + 3) = 8 * 2 ^ n by rw [pow_add]; ring]
    apply Nat.ModEq.mul_left'
    exact (Nat.modEq_iff_dvd.mpr (by push_cast; exact d))
  have := (precision n j j').mp m
  unfold Nat.ModEq at this
  rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at this

/-- **Count.** Among the indices `j < 2^n`, exactly `surv n (4, 10)` have synchronized
post-center arms (`81u+10` and `u`, `x = 3^(250+4374j) = 1+8u`) whose chain state after the
`n`-bit parity prefix is not the equality state `(0, 0)`, i.e. (by `cylinder_eq_iff`) whose two
shortcut iterates at clock `n` do not agree on the whole cylinder `u + 2^n ℕ`. -/
theorem count_eq_surv (n : ℕ) :
    ((Finset.range (2 ^ n)).filter
      (fun j => walk (bits n (start (uIdx j))) (4, 10) ≠ (0, 0))).card = surv n (4, 10) := by
  set φ : ℕ → List Bool := fun j => bits n (start (uIdx j)) with hφ
  have inj : Set.InjOn φ (Finset.range (2 ^ n) : Set ℕ) := by
    intro j hj j' hj' h
    simp only [Finset.coe_range, Set.mem_Iio] at hj hj'
    exact bits_inj n hj hj' h
  have sub : (Finset.range (2 ^ n)).image φ ⊆ allL n := by
    intro w hw
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hw
    exact (mem_allL n _).mpr (bits_length n _)
  have img : (Finset.range (2 ^ n)).image φ = allL n := by
    apply Finset.eq_of_subset_of_card_le sub
    rw [card_allL, Finset.card_image_of_injOn inj, Finset.card_range]
  rw [surv_eq, ← img, Finset.filter_image,
    Finset.card_image_of_injOn (inj.mono (fun x hx => by simp at hx ⊢; exact hx.1))]

/-- The chain state depends only on `j` modulo `2^n`. -/
theorem state_periodic (n j j' : ℕ) (h : j ≡ j' [MOD 2 ^ n]) :
    walk (bits n (start (uIdx j))) (4, 10) = walk (bits n (start (uIdx j'))) (4, 10) := by
  have m := (precision n j j').mpr h
  rw [center_eq, center_eq, show 2 ^ (n + 3) = 8 * 2 ^ n by rw [pow_add]; ring] at m
  have m2 : uIdx j ≡ uIdx j' [MOD 2 ^ n] :=
    Nat.ModEq.mul_left_cancel' (by norm_num : (8 : ℕ) ≠ 0) (Nat.ModEq.add_right_cancel' 1 m)
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd.mp m2)
  obtain ⟨hb, -⟩ := forward n (start (uIdx j)) (start (uIdx j')) q (start_inv _) (start_inv _) rfl
    (by simp only [start]; push_cast at hq; linarith)
  rw [hb]

private theorem card_periodic (p : ℕ → Prop) [DecidablePred p] (M : ℕ)
    (hp : ∀ j, p (j + M) ↔ p j) (m : ℕ) :
    ((Finset.range (M * m)).filter p).card = m * ((Finset.range M).filter p).card := by
  have shift : ∀ m j, p (M * m + j) ↔ p j := by
    intro m
    induction m with
    | zero => intro j; simp
    | succ m ih => intro j; rw [show M * (m + 1) + j = (M * m + j) + M by ring, hp, ih]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.card_filter, Finset.card_filter p (Finset.range M)] at ih
    rw [Finset.card_filter, Finset.card_filter p (Finset.range M),
      show M * (m + 1) = M * m + M by ring, Finset.sum_range_add, ih]
    have : ∑ x ∈ Finset.range M, (if p (M * m + x) then 1 else 0) =
        ∑ x ∈ Finset.range M, (if p x then 1 else 0) :=
      Finset.sum_congr rfl (fun x _ => by simp only [shift])
    rw [this]
    ring

/-- **Count at precision `n + k`.** Among the residues `j` modulo `2^(n+k)`, exactly
`2^k · surv n (4, 10)` have post-center arms that have not reached the same affine form after
`n` parity bits (clock `h = n + 3` from the center). -/
theorem count_eq_surv_mul (n k : ℕ) :
    ((Finset.range (2 ^ (n + k))).filter
      (fun j => walk (bits n (start (uIdx j))) (4, 10) ≠ (0, 0))).card = 2 ^ k * surv n (4, 10) := by
  rw [pow_add, card_periodic _ (2 ^ n) ?_ (2 ^ k), count_eq_surv]
  intro j
  rw [state_periodic n (j + 2 ^ n) j (by simp [Nat.ModEq, Nat.add_mod_right])]
#print axioms step_inv
#print axioms step_diff
#print axioms state_eq_walk
#print axioms forward
#print axioms backward
#print axioms cylinder_eq_iff
#print axioms surv_eq
#print axioms bits_inj
#print axioms count_eq_surv
#print axioms state_periodic
#print axioms count_eq_surv_mul
end CollatzConjecture.TriplingPostCenterIndex
