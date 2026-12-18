import Collatz.Community.Ledger.OneFamilyTernaryGateReturn
import Collatz.Community.Ledger.NativeTernaryReceipt

/-!
# Upper entry of a ternary gate certificate

Lean part lean-4086cbe2c9b6, statement (1) (findings n-39e50e5f36, Theorem 1). Every
certificate accepted by the landed checker `run` from `gateLo k` to `gateHi k` (odd slope
`k.2`) enters the forward tree of `E = (152 + 2187 k.1, 2187 k.2)` (where the walk from
`gateHi k` stops after four steps) through a smaller gate (`gateHi j` or `gateLo j`) or a
paid form. `gateLo k` itself is not in that tree: its walk stops at `(2 + 27 k.1, 27 k.2)`.
-/

namespace CollatzConjecture.TernaryUpperEntry
open CollatzConjecture.OneFamilyTernaryGateReturn

theorem stepF_mk {a s a' s' : ℕ} (hs : s % 2 = 0)
    (h : (a % 2 = 0 ∧ 2 * a' = a ∧ 2 * s' = s) ∨ (a % 2 = 1 ∧ 2 * a' = 3 * a + 1 ∧ 2 * s' = 3 * s)) :
    stepF (a, s) = some (a', s') := by
  unfold stepF
  dsimp only
  rw [if_pos hs]
  rcases h with ⟨ha, h1, h2⟩ | ⟨ha, h1, h2⟩
  · rw [if_pos ha]
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor <;> omega
  · rw [if_neg (by omega)]
    simp only [Option.some.injEq, Prod.mk.injEq]
    constructor <;> omega

theorem stepF_odd {a s : ℕ} (hs : s % 2 = 1) : stepF (a, s) = none := by
  unfold stepF
  dsimp only
  rw [if_neg (by omega)]

theorem walk_succ_some {x z : ℕ × ℕ} (h : stepF x = some z) (n : ℕ) :
    walk (n + 1) x = walk n z := by
  show (stepF x).bind (walk n) = _
  rw [h]; rfl

theorem walk_succ_none {x : ℕ × ℕ} (h : stepF x = none) (n : ℕ) : walk (n + 1) x = none := by
  show (stepF x).bind (walk n) = _
  rw [h]; rfl

theorem walk_add : ∀ (n m : ℕ) (x : ℕ × ℕ), walk (n + m) x = (walk n x).bind (walk m) := by
  intro n
  induction n with
  | zero => intro m x; rw [Nat.zero_add]; rfl
  | succ n ih =>
    intro m x
    rw [show n + 1 + m = (n + m) + 1 by omega]
    cases hx : stepF x with
    | none => rw [walk_succ_none hx, walk_succ_none hx]; rfl
    | some z => rw [walk_succ_some hx, walk_succ_some hx, ih]

/-- Walks are deterministic and stop at a form with odd slope. -/
theorem walk_determ {x y E : ℕ × ℕ} {n n' : ℕ} (h : walk n x = some y)
    (h' : walk n' x = some E) (hE : stepF E = none) : n ≤ n' ∧ walk (n' - n) y = some E := by
  by_cases hn : n ≤ n'
  · refine ⟨hn, ?_⟩
    have e := walk_add n (n' - n) x
    rw [Nat.add_sub_cancel' hn, h', h] at e
    exact e.symm
  · exfalso
    obtain ⟨d, hd⟩ : ∃ d, n = n' + (d + 1) := ⟨n - n' - 1, by omega⟩
    have e := walk_add n' (d + 1) x
    rw [← hd, h, h'] at e
    rw [show (some E).bind (walk (d + 1)) = walk (d + 1) E from rfl, walk_succ_none hE] at e
    cases e

/-- The three ways in. -/
def Entry (k E : ℕ × ℕ) : Prop :=
  (∃ j n, j.1 < k.1 ∧ j.2 ≤ k.2 ∧ walk n (gateHi j) = some E) ∨
  (∃ j n, j.1 < k.1 ∧ j.2 ≤ k.2 ∧ walk n (gateLo j) = some E) ∨
  (∃ x n, isPaid k x ∧ walk n x = some E)

theorem entry_aux (k E : ℕ × ℕ) (hE : stepF E = none) :
    ∀ (ms : List Move) (x y : ℕ × ℕ), (¬∃ n, walk n x = some E) →
      run k ms x = some y → (∃ n, walk n y = some E) → Entry k E := by
  intro ms
  induction ms with
  | nil =>
    intro x y hx h hy
    have e : x = y := by simpa [run] using h
    subst e
    exact absurd hy hx
  | cons m ms ih =>
    intro x y hx h hy
    have h' : (stepM k x m).bind (run k ms) = some y := h
    cases hz : stepM k x m with
    | none => rw [hz] at h'; cases h'
    | some z =>
      rw [hz] at h'
      have hr : run k ms z = some y := h'
      by_cases hCz : ∃ n, walk n z = some E
      · obtain ⟨n', hn'⟩ := hCz
        cases m with
        | fwd n w =>
          simp only [stepM] at hz
          split_ifs at hz with hw
          · cases hz
            refine absurd ⟨n + n', ?_⟩ hx
            rw [walk_add, hw]
            exact hn'
        | back n w =>
          simp only [stepM] at hz
          split_ifs at hz with hw
          · cases hz
            exact absurd ⟨_, (walk_determ hw hn' hE).2⟩ hx
        | down j =>
          simp only [stepM] at hz
          split_ifs at hz with hj
          · cases hz
            exact Or.inr (Or.inl ⟨j, n', hj.2.1, hj.2.2, hn'⟩)
        | up j =>
          simp only [stepM] at hz
          split_ifs at hz with hj
          · cases hz
            exact Or.inl ⟨j, n', hj.2.1, hj.2.2, hn'⟩
        | paid w =>
          simp only [stepM] at hz
          split_ifs at hz with hp
          · cases hz
            exact Or.inr (Or.inr ⟨z, n', hp.2, hn'⟩)
      · exact ih z y hCz hr hy

theorem walk_gateHi (k : ℕ × ℕ) :
    walk 4 (gateHi k) = some (152 + 2187 * k.1, 2187 * k.2) := by
  have h1 : stepF (89 + 1296 * k.1, 1296 * k.2) = some (134 + 1944 * k.1, 1944 * k.2) :=
    stepF_mk (by omega) (Or.inr ⟨by omega, by omega, by omega⟩)
  have h2 : stepF (134 + 1944 * k.1, 1944 * k.2) = some (67 + 972 * k.1, 972 * k.2) :=
    stepF_mk (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)
  have h3 : stepF (67 + 972 * k.1, 972 * k.2) = some (101 + 1458 * k.1, 1458 * k.2) :=
    stepF_mk (by omega) (Or.inr ⟨by omega, by omega, by omega⟩)
  have h4 : stepF (101 + 1458 * k.1, 1458 * k.2) = some (152 + 2187 * k.1, 2187 * k.2) :=
    stepF_mk (by omega) (Or.inr ⟨by omega, by omega, by omega⟩)
  show walk (3 + 1) (89 + 1296 * k.1, 1296 * k.2) = _
  rw [walk_succ_some h1, walk_succ_some h2, walk_succ_some h3, walk_succ_some h4]
  rfl

theorem not_reach_gateLo (k : ℕ × ℕ) (hodd : k.2 % 2 = 1) :
    ¬∃ n, walk n (gateLo k) = some (152 + 2187 * k.1, 2187 * k.2) := by
  rintro ⟨n, hn⟩
  have h1 : stepF (10 + 144 * k.1, 144 * k.2) = some (5 + 72 * k.1, 72 * k.2) :=
    stepF_mk (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)
  have h2 : stepF (5 + 72 * k.1, 72 * k.2) = some (8 + 108 * k.1, 108 * k.2) :=
    stepF_mk (by omega) (Or.inr ⟨by omega, by omega, by omega⟩)
  have h3 : stepF (8 + 108 * k.1, 108 * k.2) = some (4 + 54 * k.1, 54 * k.2) :=
    stepF_mk (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)
  have h4 : stepF (4 + 54 * k.1, 54 * k.2) = some (2 + 27 * k.1, 27 * k.2) :=
    stepF_mk (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)
  have h5 : stepF (2 + 27 * k.1, 27 * k.2) = none := stepF_odd (by omega)
  have hk : gateLo k = (10 + 144 * k.1, 144 * k.2) := rfl
  rw [hk] at hn
  rcases n with _ | _ | _ | _ | _ | n
  · simp [walk] at hn <;> omega
  · rw [walk_succ_some h1] at hn
    simp [walk] at hn <;> omega
  · rw [walk_succ_some h1, walk_succ_some h2] at hn
    simp [walk] at hn <;> omega
  · rw [walk_succ_some h1, walk_succ_some h2, walk_succ_some h3] at hn
    simp [walk] at hn <;> omega
  · rw [walk_succ_some h1, walk_succ_some h2, walk_succ_some h3, walk_succ_some h4] at hn
    simp [walk] at hn <;> omega
  · rw [walk_succ_some h1, walk_succ_some h2, walk_succ_some h3, walk_succ_some h4,
      walk_succ_none h5] at hn
    cases hn

/-- **Upper entry** (n-39e50e5f36, Theorem 1). -/
theorem upper_entry (k : ℕ × ℕ) (hodd : k.2 % 2 = 1) (ms : List Move)
    (h : run k ms (gateLo k) = some (gateHi k)) :
    (∃ j n, j.1 < k.1 ∧ j.2 ≤ k.2 ∧ walk n (gateHi j) = some (152 + 2187 * k.1, 2187 * k.2)) ∨
    (∃ j n, j.1 < k.1 ∧ j.2 ≤ k.2 ∧ walk n (gateLo j) = some (152 + 2187 * k.1, 2187 * k.2)) ∨
    (∃ x n, isPaid k x ∧ walk n x = some (152 + 2187 * k.1, 2187 * k.2)) :=
  entry_aux k _ (stepF_odd (by omega)) ms _ _ (not_reach_gateLo k hodd) h ⟨4, walk_gateHi k⟩

/-! ## (2) No certificate at depth `d ≤ 6` -/

/-- One step of the intercept modulo `2187` (`1094 = 2⁻¹`). -/
def rstep (b : Bool) (r : ℕ) : ℕ :=
  if b then (1094 * (3 * r + 1)) % 2187 else (1094 * r) % 2187

def rfold : List Bool → ℕ → ℕ
  | [], r => r
  | b :: w, r => rfold w (rstep b r)

/-- A walk is a parity word: slopes scale by `3^#odd / 2^n`, intercepts follow `rstep`. -/
theorem walk_word : ∀ (n a s a' s' : ℕ), walk n (a, s) = some (a', s') →
    ∃ w : List Bool, w.length = n ∧ 2 ^ n * s' = 3 ^ (w.count true) * s ∧
      a' % 2187 = rfold w (a % 2187) := by
  intro n
  induction n with
  | zero =>
    intro a s a' s' h
    have h' : (a, s) = (a', s') := Option.some.inj h
    simp only [Prod.mk.injEq] at h'
    obtain ⟨rfl, rfl⟩ := h'
    exact ⟨[], rfl, by simp, rfl⟩
  | succ n ih =>
    intro a s a' s' h
    cases hz : stepF (a, s) with
    | none => rw [walk_succ_none hz] at h; cases h
    | some z =>
      rw [walk_succ_some hz] at h
      obtain ⟨b, t⟩ := z
      obtain ⟨w, hl, hs, hr⟩ := ih b t a' s' h
      unfold stepF at hz
      dsimp only at hz
      split_ifs at hz with hs2 ha
      · simp only [Option.some.injEq, Prod.mk.injEq] at hz
        obtain ⟨rfl, rfl⟩ := hz
        refine ⟨false :: w, by simp [hl], ?_, ?_⟩
        · have e : 2 * (s / 2) = s := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hs2)
          simp only [List.count_cons]
          simp only [Bool.false_eq_true, beq_iff_eq, if_false, add_zero]
          calc 2 ^ (n + 1) * s' = 2 * (2 ^ n * s') := by ring
            _ = 2 * (3 ^ (w.count true) * (s / 2)) := by rw [hs]
            _ = 3 ^ (w.count true) * (2 * (s / 2)) := by ring
            _ = 3 ^ (w.count true) * s := by rw [e]
        · have key : (a / 2) % 2187 = rstep false (a % 2187) := by
            unfold rstep
            simp only [Bool.false_eq_true, if_false]
            omega
          rw [hr, key]
          rfl
      · simp only [Option.some.injEq, Prod.mk.injEq] at hz
        obtain ⟨rfl, rfl⟩ := hz
        refine ⟨true :: w, by simp [hl], ?_, ?_⟩
        · have e : 2 * (s / 2) = s := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hs2)
          have hc : (true :: w).count true = w.count true + 1 := by simp [List.count_cons]
          rw [hc]
          calc 2 ^ (n + 1) * s' = 2 * (2 ^ n * s') := by ring
            _ = 2 * (3 ^ (w.count true) * (3 * (s / 2))) := by rw [hs]
            _ = 3 ^ (w.count true + 1) * (2 * (s / 2)) := by ring
            _ = 3 ^ (w.count true + 1) * s := by rw [e]
        · have key : ((3 * a + 1) / 2) % 2187 = rstep true (a % 2187) := by
            unfold rstep
            simp only [if_true]
            omega
          rw [hr, key]
          rfl

/-- All parity words of length `n`. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).flatMap (fun w => [false :: w, true :: w])

theorem mem_words : ∀ w : List Bool, w ∈ words w.length := by
  intro w
  induction w with
  | nil => simp [words]
  | cons b w ih =>
    simp only [List.length_cons, words, List.mem_flatMap]
    exact ⟨w, ih, by cases b <;> simp⟩

def good (w : List Bool) : Bool :=
  !(decide (1 ≤ w.length) && decide (w.count true ≤ 6) &&
      decide (2 ^ w.length ≤ 3 ^ (w.count true))) || (rfold w 152 != 152)

set_option maxRecDepth 100000 in
/-- The finite check: no residue path of length `1..9` with at most six odd steps and
`2^n ≤ 3^#odd` returns to `152` modulo `2187`. -/
theorem words_good : ((List.range 10).all fun n => (words n).all good) = true := by
  decide +kernel

theorem no_word (w : List Bool) (h1 : 1 ≤ w.length) (h9 : w.length ≤ 9)
    (h6 : w.count true ≤ 6) (hp : 2 ^ w.length ≤ 3 ^ (w.count true)) :
    rfold w 152 ≠ 152 := by
  have hall := words_good
  rw [List.all_eq_true] at hall
  have hn := hall w.length (List.mem_range.mpr (by omega))
  rw [List.all_eq_true] at hn
  have hg := hn w (mem_words w)
  simp only [good, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, bne_iff_ne, ne_eq] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · exact absurd h1 hg
  · exact absurd h6 hg
  · exact absurd hp hg
  · exact hg

theorem three_pow_le {j e n : ℕ} (h : 3 ^ j ∣ 2 ^ n * 3 ^ e) : j ≤ e := by
  by_contra hc
  have h1 : 3 ^ (e + 1) ∣ 2 ^ n * 3 ^ e := (pow_dvd_pow 3 (by omega)).trans h
  rw [pow_succ, mul_comm (2 ^ n)] at h1
  have h3 : 3 ∣ 2 ^ n := Nat.dvd_of_mul_dvd_mul_left (by positivity) h1
  have h32 : 3 ∣ 2 := Nat.Prime.dvd_of_dvd_pow Nat.prime_three h3
  omega

theorem walk_gateLo (k : ℕ × ℕ) :
    walk 4 (gateLo k) = some (2 + 27 * k.1, 27 * k.2) := by
  have h1 : stepF (10 + 144 * k.1, 144 * k.2) = some (5 + 72 * k.1, 72 * k.2) :=
    stepF_mk (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)
  have h2 : stepF (5 + 72 * k.1, 72 * k.2) = some (8 + 108 * k.1, 108 * k.2) :=
    stepF_mk (by omega) (Or.inr ⟨by omega, by omega, by omega⟩)
  have h3 : stepF (8 + 108 * k.1, 108 * k.2) = some (4 + 54 * k.1, 54 * k.2) :=
    stepF_mk (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)
  have h4 : stepF (4 + 54 * k.1, 54 * k.2) = some (2 + 27 * k.1, 27 * k.2) :=
    stepF_mk (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)
  show walk (3 + 1) (10 + 144 * k.1, 144 * k.2) = _
  rw [walk_succ_some h1, walk_succ_some h2, walk_succ_some h3, walk_succ_some h4]
  rfl

/-- **No certificate at depth `d ≤ 6`** (n-39e50e5f36, corollary of Theorem 2). -/
theorem no_certificate_depth_le_six (d k0 : ℕ) (hd : d ≤ 6) (ms : List Move) :
    run (k0, 3 ^ d) ms (gateLo (k0, 3 ^ d)) ≠ some (gateHi (k0, 3 ^ d)) := by
  intro h
  have hodd3 : 3 ^ d % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  have hE : stepF (152 + 2187 * k0, 2187 * 3 ^ d) = none := stepF_odd (by omega)
  have hP : 1 ≤ 3 ^ d := Nat.one_le_pow _ _ (by norm_num)
  have e7 : (2187 : ℕ) * 3 ^ d = 3 ^ (d + 7) := by rw [pow_add]; ring
  rcases upper_entry (k0, 3 ^ d) hodd3 ms h with ⟨j, n, hj1, hj2, hw⟩ | ⟨j, n, hj1, hj2, hw⟩ |
      ⟨⟨a, s⟩, n, hpaid, hw⟩
  · -- through a smaller upper gate
    simp only at hj1 hj2 hw
    obtain ⟨-, hw'⟩ := walk_determ (walk_gateHi j) hw hE
    generalize n - 4 = m at hw'
    obtain ⟨w, hl, hs, hr⟩ := walk_word m _ _ _ _ hw'
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      have := Option.some.inj hw'
      simp only [Prod.mk.injEq] at this
      omega
    have hs' : 2 ^ m * 3 ^ d * 2187 = 3 ^ (w.count true) * j.2 * 2187 := by
      calc 2 ^ m * 3 ^ d * 2187 = 2 ^ m * (2187 * 3 ^ d) := by ring
        _ = 3 ^ (w.count true) * (2187 * j.2) := hs
        _ = 3 ^ (w.count true) * j.2 * 2187 := by ring
    have hs2 : 2 ^ m * 3 ^ d = 3 ^ (w.count true) * j.2 := Nat.eq_of_mul_eq_mul_right (by norm_num) hs'
    have hc : w.count true ≤ d := three_pow_le (n := m) ⟨j.2, hs2⟩
    have hle : 2 ^ m * 3 ^ d ≤ 3 ^ (w.count true) * 3 ^ d := by
      rw [hs2]; exact Nat.mul_le_mul_left _ hj2
    have hpow : 2 ^ m ≤ 3 ^ (w.count true) := Nat.le_of_mul_le_mul_right hle (by positivity)
    have h729 : 3 ^ (w.count true) ≤ 3 ^ 6 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hm9 : m ≤ 9 := by
      by_contra hc9
      have : 2 ^ 10 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
      norm_num at h729 this
      omega
    have h152 : rfold w 152 = 152 := by
      have := hr
      rw [show (152 + 2187 * k0) % 2187 = 152 by omega,
        show (152 + 2187 * j.1) % 2187 = 152 by omega] at this
      exact this.symm
    exact no_word w (by omega) (by omega) (by omega) (by rw [hl]; exact hpow) h152
  · -- through a smaller lower gate
    simp only at hj1 hj2 hw
    obtain ⟨-, hw'⟩ := walk_determ (walk_gateLo j) hw hE
    generalize n - 4 = m at hw'
    obtain ⟨w, hl, hs, -⟩ := walk_word m _ _ _ _ hw'
    have hcm : w.count true ≤ m := hl ▸ List.count_le_length
    have hs2 : 2 ^ m * 3 ^ (d + 4) = 3 ^ (w.count true) * j.2 := by
      have : 2 ^ m * 3 ^ (d + 4) * 27 = 3 ^ (w.count true) * j.2 * 27 := by
        calc 2 ^ m * 3 ^ (d + 4) * 27 = 2 ^ m * (2187 * 3 ^ d) := by rw [pow_add]; ring
          _ = 3 ^ (w.count true) * (27 * j.2) := hs
          _ = 3 ^ (w.count true) * j.2 * 27 := by ring
      exact Nat.eq_of_mul_eq_mul_right (by norm_num) this
    have hc : w.count true ≤ d + 4 := three_pow_le (n := m) ⟨j.2, hs2⟩
    have hle : 2 ^ m * 81 * 3 ^ d ≤ 3 ^ (w.count true) * 3 ^ d := by
      calc 2 ^ m * 81 * 3 ^ d = 2 ^ m * 3 ^ (d + 4) := by rw [pow_add]; ring
        _ = 3 ^ (w.count true) * j.2 := hs2
        _ ≤ 3 ^ (w.count true) * 3 ^ d := Nat.mul_le_mul_left _ hj2
    have h1 : 2 ^ m * 81 ≤ 3 ^ (w.count true) := Nat.le_of_mul_le_mul_right hle (by positivity)
    have h2 : 2 ^ (w.count true) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hcm
    have h10 : w.count true ≤ 10 := by omega
    generalize w.count true = c at h1 h2 h10
    generalize 2 ^ m = M at h1 h2
    interval_cases c <;> omega
  · -- through a paid form
    simp only [isPaid] at hpaid
    obtain ⟨-, -, hb⟩ := hpaid
    obtain ⟨w, hl, hs, -⟩ := walk_word n _ _ _ _ hw
    have hs2 : 2 ^ n * 3 ^ (d + 7) = 3 ^ (w.count true) * s := by rw [← e7]; exact hs
    have hc : w.count true ≤ d + 7 := three_pow_le (n := n) ⟨s, hs2⟩
    have hQ : 3 ^ (w.count true) ≤ 1594323 :=
      calc 3 ^ (w.count true) ≤ 3 ^ 13 := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ = 1594323 := by norm_num
    have hN : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have c1 : 196609 * (2187 * 3 ^ d) ≤ 196609 * (2 ^ n * (2187 * 3 ^ d)) :=
      Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hN)
    have c2 : 196609 * (2 ^ n * (2187 * 3 ^ d)) ≤ 3 ^ (w.count true) * (144 * 3 ^ d) := by
      rw [hs]
      calc 196609 * (3 ^ (w.count true) * s) = 3 ^ (w.count true) * (196609 * s) := by ring
        _ ≤ 3 ^ (w.count true) * (144 * 3 ^ d) := Nat.mul_le_mul_left _ hb
    have c3 : 3 ^ (w.count true) * (144 * 3 ^ d) ≤ 1594323 * (144 * 3 ^ d) :=
      Nat.mul_le_mul_right _ hQ
    have := le_trans c1 (le_trans c2 c3)
    generalize 3 ^ d = P at this hP
    omega

end CollatzConjecture.TernaryUpperEntry
