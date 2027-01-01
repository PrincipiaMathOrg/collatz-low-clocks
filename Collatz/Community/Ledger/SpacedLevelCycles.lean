import Mathlib
import Collatz.Community.Ledger.LevelSwitchCount
import Collatz.Community.Ledger.LevelPeakBound
import Collatz.Community.Ledger.MultiLevel136
import Collatz.Community.Ledger.LogTwoThreeGap

/-!
# Theorem F (moon-cycles): time-spaced level cycles, rows `(2, 45)` and `(4, 70)`, every `K`

Levels follow `LevelPeakBound`: `e i + h (i+1) = b i + h i` with `b i = ⌊(i+1)S/K⌋ - ⌊iS/K⌋`,
`h < L`. `Spaced h r`: any two level changes (times `j` with `h j ≠ h (j+1)`, on `ℕ`, so cyclically)
are at least `r` apart. Results (no hypothesis beyond the cycle data and `10946 ≤ K`, which a
positive shortcut cycle avoiding `1` has by `CycleOddStepsTenMillion.odd_steps_ge`):
* `no_spaced_cycle_2_45`: no such cycle with `L = 2`, `r = 45`;
* `no_spaced_cycle_4_70`: none with `L = 4`, `r = 70` (so none with `L ≤ 4`, `r ≥ 70`).

Pieces (n-moon-cycles §2, critic-190 §4):
* `K_le_count`: if all states are `< 3^l`, then `K ≤ (l+1) · #(level windows of length l+1)`. The
  letter window at `i` is fixed by the template phase class `σ i ∈ [0, l]` (the floor vector
  `⌊(iS mod K + jS)/K⌋` is monotone in the phase) and the level window; `LevelSwitchCount.window_mod`
  makes the `K` letter windows distinct.
* `win_rec`, `rec_bound`: spaced level windows obey `c(n+1) ≤ c n + (L-1) c(max (n+1-r) 1)`, so
  `c n ≤ A (gn/gd)^n` once `gn^r ≥ gd gn^(r-1) + (L-1) gd^r` (`213/200` for `(2,45)`, `53/50`
  for `(4,70)`).
* `peak_of_gap` + `farey_measure`: `LevelPeakBound.peak_core` with `Λ ≥ δ` from a Farey pair of
  convergents of `log₂ 3` (`LogTwoThreeGap.log_gap_ge`); the power comparisons up to `10^49` are
  checked by `pow_lt_pow_of_wcheck`, `PowerCompare` with a 400-bit mantissa.
* `erichou_peak` + `tail_gen`: above `3^101` resp. `3^77`, `MultiLevel136.peak136`
  (Erichou `μ = 13.6`) and an induction `m → m + 5`.
Only two (resp. three) Farey pairs are needed below the Erichou range.
Note: for `L = 2` and `10^10 ≤ K ≤ 10^200`, `TwoLevelUncond.no_two_level_cycle` already excludes
every two-level cycle; row `(2,45)` is new only outside that range. Row `(4,70)` is not covered
by earlier files (rank-order counts need sparse rank changes).
-/

namespace CollatzConjecture.SpacedLevelCycles

open Finset

/-! ## Wide power comparison (the `PowerCompare` scheme with a mantissa of `w` bits) -/

/-- Bits dropped to keep about `w + 1` leading bits. -/
def wsh (w t : ℕ) : ℕ := Nat.log2 t - w

/-- A floating lower bound `(m, s)`, `m * 2^s ≤ b^n`. -/
def wlowPow (w b : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | f + 1, n => if n = 0 then (1, 0) else
      let x := wlowPow w b f (n / 2)
      let t := x.1 * x.1 * b ^ (n % 2)
      (t >>> wsh w t, 2 * x.2 + wsh w t)

/-- A floating upper bound `(m, s)`, `b^n ≤ m * 2^s` for `n < 2^f`. -/
def whighPow (w b : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1, 0)
  | f + 1, n => if n = 0 then (1, 0) else
      let x := whighPow w b f (n / 2)
      let t := x.1 * x.1 * b ^ (n % 2)
      ((t + 2 ^ wsh w t - 1) >>> wsh w t, 2 * x.2 + wsh w t)

theorem wlowPow_le (w b : ℕ) : ∀ f n, (wlowPow w b f n).1 * 2 ^ (wlowPow w b f n).2 ≤ b ^ n
  | 0, n => by simp [wlowPow]
  | f + 1, n => by
    by_cases hn : n = 0
    · subst hn
      simp [wlowPow]
    · have h := PowerCompare.low_core (d := n % 2)
        (r := wsh w ((wlowPow w b f (n / 2)).1 * (wlowPow w b f (n / 2)).1 * b ^ (n % 2)))
        (wlowPow_le w b f (n / 2))
      rw [Nat.div_add_mod] at h
      simp only [wlowPow, hn, ↓reduceIte]
      exact h

theorem le_whighPow (w b : ℕ) :
    ∀ f n, n < 2 ^ f → b ^ n ≤ (whighPow w b f n).1 * 2 ^ (whighPow w b f n).2
  | 0, n, hn => by
    have h0 : n = 0 := by
      rw [pow_zero] at hn
      omega
    subst h0
    simp [whighPow]
  | f + 1, n, hn => by
    by_cases h0 : n = 0
    · subst h0
      simp [whighPow]
    · have h := PowerCompare.high_core (d := n % 2)
        (r := wsh w ((whighPow w b f (n / 2)).1 * (whighPow w b f (n / 2)).1 * b ^ (n % 2)))
        (le_whighPow w b f (n / 2) (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hn)))
      rw [Nat.div_add_mod] at h
      simp only [whighPow, h0, ↓reduceIte]
      exact h

/-- The floating comparison certifying `a ^ x < b ^ y` with a `w`-bit mantissa. -/
def wcheck (w a x b y f : ℕ) : Bool :=
  decide (x < 2 ^ f) &&
    decide ((whighPow w a f x).1 * 2 ^ ((whighPow w a f x).2 - (wlowPow w b f y).2) <
      (wlowPow w b f y).1 * 2 ^ ((wlowPow w b f y).2 - (whighPow w a f x).2))

theorem pow_lt_pow_of_wcheck {w a x b y f : ℕ} (h : wcheck w a x b y f = true) :
    a ^ x < b ^ y := by
  simp only [wcheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hx, hlt⟩ := h
  exact lt_of_le_of_lt (le_whighPow w a f x hx)
    (lt_of_lt_of_le (PowerCompare.lt_of_shift hlt) (wlowPow_le w b f y))

/-! ## Level windows and their count -/

/-- The level window of length `n` at time `i`. -/
def win (h : ℕ → ℕ) (n i : ℕ) : List ℕ := (List.range n).map (fun j => h (i + j))

theorem win_eq_iff {h : ℕ → ℕ} {n a b : ℕ} :
    win h n a = win h n b ↔ ∀ k < n, h (a + k) = h (b + k) := by
  constructor
  · intro heq k hk
    have := congrArg (fun l => l[k]?) heq
    simpa [win, List.getElem?_map, List.getElem?_range hk] using this
  · intro H
    unfold win
    apply List.map_congr_left
    intro k hk
    exact H k (List.mem_range.mp hk)

/-- If `g` determines `f` on `s`, then `f` takes at most as many values on `s` as `g`. -/
theorem image_card_le {α β γ : Type*} [DecidableEq β] [DecidableEq γ] {s : Finset α}
    {f : α → β} {g : α → γ} (H : ∀ a ∈ s, ∀ b ∈ s, g a = g b → f a = f b) :
    (s.image f).card ≤ (s.image g).card := by
  have h1 : s.image f = (s.image (fun a => (g a, f a))).image Prod.snd := by
    rw [Finset.image_image]; rfl
  have h2 : s.image g = (s.image (fun a => (g a, f a))).image Prod.fst := by
    rw [Finset.image_image]; rfl
  rw [h1, h2, Finset.card_image_of_injOn (f := Prod.fst)]
  · exact Finset.card_image_le
  · intro p hp q hq hpq
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hp hq
    obtain ⟨a, ha, rfl⟩ := hp
    obtain ⟨b, hb, rfl⟩ := hq
    simp only at hpq ⊢
    exact Prod.ext hpq (H a ha b hb hpq)

/-- Rank of `v` among the values `≠ c`. -/
def skip (c v : ℕ) : ℕ := if v < c then v else v - 1

theorem skip_inj {c v v' : ℕ} (hv : v ≠ c) (hv' : v' ≠ c) (h : skip c v = skip c v') :
    v = v' := by
  unfold skip at h
  split_ifs at h <;> omega

theorem win_one_card {L : ℕ} {h : ℕ → ℕ} (hh : ∀ i, h i < L) (I : Finset ℕ) :
    (I.image (win h 1)).card ≤ L := by
  have h1 : (I.image (win h 1)).card ≤ (I.image h).card := by
    apply image_card_le
    intro a _ b _ hab
    rw [win_eq_iff]
    intro k hk
    have : k = 0 := by omega
    subst this
    simpa using hab
  have h2 : I.image h ⊆ range L := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (hh i)
  calc _ ≤ _ := h1
    _ ≤ (range L).card := Finset.card_le_card h2
    _ = L := Finset.card_range L

/-- One step of the window recursion for levels whose changes are at least `r` apart. -/
theorem win_rec {L r : ℕ} (hr : 1 ≤ r) {h : ℕ → ℕ} (hh : ∀ i, h i < L)
    (hsp : ∀ j j', j < j' → h j ≠ h (j + 1) → h j' ≠ h (j' + 1) → r ≤ j' - j)
    (I : Finset ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (I.image (win h (n + 1))).card ≤
      (I.image (win h n)).card + (I.image (win h (max (n + 1 - r) 1))).card * (L - 1) := by
  set m := max (n + 1 - r) 1 with hm
  set I1 := I.filter (fun i => h (i + (n - 1)) = h (i + n))
  set I2 := I.filter (fun i => ¬ h (i + (n - 1)) = h (i + n))
  have hsplit : I.image (win h (n + 1)) = I1.image (win h (n + 1)) ∪ I2.image (win h (n + 1)) := by
    rw [← Finset.image_union, Finset.filter_union_filter_not_eq]
  -- no change at the end: the window extends its prefix
  have c1 : (I1.image (win h (n + 1))).card ≤ (I.image (win h n)).card := by
    have : (I1.image (win h (n + 1))).card ≤ (I1.image (win h n)).card := by
      apply image_card_le
      intro a ha b hb hab
      rw [win_eq_iff] at hab ⊢
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | hk
      · exact hab k hk
      · subst hk
        rw [← ha', ← hb']
        exact hab _ (by omega)
    exact this.trans (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _)))
  -- a change at the end: the last `r - 1` levels are constant
  have hconst : ∀ i ∈ I2, ∀ t, m - 1 + t ≤ n - 1 → h (i + (m - 1 + t)) = h (i + (m - 1)) := by
    intro i hi t
    have hi' := (Finset.mem_filter.mp hi).2
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      rw [← ih (by omega)]
      by_contra hne
      have hne' : h (i + (m - 1 + t)) ≠ h (i + (m - 1 + t) + 1) := by
        intro heq; apply hne; rw [heq]; rfl
      have hlast : h (i + (n - 1)) ≠ h (i + (n - 1) + 1) := by
        rw [show i + (n - 1) + 1 = i + n by omega]; exact hi'
      have := hsp _ _ (by omega) hne' hlast
      omega
  have c2 : (I2.image (win h (n + 1))).card ≤ (I.image (win h m)).card * (L - 1) := by
    have : (I2.image (win h (n + 1))).card ≤
        (I2.image (fun i => (win h m i, skip (h (i + (m - 1))) (h (i + n))))).card := by
      apply image_card_le
      intro a ha b hb hab
      simp only [Prod.mk.injEq] at hab
      obtain ⟨hw, hs⟩ := hab
      rw [win_eq_iff] at hw ⊢
      have hma : h (a + (m - 1)) = h (b + (m - 1)) := hw _ (by omega)
      intro k hk
      by_cases hkm : k < m
      · exact hw k hkm
      by_cases hkn : k = n
      · rw [hkn]
        have hca := hconst a ha (n - 1 - (m - 1)) (by omega)
        have hcb := hconst b hb (n - 1 - (m - 1)) (by omega)
        rw [show m - 1 + (n - 1 - (m - 1)) = n - 1 by omega] at hca hcb
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        rw [hma] at hs
        apply skip_inj _ _ hs
        · intro hc; apply ha'; rw [hca, hc, hma]
        · intro hc; apply hb'; rw [hcb, hc]
      · have hca := hconst a ha (k - (m - 1)) (by omega)
        have hcb := hconst b hb (k - (m - 1)) (by omega)
        rw [show m - 1 + (k - (m - 1)) = k by omega] at hca hcb
        rw [hca, hcb, hma]
    refine this.trans ?_
    rw [← Finset.card_range (L - 1), ← Finset.card_product]
    apply Finset.card_le_card
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    refine Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.filter_subset _ _ hi), ?_⟩
    have hca := hconst i hi (n - 1 - (m - 1)) (by omega)
    rw [show m - 1 + (n - 1 - (m - 1)) = n - 1 by omega] at hca
    have hi' := (Finset.mem_filter.mp hi).2
    have hne : h (i + n) ≠ h (i + (m - 1)) := by
      intro hc; apply hi'; rw [hca, hc]
    have h1 := hh (i + n)
    have h2 := hh (i + (m - 1))
    rw [Finset.mem_range]
    unfold skip
    split_ifs <;> omega
  calc (I.image (win h (n + 1))).card
      ≤ (I1.image (win h (n + 1))).card + (I2.image (win h (n + 1))).card := by
        rw [hsplit]; exact Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add c1 c2

/-- Exponential bound for a sequence obeying the window recursion. -/
theorem rec_bound {L r A gn gd : ℕ} (hr : 1 ≤ r) (c : ℕ → ℕ) (hc1 : c 1 ≤ L)
    (hrec : ∀ n, 1 ≤ n → c (n + 1) ≤ c n + c (max (n + 1 - r) 1) * (L - 1))
    (hbase : ∀ n, 1 ≤ n → n ≤ r → (L + (n - 1) * (L * (L - 1))) * gd ^ n ≤ A * gn ^ n)
    (hstep : gd * gn ^ (r - 1) + (L - 1) * gd ^ r ≤ gn ^ r) :
    ∀ n, 1 ≤ n → c n * gd ^ n ≤ A * gn ^ n := by
  have p1 : ∀ n, 1 ≤ n → n ≤ r → c n ≤ L + (n - 1) * (L * (L - 1)) := by
    intro n hn1
    induction n with
    | zero => omega
    | succ n ih =>
      intro hnr
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0; simpa using hc1
      have h1 := hrec n h0
      rw [show max (n + 1 - r) 1 = 1 by omega] at h1
      have h2 := ih h0 (by omega)
      have h3 : c 1 * (L - 1) ≤ L * (L - 1) := Nat.mul_le_mul_right _ hc1
      have h4 : (n + 1 - 1) * (L * (L - 1)) = (n - 1) * (L * (L - 1)) + L * (L - 1) := by
        rw [show n + 1 - 1 = (n - 1) + 1 by omega, add_mul, one_mul]
      omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hnr : n ≤ r
    · exact le_trans (Nat.mul_le_mul_right _ (p1 n hn hnr)) (hbase n hn hnr)
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m, k = m + r' + 1 := ⟨k - r' - 1, by omega⟩
    have hmax : max (m + r' + 1 + 1 - (r' + 1)) 1 = m + 1 := by omega
    have h1 := hrec (m + r' + 1) (by omega)
    rw [hmax] at h1
    have ihk := ih (m + r' + 1) (by omega) (by omega)
    have ihm := ih (m + 1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    calc c (m + r' + 1 + 1) * gd ^ (m + r' + 1 + 1)
        ≤ (c (m + r' + 1) + c (m + 1) * (L - 1)) * gd ^ (m + r' + 1 + 1) :=
          Nat.mul_le_mul_right _ h1
      _ = gd * (c (m + r' + 1) * gd ^ (m + r' + 1)) +
            (L - 1) * gd ^ (r' + 1) * (c (m + 1) * gd ^ (m + 1)) := by ring
      _ ≤ gd * (A * gn ^ (m + r' + 1)) + (L - 1) * gd ^ (r' + 1) * (A * gn ^ (m + 1)) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ihk) (Nat.mul_le_mul_left _ ihm)
      _ = A * gn ^ (m + 1) * (gd * gn ^ r' + (L - 1) * gd ^ (r' + 1)) := by ring
      _ ≤ A * gn ^ (m + 1) * gn ^ (r' + 1) := Nat.mul_le_mul_left _ hstep
      _ = A * gn ^ (m + r' + 1 + 1) := by ring

/-! ## Letter windows: position is determined by the template phase and the level window -/

theorem floor_split {K S : ℕ} (hK : 0 < K) (i j : ℕ) :
    (i + j) * S / K = i * S / K + (i * S % K + j * S) / K := by
  have e : (i + j) * S = (i * S % K + j * S) + K * (i * S / K) := by
    rw [add_mul]; have := Nat.div_add_mod (i * S) K; omega
  rw [e, Nat.add_mul_div_left _ _ hK, add_comm]

/-- **Window count.** If every state is below `3^l`, the `K` times are told apart by the pair
(template phase class `σ ∈ [0, l]`, level window of length `l + 1`). -/
theorem K_le_count {K S l : ℕ} (hK : 1 ≤ K) {x e h : ℕ → ℕ}
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hl : ∀ i, x i < 3 ^ l) :
    K ≤ (l + 1) * ((range K).image (win h (l + 1))).card := by
  have hK0 : 0 < K := hK
  have hFlo : ∀ ρ j, j * S / K ≤ (ρ + j * S) / K := fun ρ j => Nat.div_le_div_right (by omega)
  have hFhi : ∀ ρ j, ρ < K → (ρ + j * S) / K ≤ j * S / K + 1 := by
    intro ρ j hρ
    calc (ρ + j * S) / K ≤ (j * S + K) / K := Nat.div_le_div_right (by omega)
      _ = j * S / K + 1 := Nat.add_div_right _ hK0
  let σ : ℕ → ℕ := fun i => ∑ j ∈ range (l + 1), ((i * S % K + j * S) / K - j * S / K)
  have hσlt : ∀ i, σ i < l + 1 := by
    intro i
    show ∑ j ∈ range (l + 1), ((i * S % K + j * S) / K - j * S / K) < l + 1
    rw [Finset.sum_range_succ']
    have h0 : (i * S % K + 0 * S) / K - 0 * S / K = 0 := by
      rw [zero_mul, add_zero, Nat.zero_div, Nat.div_eq_of_lt (Nat.mod_lt _ hK0)]
    have h1 : ∑ j ∈ range l, ((i * S % K + (j + 1) * S) / K - (j + 1) * S / K) ≤
        ∑ j ∈ range l, 1 := Finset.sum_le_sum (fun j _ => by
          have := hFhi (i * S % K) (j + 1) (Nat.mod_lt _ hK0); omega)
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at h1
    omega
  have hmaps : Set.MapsTo (fun i => (σ i, win h (l + 1) i)) (range K : Set ℕ)
      ((range (l + 1) ×ˢ (range K).image (win h (l + 1)) : Finset (ℕ × List ℕ)) :
        Set (ℕ × List ℕ)) := by
    intro i hi
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range]
    exact ⟨hσlt i, Finset.mem_image_of_mem _ (Finset.mem_coe.mp hi)⟩
  have hinjOn : Set.InjOn (fun i => (σ i, win h (l + 1) i)) (range K : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    simp only [Prod.mk.injEq] at hab
    obtain ⟨hσab, hw⟩ := hab
    rw [win_eq_iff] at hw
    have key : ∀ ρ ρ', ρ ≤ ρ' →
        ∑ j ∈ range (l + 1), ((ρ + j * S) / K - j * S / K) =
          ∑ j ∈ range (l + 1), ((ρ' + j * S) / K - j * S / K) →
        ∀ j ≤ l, (ρ + j * S) / K = (ρ' + j * S) / K := by
      intro ρ ρ' hle hs j hj
      have hmono : ∀ j, (ρ + j * S) / K ≤ (ρ' + j * S) / K :=
        fun j => Nat.div_le_div_right (by omega)
      have := (Finset.sum_eq_sum_iff_of_le (fun j _ => Nat.sub_le_sub_right (hmono j) _)).mp hs j
        (Finset.mem_range.mpr (by omega))
      have := hFlo ρ j
      have := hFlo ρ' j
      omega
    have hFeq : ∀ j ≤ l, (a * S % K + j * S) / K = (b * S % K + j * S) / K := by
      rcases le_total (a * S % K) (b * S % K) with h1 | h1
      · exact key _ _ h1 hσab
      · intro j hj; exact (key _ _ h1 hσab.symm j hj).symm
    have hlet : ∀ k < l, e (a + k) = e (b + k) := by
      intro k hk
      have ea := he (a + k)
      have eb := he (b + k)
      rw [show a + k + 1 = a + (k + 1) by ring, floor_split hK0 a (k + 1),
        floor_split hK0 a k] at ea
      rw [show b + k + 1 = b + (k + 1) by ring, floor_split hK0 b (k + 1),
        floor_split hK0 b k] at eb
      have f1 := hFeq (k + 1) (by omega)
      have f0 := hFeq k (by omega)
      have h0 := hw k (by omega)
      have h1 := hw (k + 1) (by omega)
      rw [f1, f0, h0, h1] at ea
      generalize (b * S % K + (k + 1) * S) / K = u1 at ea eb
      generalize (b * S % K + k * S) / K = u0 at ea eb
      generalize a * S / K = va at ea
      generalize b * S / K = vb at eb
      omega
    have hm := LevelSwitchCount.window_mod hinj hstep hl a b hlet
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hm
  have := Finset.card_le_card_of_injOn _ hmaps hinjOn
  rwa [Finset.card_range, Finset.card_product, Finset.card_range] at this

/-! ## Peak bound from a lower bound on `Λ = S log 2 - K log 3` -/

theorem peak_of_gap {K S L l B : ℕ} (hK : 1 ≤ K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    {D : ℝ} (hD : 0 < D) (hΛ : D ≤ S * Real.log 2 - K * Real.log 3) (hKB : K ≤ B)
    (hnum : (2 : ℝ) ^ L * B ≤ 3 * D * 3 ^ l) : ∀ i, x i < 3 ^ l := by
  intro i
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  set T : ℝ := (2 : ℝ) ^ ((K : ℝ)⁻¹) with hTdef
  have hTS : T ^ S = 3 * Real.exp ((S * Real.log 2 - K * Real.log 3) / K) := by
    rw [hTdef, Real.rpow_def_of_pos (by norm_num), ← Real.exp_nat_mul,
      show (S : ℝ) * (Real.log 2 * (K : ℝ)⁻¹) =
        Real.log 3 + (S * Real.log 2 - K * Real.log 3) / K by field_simp; ring,
      Real.exp_add, Real.exp_log (by norm_num)]
  have hβ : 3 * (D / K) ≤ T ^ S - 3 := by
    have h1 := Real.add_one_le_exp ((S * Real.log 2 - K * Real.log 3) / K)
    have h2 : D / K ≤ (S * Real.log 2 - K * Real.log 3) / K :=
      div_le_div_of_nonneg_right hΛ hKR.le
    rw [hTS]
    linarith
  have hDK : 0 < 3 * (D / K) := by positivity
  have ht : 3 < T ^ S := by linarith
  have hcore := LevelPeakBound.peak_core hK hx hodd hstep hh hhp he ht i
  have hx0 : (0 : ℝ) ≤ x i := Nat.cast_nonneg _
  have h1 : 3 * (D / K) * x i < 2 ^ L := by
    nlinarith [mul_le_mul_of_nonneg_right hβ hx0]
  have h2 : (x i : ℝ) * (3 * D) < 2 ^ L * K := by
    have e1 : 3 * (D / K) * x i = (x i * (3 * D)) / K := by field_simp
    rw [e1, div_lt_iff₀ hKR] at h1
    exact h1
  have h3 : (2 : ℝ) ^ L * K ≤ 2 ^ L * B :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hKB) (by positivity)
  have h4 : (x i : ℝ) * (3 * D) < 3 ^ l * (3 * D) := by linarith
  have h5 : (x i : ℝ) < 3 ^ l := lt_of_mul_lt_mul_right h4 (by positivity)
  exact_mod_cast h5

/-- A Farey pair `p'/q' < log₂ 3 < p/q` and a closer upper bound `P/Q` give
`Λ ≥ 0.6931471803 (pQ - qP)/Q` for every `0 < K < q + q'` and `3^K < 2^S`. -/
theorem farey_measure {p q p' q' P Q K S : ℕ} (hdet : p * q' = p' * q + 1)
    (hlow : 2 ^ p' < 3 ^ q') (hup : 3 ^ q < 2 ^ p) (hnext : 3 ^ Q < 2 ^ P) (hQ : 0 < Q)
    (hqP : q * P ≤ p * Q) (hK : 0 < K) (hKq : K < q + q') (h : 3 ^ K < 2 ^ S) :
    0.6931471803 * ((p : ℝ) * Q - q * P) / Q ≤ S * Real.log 2 - K * Real.log 3 := by
  have h1 := LogTwoThreeGap.log_gap_ge hdet hlow hup hK hKq h
  have h2 := LogTwoThreeEnclosure.mul_log_gt hnext
  have hl2 := Real.log_two_gt_d9
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hpos : (0 : ℝ) ≤ p * Q - q * P := by
    have : (q : ℝ) * P ≤ p * Q := by exact_mod_cast hqP
    linarith
  have h3 : (q : ℝ) * (Q * Real.log 3) ≤ q * (P * Real.log 2) :=
    mul_le_mul_of_nonneg_left h2.le (by positivity)
  have h4 : 0.6931471803 * ((p : ℝ) * Q - q * P) ≤ Real.log 2 * (p * Q - q * P) :=
    mul_le_mul_of_nonneg_right hl2.le hpos
  have h5 : ((p : ℝ) * Real.log 2 - q * Real.log 3) * Q =
      Real.log 2 * (p * Q - q * P) + (q * (P * Real.log 2) - q * (Q * Real.log 3)) := by ring
  have h6 : ((p : ℝ) * Real.log 2 - q * Real.log 3) * Q ≤
      (S * Real.log 2 - K * Real.log 3) * Q := mul_le_mul_of_nonneg_right h1 hQR.le
  rw [div_le_iff₀ hQR]
  linarith

/-! ## Generic row lemmas -/

/-- Spacing hypothesis: level changes (times `j` with `h j ≠ h (j+1)`) are at least `r` apart. -/
def Spaced (h : ℕ → ℕ) (r : ℕ) : Prop :=
  ∀ j j', j < j' → h j ≠ h (j + 1) → h j' ≠ h (j' + 1) → r ≤ j' - j

/-- Segment bound: if every state is below `3^l`, then `K · gd^(l+1) ≤ (l+1) · A · gn^(l+1)`,
given the numeric row data (`#windows(n) ≤ A (gn/gd)^n`). -/
theorem seg_row {K S L r A gn gd l : ℕ} (hr : 1 ≤ r)
    (hbase : ∀ n < r + 1, 1 ≤ n → (L + (n - 1) * (L * (L - 1))) * gd ^ n ≤ A * gn ^ n)
    (hgs : gd * gn ^ (r - 1) + (L - 1) * gd ^ r ≤ gn ^ r)
    (hK : 1 ≤ K) {x e h : ℕ → ℕ}
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hsp : Spaced h r) (hl : ∀ i, x i < 3 ^ l) :
    K * gd ^ (l + 1) ≤ (l + 1) * A * gn ^ (l + 1) := by
  have h1 := K_le_count hK hinj hstep he hl
  have h2 := rec_bound hr (fun n => ((range K).image (win h n)).card) (win_one_card hh _)
    (fun n hn => win_rec hr hh hsp _ hn) (fun n h1 h2 => hbase n (by omega) h1) hgs (l + 1)
    (by omega)
  calc K * gd ^ (l + 1) ≤ (l + 1) * ((range K).image (win h (l + 1))).card * gd ^ (l + 1) :=
        Nat.mul_le_mul_right _ h1
    _ = (l + 1) * (((range K).image (win h (l + 1))).card * gd ^ (l + 1)) := by ring
    _ ≤ (l + 1) * (A * gn ^ (l + 1)) := Nat.mul_le_mul_left _ h2
    _ = (l + 1) * A * gn ^ (l + 1) := by ring

/-- The exponent used in the Erichou range, `3^m ≤ K < 3^(m+1)`, `2^L ≤ 3^w`. -/
def ltw (w m : ℕ) : ℕ := (73 * (m + 1) + 4) / 5 + 111 + w

theorem tail_gen {A gn gd w m0 : ℕ} (hgd : 0 < gd)
    (hbase : ∀ k < 5, (ltw w (m0 + k) + 1) * A * gn ^ (ltw w (m0 + k) + 1) <
      3 ^ (m0 + k) * gd ^ (ltw w (m0 + k) + 1))
    (hab : gn ^ 73 ≤ 243 * gd ^ 73) (hd : 73 * gn ^ 73 ≤ 112 * (243 * gd ^ 73 - gn ^ 73)) :
    ∀ m, m0 ≤ m → (ltw w m + 1) * A * gn ^ (ltw w m + 1) < 3 ^ m * gd ^ (ltw w m + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hm5 : m < m0 + 5
    · have := hbase (m - m0) (by omega)
      rwa [show m0 + (m - m0) = m by omega] at this
    have ih5 := ih (m - 5) (by omega) (by omega)
    have hl : ltw w m + 1 = (ltw w (m - 5) + 1) + 73 := by unfold ltw; omega
    have hn : 112 ≤ ltw w (m - 5) + 1 := by unfold ltw; omega
    rw [hl]
    generalize ltw w (m - 5) + 1 = n at ih5 hn
    have hm' : 3 ^ m = 3 ^ (m - 5) * 243 := by
      rw [show m = (m - 5) + 5 by omega, pow_add]; norm_num
    have key : (n + 73) * gn ^ 73 ≤ n * (243 * gd ^ 73) := by
      have hab' : gn ^ 73 + (243 * gd ^ 73 - gn ^ 73) = 243 * gd ^ 73 := by omega
      generalize gn ^ 73 = a at hab' hd ⊢
      generalize 243 * gd ^ 73 - a = d at hab' hd
      rw [← hab']
      nlinarith
    calc (n + 73) * A * gn ^ (n + 73) = A * gn ^ n * ((n + 73) * gn ^ 73) := by ring
      _ ≤ A * gn ^ n * (n * (243 * gd ^ 73)) := Nat.mul_le_mul_left _ key
      _ = (n * A * gn ^ n) * (243 * gd ^ 73) := by ring
      _ < (3 ^ (m - 5) * gd ^ n) * (243 * gd ^ 73) := by
          exact Nat.mul_lt_mul_of_pos_right ih5 (by positivity)
      _ = 3 ^ m * gd ^ (n + 73) := by rw [hm']; ring

theorem ceil_le_ltw {K m L w : ℕ} (hK : 1 ≤ K) (hm : K < 3 ^ (m + 1)) (hLw : 2 ^ L ≤ 3 ^ w) :
    ⌈Real.logb 3 (2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) / (3 * MultiLevel136.c136))⌉₊ ≤
      ltw w m := by
  set N := (73 * (m + 1) + 4) / 5 with hNdef
  have hN : (m + 1) * 73 ≤ N * 5 := by omega
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hKpow : (K : ℝ) ^ (1 + (68 : ℝ) / 5) ≤ 3 ^ N := by
    have e5 : ((K : ℝ) ^ (1 + (68 : ℝ) / 5)) ^ (5 : ℕ) = (K : ℝ) ^ (73 : ℕ) := by
      rw [← Real.rpow_mul_natCast hK0.le, ← Real.rpow_natCast]; norm_num
    have hk : (K : ℝ) ≤ 3 ^ (m + 1) := by exact_mod_cast hm.le
    have h73 : (K : ℝ) ^ (73 : ℕ) ≤ ((3 : ℝ) ^ N) ^ (5 : ℕ) := by
      calc (K : ℝ) ^ (73 : ℕ) ≤ ((3 : ℝ) ^ (m + 1)) ^ (73 : ℕ) := pow_le_pow_left₀ hK0.le hk 73
        _ = (3 : ℝ) ^ ((m + 1) * 73) := by rw [← pow_mul]
        _ ≤ (3 : ℝ) ^ (N * 5) := pow_le_pow_right₀ (by norm_num) hN
        _ = ((3 : ℝ) ^ N) ^ (5 : ℕ) := by rw [pow_mul]
    rw [← e5] at h73
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num)).mp h73
  have hc := MultiLevel136.inv3c_le
  have hc0 := MultiLevel136.c136_pos
  have hLw' : (2 : ℝ) ^ L ≤ 3 ^ w := by exact_mod_cast hLw
  have hA : 2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) / (3 * MultiLevel136.c136) ≤
      3 ^ (N + 111 + w) := by
    rw [div_eq_mul_one_div]
    calc 2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) * (1 / (3 * MultiLevel136.c136))
        ≤ 3 ^ w * 3 ^ N * 3 ^ 111 := by gcongr
      _ = 3 ^ (N + 111 + w) := by ring
  have hA0 : 0 < 2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) / (3 * MultiLevel136.c136) := by
    positivity
  rw [Nat.ceil_le]
  have : Real.logb 3 (2 ^ L * (K : ℝ) ^ (1 + (68 : ℝ) / 5) / (3 * MultiLevel136.c136)) ≤
      ((N + 111 + w : ℕ) : ℝ) := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hA0, Real.rpow_natCast]; exact hA
  simpa [ltw, hNdef] using this

/-- Erichou range of a row: states are below `3^(ltw w m)` for `m = log₃ K`. -/
theorem erichou_peak {K S L w : ℕ} (hK : 1 ≤ K) (hLw : 2 ^ L ≤ 3 ^ w) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < L)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i) :
    ∀ i, x i < 3 ^ ltw w (Nat.log 3 K) := by
  have hpk := MultiLevel136.peak136 hK hx hodd hstep hh hhp he
  intro i
  exact lt_of_lt_of_le (hpk i) (Nat.pow_le_pow_right (by norm_num)
    (ceil_le_ltw hK (Nat.lt_pow_succ_log_self (by norm_num) K) hLw))

/-! ## Row `(L, r) = (2, 45)` -/

/-- **Theorem F, row `(L, r) = (2, 45)`.** A `K`-periodic `3x+1` cycle of odd states whose
levels `h ∈ {0, 1}` (convention of `LevelPeakBound`: `e i = b i + h i - h (i+1)`) change at
times at least `45` apart, cyclically, has `K < 10946`. (A positive shortcut cycle avoiding `1`
has at least `10946` odd steps: `CycleOddStepsTenMillion.odd_steps_ge`.) -/
theorem no_spaced_cycle_2_45 {K S : ℕ} (hK : 10946 ≤ K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < 2)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hsp : Spaced h 45) : False := by
  have hK1 : 1 ≤ K := by omega
  have h32 := TwoLevelUncond.three_lt_two (by omega) hx hodd hstep hhp he
  have hb : ∀ n < 45 + 1, 1 ≤ n → (2 + (n - 1) * (2 * (2 - 1))) * 200 ^ n ≤ 12 * 213 ^ n := by
    decide +kernel
  have hg : 200 * 213 ^ (45 - 1) + (2 - 1) * 200 ^ 45 ≤ 213 ^ 45 := by norm_num
  have seg := fun {l : ℕ} (hl : ∀ i, x i < 3 ^ l) =>
    seg_row (by norm_num) hb hg hK1 hinj hstep hh he hsp hl
  rcases lt_or_ge K 12776063961 with hA | hA
  · -- `10946 ≤ K < 1.28·10^10`: `9809721694/6189245291 < log₂ 3 < 10439860591/6586818670`
    have hΛ := farey_measure (p := 10439860591) (q := 6586818670) (p' := 9809721694)
      (q' := 6189245291) (P := 217976794617) (Q := 137528045312) (by norm_num)
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (by norm_num) (by norm_num) (by omega) (by norm_num; omega) h32
    have := seg (peak_of_gap (l := 45) (B := 12776063961) hK1 hx hodd hstep hh hhp he
      (by norm_num) hΛ hA.le (by norm_num))
    have hc : (45 + 1) * 12 * 213 ^ (45 + 1) < 10946 * 200 ^ (45 + 1) := by norm_num
    have := Nat.mul_le_mul_right (200 ^ (45 + 1)) hK
    omega
  rcases lt_or_ge K 2141144567052324469553552207728734154912556048119 with hB | hB
  · -- `1.28·10^10 ≤ K < 2.1·10^48`: a Farey pair of denominators `≈ 10^48`
    have hΛ := farey_measure (p := 936021361635908802301548714003935992446832785637)
      (q := 590563727034563984957508038059757509394880543411)
      (p' := 2457612485764860659689096693368334799470374920545)
      (q' := 1550580840017760484596044169668976645517675504708)
      (P := 45173046105403400676705289194633962382913581355447)
      (Q := 28501018847354252707686303092101337128713039628155) (by norm_num)
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (by norm_num) (by norm_num) (by omega) (by norm_num; omega) h32
    have := seg (peak_of_gap (l := 203) (B := 2141144567052324469553552207728734154912556048119)
      hK1 hx hodd hstep hh hhp he (by norm_num) hΛ hB.le (by norm_num))
    have hc : (203 + 1) * 12 * 213 ^ (203 + 1) < 12776063961 * 200 ^ (203 + 1) := by norm_num
    have := Nat.mul_le_mul_right (200 ^ (203 + 1)) hA
    omega
  · -- `K ≥ 2.1·10^48 > 3^101`: Erichou's measure `μ = 13.6`
    have hm1 : 3 ^ Nat.log 3 K ≤ K := Nat.pow_log_le_self 3 (by omega)
    have hm0 : 101 ≤ Nat.log 3 K := Nat.le_log_of_pow_le (by norm_num) (le_trans (by norm_num) hB)
    have := seg (erichou_peak (w := 2) hK1 (by norm_num) hx hodd hstep hh hhp he)
    have hc := tail_gen (A := 12) (gn := 213) (gd := 200) (w := 2) (m0 := 101) (by norm_num)
      (by decide +kernel) (by norm_num) (by norm_num) _ hm0
    have := Nat.mul_le_mul_right (200 ^ (ltw 2 (Nat.log 3 K) + 1)) hm1
    omega

/-! ## Row `(L, r) = (4, 70)` -/

/-- **Theorem F, row `(L, r) = (4, 70)`.** A `K`-periodic `3x+1` cycle of odd states with four
levels `h < 4` changing at times at least `70` apart, cyclically, has `K < 10946`. -/
theorem no_spaced_cycle_4_70 {K S : ℕ} (hK : 10946 ≤ K) {x e h : ℕ → ℕ}
    (hx : ∀ i, x (i + K) = x i) (hodd : ∀ i, x i % 2 = 1)
    (hinj : ∀ i j, x i = x j → i % K = j % K)
    (hstep : ∀ i, 2 ^ (e i) * x (i + 1) = 3 * x i + 1) (hh : ∀ i, h i < 4)
    (hhp : ∀ i, h (i + K) = h i)
    (he : ∀ i, e i + h (i + 1) = ((i + 1) * S / K - i * S / K) + h i)
    (hsp : Spaced h 70) : False := by
  have hK1 : 1 ≤ K := by omega
  have h32 := TwoLevelUncond.three_lt_two (by omega) hx hodd hstep hhp he
  have hb : ∀ n < 70 + 1, 1 ≤ n → (4 + (n - 1) * (4 * (4 - 1))) * 50 ^ n ≤ 73 * 53 ^ n := by
    decide +kernel
  have hg : 50 * 53 ^ (70 - 1) + (4 - 1) * 50 ^ 70 ≤ 53 ^ 70 := by norm_num
  have seg := fun {l : ℕ} (hl : ∀ i, x i < 3 ^ l) =>
    seg_row (by norm_num) hb hg hK1 hinj hstep hh he hsp hl
  rcases lt_or_ge K 190537 with hA | hA
  · -- `10946 ≤ K < 190537`: `176251/111202 < log₂ 3 < 125743/79335`
    have hΛ := farey_measure (p := 125743) (q := 79335) (p' := 176251) (q' := 111202)
      (P := 301994) (Q := 190537) (by norm_num)
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (by norm_num) (by norm_num) (by omega) (by norm_num; omega) h32
    have := seg (peak_of_gap (l := 24) (B := 190537) hK1 hx hodd hstep hh hhp he
      (by norm_num) hΛ hA.le (by norm_num))
    have hc : (24 + 1) * 73 * 53 ^ (24 + 1) < 10946 * 50 ^ (24 + 1) := by norm_num
    have := Nat.mul_le_mul_right (50 ^ (24 + 1)) hK
    omega
  rcases lt_or_ge K 64021008208555 with hB | hB
  · -- `190537 ≤ K < 6.4·10^13`
    have hΛ := farey_measure (p := 18340740190704) (q := 11571718688839) (p' := 83130157078217)
      (q' := 52449289519716) (P := 683381996816440) (Q := 431166034846567) (by norm_num)
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (by norm_num) (by norm_num) (by omega) (by norm_num; omega) h32
    have := seg (peak_of_gap (l := 60) (B := 64021008208555) hK1 hx hodd hstep hh hhp he
      (by norm_num) hΛ hB.le (by norm_num))
    have hc : (60 + 1) * 73 * 53 ^ (60 + 1) < 190537 * 50 ^ (60 + 1) := by norm_num
    have := Nat.mul_le_mul_right (50 ^ (60 + 1)) hA
    omega
  rcases lt_or_ge K 7797285910967231555816016771572875912 with hC | hC
  · -- `6.4·10^13 ≤ K < 7.8·10^36`
    have hΛ := farey_measure (p := 1522076097743333607781100045449522888)
      (q := 960323097266207036440783078900790949)
      (p' := 10836329678541128070260110436700978507)
      (q' := 6836962813701024519375233692672084963)
      (P := 12358405776284461678041210482150501395)
      (Q := 7797285910967231555816016771572875912) (by norm_num)
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (pow_lt_pow_of_wcheck (w := 400) (f := 170) (by decide +kernel))
      (by norm_num) (by norm_num) (by omega) (by norm_num; omega) h32
    have := seg (peak_of_gap (l := 157) (B := 7797285910967231555816016771572875912)
      hK1 hx hodd hstep hh hhp he (by norm_num) hΛ hC.le (by norm_num))
    have hc : (157 + 1) * 73 * 53 ^ (157 + 1) < 64021008208555 * 50 ^ (157 + 1) := by norm_num
    have := Nat.mul_le_mul_right (50 ^ (157 + 1)) hB
    omega
  · -- `K ≥ 7.8·10^36 > 3^77`: Erichou's measure `μ = 13.6`
    have hm1 : 3 ^ Nat.log 3 K ≤ K := Nat.pow_log_le_self 3 (by omega)
    have hm0 : 77 ≤ Nat.log 3 K := Nat.le_log_of_pow_le (by norm_num) (le_trans (by norm_num) hC)
    have := seg (erichou_peak (w := 3) hK1 (by norm_num) hx hodd hstep hh hhp he)
    have hc := tail_gen (A := 73) (gn := 53) (gd := 50) (w := 3) (m0 := 77) (by norm_num)
      (by decide +kernel) (by norm_num) (by norm_num) _ hm0
    have := Nat.mul_le_mul_right (50 ^ (ltw 3 (Nat.log 3 K) + 1)) hm1
    omega

end CollatzConjecture.SpacedLevelCycles
