import Mathlib.Tactic

/-!
# Fixed-odd inverse count recurrence and protected multiplicity rule

Formalization of the recurrence in findings note n-016c885c75 by kelvinleung
("Ray 29 arithmetic and protected multiplicity"), for the shortcut step
`step` (the ledger `shortcutStep`: halve even numbers, send odd `x` to
`(3x + 1) / 2`) and the odd-step counter `odds` (identified in the ledger
with `K24Delta.odds` / `shortcutOddCount`).

A *ternary unit* is a positive integer not divisible by 3.  `F d k y` counts
ternary-unit `d`-step preimages of `y` with exactly `k` odd steps, defined by
the note's last-step recurrence:

* `F 0 0 y = 1` on units, `0` outside the allowed index range;
* `F (d+1) k y = F d k (2y) + F d (k-1) ((2y-1)/3)` at a unit `y`, where the
  second term is present only when `k > 0` and `2y ≡ 1 (mod 3)`, and
  `F d k y = 0` when `3 ∣ y`.

Proved here, with standard axioms only:

* `card_P_eq_F`: `F d k y` equals the cardinality of the actual preimage
  finset `P d k y`.
* `F_mod_3pow`: for `y > 2`, `F d k y` depends only on `y mod 3^(k+1)`.
* `multiplicity`: taking the finite minimum `F 33 12 · ≥ 114` on units
  `y > 2` as an explicit hypothesis (the goal permits leaving it as an
  explicit input; its depth-42 style certificate is the computation in
  n-016c885c75, where the minimum is exactly 114 at residue 459106),
  there are at least `114^b` distinct unit preimages at clock `33b`,
  with endpoints at most `2^(14b) * y` and all intermediate states at
  most `2^(14b+21) * y`.

The count `F` itself is *not* evaluated at `(33, 12)` here: that finite
minimum is the explicit hypothesis `hmin` of `multiplicity`.
-/

namespace CollatzConjecture.FixedOddInverseCount

/-- The Collatz shortcut step: halve even numbers, send odd `x` to `(3x+1)/2`. -/
def step (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Number of odd values among `x, step x, …, step^[d-1] x`. -/
def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, x => (if x % 2 = 1 then 1 else 0) + odds d (step x)

/-- Ternary unit: positive and not divisible by 3. -/
def unit3 (x : ℕ) : Prop := 0 < x ∧ x % 3 ≠ 0

/-- Fixed-odd inverse counts, by the last-step recurrence of n-016c885c75. -/
def F : ℕ → ℕ → ℕ → ℕ
  | 0, k, y => if k = 0 ∧ 0 < y ∧ y % 3 ≠ 0 then 1 else 0
  | d + 1, k, y =>
    if y % 3 = 0 then 0
    else F d k (2 * y) + (if 0 < k ∧ (2 * y) % 3 = 1 then F d (k - 1) ((2 * y - 1) / 3) else 0)

/-- Actual preimages: ternary units `x ≤ 2^d * y` with `step^[d] x = y`
and exactly `k` odd steps. The range bound is exhaustive by `le_two_pow_mul_iterate`. -/
def P (d k y : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ d * y + 1)).filter
    (fun x => 0 < x ∧ x % 3 ≠ 0 ∧ (step^[d]) x = y ∧ odds d x = k)

lemma step_pos {x : ℕ} (hx : 0 < x) : 0 < step x := by
  unfold step
  split <;> omega

lemma step_even {x : ℕ} (hx : x % 2 = 0) : step x = x / 2 := by
  simp [step, hx]

lemma step_odd {x : ℕ} (hx : x % 2 = 1) : step x = (3 * x + 1) / 2 := by
  have h : ¬ x % 2 = 0 := by omega
  simp [step, h]

lemma unit3_step {x : ℕ} (hx : unit3 x) : unit3 (step x) := by
  obtain ⟨hx0, hx3⟩ := hx
  rcases Nat.even_or_odd x with he | ho
  · have h2 : x % 2 = 0 := Nat.even_iff.mp he
    rw [step_even h2]
    constructor <;> omega
  · have h2 : x % 2 = 1 := Nat.odd_iff.mp ho
    rw [step_odd h2]
    have h3 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
    constructor <;> omega

lemma unit3_iterate {x : ℕ} (hx : unit3 x) (d : ℕ) : unit3 ((step^[d]) x) := by
  induction d generalizing x with
  | zero => simpa using hx
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    exact ih (unit3_step hx)

lemma step_le {x : ℕ} (hx : 0 < x) : step x ≤ 2 * x ∧ x ≤ 2 * step x := by
  unfold step
  split
  · constructor <;> omega
  · have h : x % 2 ≠ 0 := ‹_›
    have h2 : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
    constructor <;> omega

lemma le_two_pow_mul_iterate (d : ℕ) (x : ℕ) : x ≤ 2 ^ d * (step^[d]) x := by
  induction d generalizing x with
  | zero => simp
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    have h1 := ih (step x)
    have h2 : x ≤ 2 * step x := by
      by_cases hx : x = 0
      · simp [hx]
      · exact (step_le (Nat.pos_of_ne_zero hx)).2
    calc x ≤ 2 * step x := h2
      _ ≤ 2 * (2 ^ d * (step^[d]) (step x)) := Nat.mul_le_mul_left 2 h1
      _ = 2 ^ (d + 1) * (step^[d]) (step x) := by ring

/-- Segment inequality: along any `d` steps with `o` odd steps,
`3^o * x ≤ 2^d * (endpoint)`. -/
lemma pow_odds_mul_le (d : ℕ) (x : ℕ) : 3 ^ (odds d x) * x ≤ 2 ^ d * (step^[d]) x := by
  induction d generalizing x with
  | zero => simp [odds]
  | succ d ih =>
    have hih := ih (step x)
    by_cases hev : x % 2 = 0
    · set s := step x with hs_def
      have hsx : x = 2 * s := by rw [hs_def, step_even hev]; omega
      have hodd : odds (d + 1) x = odds d s := by
        simp only [odds]
        rw [if_neg (by omega : ¬ x % 2 = 1), ← hs_def, zero_add]
      rw [Function.iterate_succ_apply, ← hs_def, hodd, pow_succ]
      calc 3 ^ odds d s * x = 2 * (3 ^ odds d s * s) := by rw [hsx]; ring
        _ ≤ 2 * (2 ^ d * (step^[d]) s) := Nat.mul_le_mul_left 2 hih
        _ = 2 ^ d * 2 * (step^[d]) s := by ring
    · have hod : x % 2 = 1 := by omega
      have hstep : step x = (3 * x + 1) / 2 := step_odd hod
      have hodd : odds (d + 1) x = odds d (step x) + 1 := by
        simp only [odds]
        rw [if_pos hod]
        omega
      have h2 : 2 * step x = 3 * x + 1 := by rw [hstep]; omega
      rw [Function.iterate_succ_apply, hodd]
      calc 3 ^ (odds d (step x) + 1) * x = 3 ^ odds d (step x) * (3 * x) := by ring
        _ ≤ 3 ^ odds d (step x) * (3 * x + 1) := by
            apply Nat.mul_le_mul_left; omega
        _ = 2 * (3 ^ odds d (step x) * step x) := by rw [← h2]; ring
        _ ≤ 2 * (2 ^ d * (step^[d]) (step x)) := Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (d + 1) * (step^[d]) (step x) := by ring

lemma odds_add (d₁ d₂ : ℕ) (x : ℕ) :
    odds (d₁ + d₂) x = odds d₁ x + odds d₂ ((step^[d₁]) x) := by
  induction d₁ generalizing x with
  | zero => simp [odds]
  | succ d₁ ih =>
    have e1 : d₁ + 1 + d₂ = (d₁ + d₂) + 1 := by omega
    have e2 : (step^[d₁ + 1]) x = (step^[d₁]) (step x) := by
      rw [Function.iterate_succ_apply]
    rw [e1, e2]
    simp only [odds]
    rw [ih]
    omega

lemma odds_le (d : ℕ) (x : ℕ) : odds d x ≤ d := by
  induction d generalizing x with
  | zero => simp [odds]
  | succ d ih =>
    simp only [odds]
    have := ih (step x)
    split <;> omega

lemma F_eq_zero_of_mod3 {d k y : ℕ} (h : y % 3 = 0) : F d k y = 0 := by
  cases d with
  | zero => simp [F, h]
  | succ d => simp [F, h]

lemma mem_P {d k y x : ℕ} :
    x ∈ P d k y ↔ x < 2 ^ d * y + 1 ∧ 0 < x ∧ x % 3 ≠ 0 ∧ (step^[d]) x = y ∧ odds d x = k := by
  simp [P]

lemma iterate_one_two (d : ℕ) {z : ℕ} (hz : z = 1 ∨ z = 2) :
    (step^[d]) z = 1 ∨ (step^[d]) z = 2 := by
  induction d generalizing z with
  | zero => simpa using hz
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    rcases ih hz with h | h <;> rw [h]
    · exact Or.inr (by decide)
    · exact Or.inl (by decide)

/-- A unit preimage of a target `y > 2` is itself `> 2`. -/
lemma gt_two_of_preimage {d x y : ℕ} (hx : unit3 x) (h2y : 2 < y)
    (h : (step^[d]) x = y) : 2 < x := by
  obtain ⟨hx0, hx3⟩ := hx
  by_contra hlt
  push_neg at hlt
  have hx12 : x = 1 ∨ x = 2 := by omega
  rcases iterate_one_two d hx12 with h1 | h1 <;> omega

lemma card_P_eq_F : ∀ d k y : ℕ, (P d k y).card = F d k y := by
  intro d
  induction d with
  | zero =>
    intro k y
    by_cases hk : k = 0 ∧ 0 < y ∧ y % 3 ≠ 0
    · obtain ⟨hk0, hy0, hy3⟩ := hk
      have hP : P 0 k y = {y} := by
        apply Finset.ext
        intro x
        constructor
        · intro hx
          rw [mem_P] at hx
          have : x = y := by simpa using hx.2.2.2.1
          simp [this]
        · intro hx
          have hxy : x = y := by simpa using hx
          subst hxy
          rw [mem_P]
          refine ⟨by simp, hy0, hy3, rfl, by simp [odds, hk0]⟩
      rw [hP, Finset.card_singleton]
      simp [F, hk0, hy0, hy3]
    · have hP : P 0 k y = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        rw [mem_P] at hx
        apply hk
        have hxy : x = y := by simpa using hx.2.2.2.1
        refine ⟨by have h := hx.2.2.2.2; simp only [odds] at h; omega, hxy ▸ hx.2.1, hxy ▸ hx.2.2.1⟩
      rw [hP, Finset.card_empty]
      simp [F, hk]
  | succ d ih =>
    intro k y
    by_cases h3 : y % 3 = 0
    · rw [F_eq_zero_of_mod3 h3]
      have hP : P (d + 1) k y = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x hx
        rw [mem_P] at hx
        have hu := unit3_iterate ⟨hx.2.1, hx.2.2.1⟩ (d + 1)
        rw [hx.2.2.2.1] at hu
        exact hu.2 h3
      rw [hP, Finset.card_empty]
    · have hy0 : 0 < y := by omega
      have hpowrel : (2 : ℕ) ^ (d + 1) * y = 2 ^ d * (2 * y) := by rw [pow_succ]; ring
      by_cases hb : 0 < k ∧ (2 * y) % 3 = 1
      · have hdecomp : P (d + 1) k y =
            P d k (2 * y) ∪ P d (k - 1) ((2 * y - 1) / 3) := by
          apply Finset.ext
          intro x
          rw [mem_P, Finset.mem_union, mem_P, mem_P]
          have hodd1 : odds (d + 1) x = odds d x + odds 1 ((step^[d]) x) := by
            have h := odds_add d 1 x
            simpa using h
          have hstep1 : (step^[d + 1]) x = step ((step^[d]) x) := by
            rw [Function.iterate_succ_apply']
          have hbound : x ≤ 2 ^ d * (step^[d]) x := le_two_pow_mul_iterate d x
          constructor
          · rintro ⟨hrange, hx0, hx3, hhit, hodd⟩
            have hu : unit3 ((step^[d]) x) := unit3_iterate ⟨hx0, hx3⟩ d
            by_cases hev : ((step^[d]) x) % 2 = 0
            · left
              have hw : (step^[d]) x = 2 * y := by
                have hs : step ((step^[d]) x) = y := by rw [← hstep1]; exact hhit
                rw [step_even hev] at hs
                omega
              have ho1 : odds 1 ((step^[d]) x) = 0 := by simp [odds, hev]
              refine ⟨by omega, hx0, hx3, hw, by omega⟩
            · right
              have hod : ((step^[d]) x) % 2 = 1 := by omega
              have hs : step ((step^[d]) x) = y := by rw [← hstep1]; exact hhit
              rw [step_odd hod] at hs
              have h3w : 3 * (step^[d]) x + 1 = 2 * y := by omega
              have hw : (step^[d]) x = (2 * y - 1) / 3 := by omega
              have ho1 : odds 1 ((step^[d]) x) = 1 := by simp [odds, hod]
              have hk0 : 0 < k := by omega
              rw [hw] at hbound
              refine ⟨by omega, hx0, hx3, hw, by omega⟩
          · rintro (⟨hrange, hx0, hx3, hhit, hodd⟩ | ⟨hrange, hx0, hx3, hhit, hodd⟩)
            · have hs2 : step (2 * y) = y := by
                rw [step_even (by omega)]; omega
              have ho1 : odds 1 (2 * y) = 0 := by simp [odds]
              rw [hhit] at hodd1
              refine ⟨by omega, hx0, hx3, ?_, by omega⟩
              rw [hstep1, hhit]; exact hs2
            · have hz2 : ((2 * y - 1) / 3) % 2 = 1 := by omega
              have hs2 : step ((2 * y - 1) / 3) = y := by
                rw [step_odd hz2]; omega
              have ho1 : odds 1 ((2 * y - 1) / 3) = 1 := by simp [odds, hz2]
              have hk0 : 0 < k := hb.1
              rw [hhit] at hodd1
              have hzle : (2 * y - 1) / 3 ≤ 2 * y := by omega
              have hmono : 2 ^ d * ((2 * y - 1) / 3) ≤ 2 ^ d * (2 * y) :=
                Nat.mul_le_mul_left _ hzle
              refine ⟨by omega, hx0, hx3, ?_, by omega⟩
              rw [hstep1, hhit]; exact hs2
        have hdisj : Disjoint (P d k (2 * y)) (P d (k - 1) ((2 * y - 1) / 3)) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rw [mem_P] at hx1 hx2
          have h1 := hx1.2.2.2.1
          have h2 := hx2.2.2.1
          omega
        rw [hdecomp, Finset.card_union_of_disjoint hdisj, ih, ih]
        simp [F, h3, hb]
      · have hdecomp : P (d + 1) k y = P d k (2 * y) := by
          apply Finset.ext
          intro x
          rw [mem_P, mem_P]
          have hodd1 : odds (d + 1) x = odds d x + odds 1 ((step^[d]) x) := by
            have h := odds_add d 1 x
            simpa using h
          have hstep1 : (step^[d + 1]) x = step ((step^[d]) x) := by
            rw [Function.iterate_succ_apply']
          constructor
          · rintro ⟨hrange, hx0, hx3, hhit, hodd⟩
            have hu : unit3 ((step^[d]) x) := unit3_iterate ⟨hx0, hx3⟩ d
            by_cases hev : ((step^[d]) x) % 2 = 0
            · have hw : (step^[d]) x = 2 * y := by
                have hs : step ((step^[d]) x) = y := by rw [← hstep1]; exact hhit
                rw [step_even hev] at hs
                omega
              have ho1 : odds 1 ((step^[d]) x) = 0 := by simp [odds, hev]
              refine ⟨by omega, hx0, hx3, hw, by omega⟩
            · exfalso
              have hod : ((step^[d]) x) % 2 = 1 := by omega
              have hs : step ((step^[d]) x) = y := by rw [← hstep1]; exact hhit
              rw [step_odd hod] at hs
              have h3w : 3 * (step^[d]) x + 1 = 2 * y := by omega
              have hmod : (2 * y) % 3 = 1 := by omega
              have hk0 : odds d x + 1 = k := by
                have ho1 : odds 1 ((step^[d]) x) = 1 := by simp [odds, hod]
                omega
              exact hb ⟨by omega, hmod⟩
          · rintro ⟨hrange, hx0, hx3, hhit, hodd⟩
            have hs2 : step (2 * y) = y := by
              rw [step_even (by omega)]; omega
            have ho1 : odds 1 (2 * y) = 0 := by simp [odds]
            rw [hhit] at hodd1
            refine ⟨by omega, hx0, hx3, ?_, by omega⟩
            rw [hstep1, hhit]; exact hs2
        rw [hdecomp, ih]
        simp [F, h3, hb]

/-- `F d k y` depends only on `y mod 3^(k+1)` for units `y > 2`. -/
lemma F_mod : ∀ d k y y' : ℕ, 2 < y → 2 < y' → y % 3 ≠ 0 → y' % 3 ≠ 0 →
    y % 3 ^ (k + 1) = y' % 3 ^ (k + 1) → F d k y = F d k y' := by
  intro d
  induction d with
  | zero =>
    intro k y y' hy hy' h3 h3' _
    by_cases hk : k = 0 <;>
      simp [F, hk, h3, h3', show (0 : ℕ) < y by omega, show (0 : ℕ) < y' by omega]
  | succ d ih =>
    intro k y y' hy hy' h3 h3' hmod
    have hmod3 : (2 * y) % 3 ^ (k + 1) = (2 * y') % 3 ^ (k + 1) := by
      rw [Nat.mul_mod, hmod, ← Nat.mul_mod]
    have e3 : (3 : ℕ) ∣ 3 ^ (k + 1) := dvd_pow_self 3 (by omega)
    have h2mod3 : (2 * y) % 3 = (2 * y') % 3 := by
      calc (2 * y) % 3 = ((2 * y) % 3 ^ (k + 1)) % 3 := (Nat.mod_mod_of_dvd _ e3).symm
        _ = ((2 * y') % 3 ^ (k + 1)) % 3 := by rw [hmod3]
        _ = (2 * y') % 3 := Nat.mod_mod_of_dvd _ e3
    have h2y3 : (2 * y) % 3 ≠ 0 := by omega
    have h2y'3 : (2 * y') % 3 ≠ 0 := by omega
    have hfirst : F d k (2 * y) = F d k (2 * y') :=
      ih k (2 * y) (2 * y') (by omega) (by omega) h2y3 h2y'3 hmod3
    have eF : F (d + 1) k y = F d k (2 * y) +
        (if 0 < k ∧ (2 * y) % 3 = 1 then F d (k - 1) ((2 * y - 1) / 3) else 0) := by
      simp [F, h3]
    have eF' : F (d + 1) k y' = F d k (2 * y') +
        (if 0 < k ∧ (2 * y') % 3 = 1 then F d (k - 1) ((2 * y' - 1) / 3) else 0) := by
      simp [F, h3']
    rw [eF, eF', hfirst]
    by_cases hb : 0 < k ∧ (2 * y) % 3 = 1
    · have hb' : 0 < k ∧ (2 * y') % 3 = 1 := ⟨hb.1, by omega⟩
      rw [if_pos hb, if_pos hb']
      have key : ∀ a t : ℕ, 3 * a + 1 = 2 * t → (2 * t) % 3 ^ (k + 1) = 3 * (a % 3 ^ k) + 1 := by
        intro a t hat
        have ha : a = 3 ^ k * (a / 3 ^ k) + a % 3 ^ k := (Nat.div_add_mod a (3 ^ k)).symm
        have hp : (3 : ℕ) ^ (k + 1) = 3 * 3 ^ k := pow_succ' 3 k
        have hdecomp : 3 * a + 1 = 3 ^ (k + 1) * (a / 3 ^ k) + (3 * (a % 3 ^ k) + 1) := by
          nth_rewrite 1 [ha]
          rw [hp]; ring
        have hlt : 3 * (a % 3 ^ k) + 1 < 3 ^ (k + 1) := by
          have h1 : a % 3 ^ k < 3 ^ k := Nat.mod_lt _ (by positivity)
          omega
        calc (2 * t) % 3 ^ (k + 1) = (3 * a + 1) % 3 ^ (k + 1) := by rw [hat]
          _ = (3 * (a % 3 ^ k) + 1) % 3 ^ (k + 1) := by
              rw [hdecomp, add_comm, Nat.add_mul_mod_self_left]
          _ = 3 * (a % 3 ^ k) + 1 := Nat.mod_eq_of_lt hlt
      have ha3 : 3 * ((2 * y - 1) / 3) + 1 = 2 * y := by omega
      have ha'3 : 3 * ((2 * y' - 1) / 3) + 1 = 2 * y' := by omega
      have hmoda : ((2 * y - 1) / 3) % 3 ^ k = ((2 * y' - 1) / 3) % 3 ^ k := by
        have e1 := key _ _ ha3
        have e2 := key _ _ ha'3
        omega
      have hmod3' : ((2 * y - 1) / 3) % 3 = ((2 * y' - 1) / 3) % 3 := by
        have e3k : (3 : ℕ) ∣ 3 ^ k := dvd_pow_self 3 (by omega)
        calc ((2 * y - 1) / 3) % 3 = (((2 * y - 1) / 3) % 3 ^ k) % 3 :=
              (Nat.mod_mod_of_dvd _ e3k).symm
          _ = (((2 * y' - 1) / 3) % 3 ^ k) % 3 := by rw [hmoda]
          _ = ((2 * y' - 1) / 3) % 3 := Nat.mod_mod_of_dvd _ e3k
      by_cases ha0 : ((2 * y - 1) / 3) % 3 = 0
      · have ha'0 : ((2 * y' - 1) / 3) % 3 = 0 := by omega
        rw [F_eq_zero_of_mod3 ha0, F_eq_zero_of_mod3 ha'0]
      · have ha'0 : ((2 * y' - 1) / 3) % 3 ≠ 0 := by omega
        have h2y : ((2 * y - 1) / 3) % 3 ^ ((k - 1) + 1) = ((2 * y' - 1) / 3) % 3 ^ ((k - 1) + 1) := by
          have e : (k - 1) + 1 = k := by omega
          rw [e]; exact hmoda
        have hsecond := ih (k - 1) ((2 * y - 1) / 3) ((2 * y' - 1) / 3) (by omega) (by omega)
          ha0 ha'0 h2y
        rw [hsecond]
    · have hb' : ¬ (0 < k ∧ (2 * y') % 3 = 1) := by
        rintro ⟨hk1, h2⟩
        exact hb ⟨hk1, by omega⟩
      rw [if_neg hb, if_neg hb']

/-- One protected block: a 33-step, 12-odd preimage is at most `2^14 * y`,
since `3^12 * x ≤ 2^33 * y` and `2^19 ≤ 3^12`. -/
lemma endpoint_block {x y : ℕ} (hhit : (step^[33]) x = y) (hodd : odds 33 x = 12) :
    x ≤ 2 ^ 14 * y := by
  have h := pow_odds_mul_le 33 x
  rw [hodd, hhit] at h
  have hpow : (2 : ℕ) ^ 33 ≤ 2 ^ 14 * 3 ^ 12 := by
    have e : (2 : ℕ) ^ 33 = 2 ^ 14 * 2 ^ 19 := by rw [← pow_add]
    rw [e]
    apply Nat.mul_le_mul_left
    norm_num
  have h2 : 3 ^ 12 * x ≤ 3 ^ 12 * (2 ^ 14 * y) := by
    calc 3 ^ 12 * x ≤ 2 ^ 33 * y := h
      _ ≤ (2 ^ 14 * 3 ^ 12) * y := Nat.mul_le_mul_right y hpow
      _ = 3 ^ 12 * (2 ^ 14 * y) := by ring
  exact Nat.le_of_mul_le_mul_left h2 (by positivity)

/-- One protected block: intermediate states are at most `2^21 * y`
(the reversed block has only 21 even steps). -/
lemma intermediate_block {x y : ℕ} (hhit : (step^[33]) x = y) (hodd : odds 33 x = 12)
    {i : ℕ} (hi : i ≤ 33) : (step^[i]) x ≤ 2 ^ 21 * y := by
  have hs : i + (33 - i) = 33 := by omega
  have hodd_add := odds_add i (33 - i) x
  rw [hs, hodd] at hodd_add
  have hle := odds_le i x
  have hseg := pow_odds_mul_le (33 - i) ((step^[i]) x)
  have hseg2 : (step^[33 - i]) ((step^[i]) x) = y := by
    rw [← Function.iterate_add_apply, show 33 - i + i = 33 from by omega]
    exact hhit
  rw [hseg2] at hseg
  by_cases hs21 : 33 - i ≤ 21
  · calc (step^[i]) x ≤ 3 ^ (odds (33 - i) ((step^[i]) x)) * (step^[i]) x :=
          Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 2 ^ (33 - i) * y := hseg
      _ ≤ 2 ^ 21 * y := Nat.mul_le_mul_right y (Nat.pow_le_pow_right (by norm_num) hs21)
  · have ho : 33 - i - 21 ≤ odds (33 - i) ((step^[i]) x) := by omega
    have hpow1 : (2 : ℕ) ^ (33 - i - 21) ≤ 3 ^ (odds (33 - i) ((step^[i]) x)) :=
      calc (2 : ℕ) ^ (33 - i - 21) ≤ 2 ^ (odds (33 - i) ((step^[i]) x)) :=
            Nat.pow_le_pow_right (by norm_num) ho
        _ ≤ 3 ^ (odds (33 - i) ((step^[i]) x)) := Nat.pow_le_pow_left (by norm_num) _
    have h3 : (2 : ℕ) ^ (33 - i - 21) * (step^[i]) x ≤ 2 ^ (33 - i) * y :=
      le_trans (Nat.mul_le_mul_right _ hpow1) hseg
    have hsplit : (2 : ℕ) ^ (33 - i) = 2 ^ (33 - i - 21) * 2 ^ 21 := by
      rw [← pow_add, show 33 - i - 21 + 21 = 33 - i from by omega]
    rw [hsplit, mul_assoc] at h3
    exact Nat.le_of_mul_le_mul_left h3 (by positivity)

/-- Protected multiplicity: from the explicit finite minimum
`F 33 12 · ≥ 114` on units `> 2`, at least `114^b` distinct unit
preimages at clock `33b`, endpoints at most `2^(14b) * y`, all
intermediate states at most `2^(14b+21) * y`. -/
lemma multiplicity (hmin : ∀ z : ℕ, unit3 z → 2 < z → 114 ≤ F 33 12 z) :
    ∀ b y : ℕ, unit3 y → 2 < y → ∃ S : Finset ℕ, S ⊆ P (33 * b) (12 * b) y ∧
      114 ^ b ≤ S.card ∧
      ∀ x ∈ S, x ≤ 2 ^ (14 * b) * y ∧ ∀ i ≤ 33 * b, (step^[i]) x ≤ 2 ^ (14 * b + 21) * y := by
  intro b
  induction b with
  | zero =>
    intro y hy hy2
    refine ⟨{y}, ?_, by simp, ?_⟩
    · intro x hx
      have hxy : x = y := by simpa using hx
      subst hxy
      rw [mem_P]
      exact ⟨by simp, hy.1, hy.2, rfl, by simp [odds]⟩
    · intro x hx
      have hxy : x = y := by simpa using hx
      rw [hxy]
      constructor
      · simp
      · intro i hi
        have hi0 : i = 0 := by omega
        subst hi0
        show y ≤ 2 ^ 21 * y
        calc y = 1 * y := (one_mul y).symm
          _ ≤ 2 ^ 21 * y := Nat.mul_le_mul_right y (by norm_num)
  | succ b ih =>
    intro y hy hy2
    have hTcard : 114 ≤ (P 33 12 y).card := by
      rw [card_P_eq_F]; exact hmin y hy hy2
    have hzprops : ∀ z ∈ P 33 12 y, unit3 z ∧ 2 < z ∧ (step^[33]) z = y ∧ odds 33 z = 12 := by
      intro z hz
      rw [mem_P] at hz
      exact ⟨⟨hz.2.1, hz.2.2.1⟩,
        gt_two_of_preimage ⟨hz.2.1, hz.2.2.1⟩ hy2 hz.2.2.2.1, hz.2.2.2.1, hz.2.2.2.2⟩
    have hex' : ∀ z : ℕ, ∃ S : Finset ℕ, 2 < z → unit3 z →
        S ⊆ P (33 * b) (12 * b) z ∧ 114 ^ b ≤ S.card ∧
        ∀ x ∈ S, x ≤ 2 ^ (14 * b) * z ∧ ∀ i ≤ 33 * b, (step^[i]) x ≤ 2 ^ (14 * b + 21) * z := by
      intro z
      by_cases hz2 : 2 < z
      · by_cases hzu : unit3 z
        · obtain ⟨S, h1, h2, h3⟩ := ih z hzu hz2
          exact ⟨S, fun _ _ => ⟨h1, h2, h3⟩⟩
        · exact ⟨∅, fun _ h => absurd h hzu⟩
      · exact ⟨∅, fun h => absurd h hz2⟩
    choose S hS using hex'
    refine ⟨(P 33 12 y).biUnion S, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨z, hzT, hxS⟩ := hx
      obtain ⟨hzu, hz2, hzhit, hzodd⟩ := hzprops z hzT
      have hxP := (hS z hz2 hzu).1 hxS
      rw [mem_P] at hxP
      have hzle : z ≤ 2 ^ 14 * y := endpoint_block hzhit hzodd
      rw [mem_P]
      refine ⟨?_, hxP.2.1, hxP.2.2.1, ?_, ?_⟩
      · have e33 : 33 * (b + 1) = 33 * b + 33 := by ring
        rw [e33, pow_add]
        have step1 : x ≤ 2 ^ (33 * b) * z := by omega
        have step2 : 2 ^ (33 * b) * z ≤ 2 ^ (33 * b) * (2 ^ 14 * y) :=
          Nat.mul_le_mul_left _ hzle
        have step3 : 2 ^ (33 * b) * (2 ^ 14 * y) ≤ (2 ^ (33 * b) * 2 ^ 33) * y := by
          rw [← mul_assoc]
          exact Nat.mul_le_mul_right y
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
        omega
      · have e33 : 33 * (b + 1) = 33 + 33 * b := by ring
        rw [e33, Function.iterate_add_apply, hxP.2.2.2.1]
        exact hzhit
      · have e33 : 33 * (b + 1) = 33 * b + 33 := by ring
        rw [e33, odds_add, hxP.2.2.2.2, hxP.2.2.2.1, hzodd]
        ring
    · have hdisj : ∀ z ∈ P 33 12 y, ∀ z' ∈ P 33 12 y, z ≠ z' → Disjoint (S z) (S z') := by
        intro z hz z' hz' hne
        rw [Finset.disjoint_left]
        intro x hxz hxz'
        obtain ⟨hzu, hz2, -, -⟩ := hzprops z hz
        obtain ⟨hzu', hz'2, -, -⟩ := hzprops z' hz'
        have h1 := (mem_P.mp ((hS z hz2 hzu).1 hxz)).2.2.2.1
        have h2 := (mem_P.mp ((hS z' hz'2 hzu').1 hxz')).2.2.2.1
        exact hne (h1.symm.trans h2)
      calc 114 ^ (b + 1) = 114 * 114 ^ b := pow_succ' 114 b
        _ ≤ (P 33 12 y).card * 114 ^ b := Nat.mul_le_mul_right _ hTcard
        _ = ∑ _z ∈ P 33 12 y, 114 ^ b := by simp [Finset.sum_const]
        _ ≤ ∑ z ∈ P 33 12 y, (S z).card := by
            apply Finset.sum_le_sum
            intro z hz
            obtain ⟨hzu, hz2, -, -⟩ := hzprops z hz
            exact (hS z hz2 hzu).2.1
        _ = ((P 33 12 y).biUnion S).card := (Finset.card_biUnion hdisj).symm
    · intro x hx
      rw [Finset.mem_biUnion] at hx
      obtain ⟨z, hzT, hxS⟩ := hx
      obtain ⟨hzu, hz2, hzhit, hzodd⟩ := hzprops z hzT
      have hzle : z ≤ 2 ^ 14 * y := endpoint_block hzhit hzodd
      have hbdd := (hS z hz2 hzu).2.2 x hxS
      have hxhit : (step^[33 * b]) x = z :=
        (mem_P.mp ((hS z hz2 hzu).1 hxS)).2.2.2.1
      constructor
      · have e14 : 14 * (b + 1) = 14 * b + 14 := by ring
        rw [e14, pow_add]
        calc x ≤ 2 ^ (14 * b) * z := hbdd.1
          _ ≤ 2 ^ (14 * b) * (2 ^ 14 * y) := Nat.mul_le_mul_left _ hzle
          _ = 2 ^ (14 * b) * 2 ^ 14 * y := (mul_assoc _ _ _).symm
      · intro i hi
        by_cases hib : i ≤ 33 * b
        · have e14 : 14 * (b + 1) + 21 = 14 * b + 21 + 14 := by ring
          rw [e14, pow_add]
          calc (step^[i]) x ≤ 2 ^ (14 * b + 21) * z := hbdd.2 i hib
            _ ≤ 2 ^ (14 * b + 21) * (2 ^ 14 * y) := Nat.mul_le_mul_left _ hzle
            _ = 2 ^ (14 * b + 21) * 2 ^ 14 * y := (mul_assoc _ _ _).symm
        · have hstep : (step^[i]) x ≤ 2 ^ 21 * y := by
            have e1 : i = (i - 33 * b) + 33 * b := by omega
            rw [e1, Function.iterate_add_apply, hxhit]
            exact intermediate_block hzhit hzodd (by omega)
          refine le_trans hstep (Nat.mul_le_mul_right y ?_)
          apply Nat.pow_le_pow_right (by norm_num)
          omega

/-- The multiplicity conclusion in count form: `114^b ≤ F (33b) (12b) y`. -/
lemma multiplicity_card (hmin : ∀ z : ℕ, unit3 z → 2 < z → 114 ≤ F 33 12 z)
    (b y : ℕ) (hy : unit3 y) (hy2 : 2 < y) : 114 ^ b ≤ F (33 * b) (12 * b) y := by
  obtain ⟨S, hsub, hcard, -⟩ := multiplicity hmin b y hy hy2
  rw [← card_P_eq_F]
  exact le_trans hcard (Finset.card_le_card hsub)

end CollatzConjecture.FixedOddInverseCount
