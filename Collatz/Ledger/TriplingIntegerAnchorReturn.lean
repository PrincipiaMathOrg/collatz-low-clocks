import Collatz.Ledger.TriplingUpperPrefixRun

namespace CollatzConjecture

open Function

/-- Two affine inputs share the same fixed-clock iterate on a full binary class. -/
structure TriplingAnchorMergeProgression (R k e s : ℕ) where
  precision_pos : 0 < e
  residue_lt : s < 2 ^ e
  residue_odd : Odd s
  lowerClock : ℕ
  upperClock : ℕ
  merge : ∀ X, X % 2 ^ e = s →
    shortcutStep^[lowerClock] (R + 2 ^ k * X) = shortcutStep^[upperClock] X

private theorem integerAnchor_oddStep {n : ℕ} (hn : Odd n) : 2 * shortcutStep n = 3 * n + 1 := by
  have := Nat.odd_iff.mp hn
  rw [shortcutStep, ite_eq_right (Nat.not_even_iff_odd.mpr hn)]
  omega

private theorem integerAnchor_oddUpper {p X Y : ℕ} (hp : 0 < p)
    (h : 3 * X + 1 = 2 ^ p * Y) : Odd X := by
  have hz : (3 * X + 1) % 2 = 0 := by
    rw [h]
    exact Nat.mod_eq_zero_of_dvd ((Nat.pow_dvd_pow 2 hp).trans (dvd_mul_right _ _))
  exact Nat.odd_iff.mpr (by omega)

private theorem integerAnchor_upperIterate {p X Y : ℕ} (hp : 0 < p)
    (h : 3 * X + 1 = 2 ^ p * Y) : shortcutStep^[p] X = Y := by
  cases p with
  | zero => omega
  | succ l =>
    have hs := integerAnchor_oddStep (integerAnchor_oddUpper (by omega) h)
    have hf : 2 ^ (l + 1) * Y = 2 * (2 ^ l * Y) := by rw [pow_succ]; ring
    rw [hf] at h
    have hx : shortcutStep X = 2 ^ l * Y := by omega
    rw [iterate_succ_apply, hx]
    exact shortcutFork_halvings l Y

/-- The first odd step on a shifted arm, with the upper odd step already cleared. -/
theorem triplingIntegerAnchor_lowerIterate {R k c q p X Y : ℕ}
    (hR : 3 * R = 2 ^ k + 2 ^ c * q) (hq : Odd q) (hc : c < k + p)
    (hX : 3 * X + 1 = 2 ^ p * Y) :
    shortcutStep^[c + 1] (R + 2 ^ k * X) = (q + 1) / 2 + 2 ^ (k + p - c - 1) * Y := by
  let l := k + p - c - 1
  have hl : k + p = c + (l + 1) := by dsimp [l]; omega
  have hf : (2 : ℕ) ^ k * (2 ^ p * Y) = 2 ^ c * (2 * (2 ^ l * Y)) := by
    rw [← mul_assoc, ← pow_add, hl, pow_add, pow_succ]
    ring
  have ha : 3 * (R + 2 ^ k * X) = 2 ^ c * (q + 2 * (2 ^ l * Y)) := calc
    _ = 3 * R + 2 ^ k * (3 * X + 1) - 2 ^ k := by
      have heq : 3 * (R + 2 ^ k * X) = 3 * R + 2 ^ k * (3 * X) := by ring
      have ha : (2 : ℕ) ^ k * (3 * X + 1) = 2 ^ k * (3 * X) + 2 ^ k := by ring
      omega
    _ = _ := by
      rw [hR, hX, hf]
      have hdistrib : 2 ^ c * (q + 2 * (2 ^ l * Y)) = 2 ^ c * q + 2 ^ c * (2 * (2 ^ l * Y)) := by ring
      omega
  have hcop : Nat.Coprime (2 ^ c) 3 := (by decide : Nat.Coprime 2 3).pow_left c
  obtain ⟨v, hv⟩ := hcop.dvd_of_dvd_mul_left (by rw [ha]; exact dvd_mul_right _ _)
  have heq : 3 * v = q + 2 * (2 ^ l * Y) := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ) ^ c)
    calc
      _ = 3 * (R + 2 ^ k * X) := by rw [hv]; ring
      _ = _ := ha
  have hvo : Odd v := Nat.odd_iff.mpr (by have := Nat.odd_iff.mp hq; omega)
  have hvstep := integerAnchor_oddStep hvo
  rw [iterate_succ_apply', hv, shortcutFork_halvings]
  change shortcutStep v = (q + 1) / 2 + 2 ^ l * Y
  omega

private theorem integerAnchor_pullBackResidue {p e s : ℕ}
    (hp : 0 < p) (hs : s < 2 ^ e) (hso : Odd s) :
    ∃ r : ℕ, r < 2 ^ (p + e) ∧ Odd r ∧ ∀ X, X % 2 ^ (p + e) = r →
      ∃ Y : ℕ, Y % 2 ^ e = s ∧ 3 * X + 1 = 2 ^ p * Y := by
  let N := (2 : ℕ) ^ (p + e)
  let A := 2 ^ p * s - 1
  have hN : N = 2 ^ p * 2 ^ e := pow_add _ _ _
  have hAs : A + 1 = 2 ^ p * s := by
    dsimp [A]
    have hh := Nat.mul_pos (by positivity : 0 < (2 : ℕ) ^ p) hso.pos
    omega
  have hAlt : A < N := by
    rw [hN]
    exact (show A < 2 ^ p * s by omega).trans
      (Nat.mul_lt_mul_of_pos_left hs (by positivity))
  have hcop : Nat.Coprime N 3 := (by decide : Nat.Coprime 2 3).pow_left _
  let Z := Nat.chineseRemainder hcop A 0
  let r := (Z : ℕ) / 3
  let j := (Z : ℕ) / N
  have hZlt : (Z : ℕ) < N * 3 := Nat.chineseRemainder_lt_mul hcop _ _ (by dsimp [N]; positivity) (by decide)
  have hZ3 : (Z : ℕ) % 3 = 0 := Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp Z.property.2)
  have hZr : 3 * r = (Z : ℕ) := by
    dsimp [r]
    have h := Nat.mod_add_div (Z : ℕ) 3
    omega
  have hZmod : (Z : ℕ) % N = A := by
    have h := Z.property.1
    change (Z : ℕ) % N = A % N at h
    rwa [Nat.mod_eq_of_lt hAlt] at h
  have hZrep : 3 * r + 1 = 2 ^ p * (s + 2 ^ e * j) := calc
    _ = (Z : ℕ) + 1 := by rw [hZr]
    _ = (A + N * j) + 1 := by
      have h := Nat.mod_add_div (Z : ℕ) N
      rw [hZmod] at h
      change A + N * j = (Z : ℕ) at h
      rw [h]
    _ = _ := by rw [hN, show A + 2 ^ p * 2 ^ e * j + 1 = (A + 1) + 2 ^ p * 2 ^ e * j by ring, hAs]; ring
  refine ⟨r, by omega, integerAnchor_oddUpper hp hZrep, ?_⟩
  intro X hx
  change X % N = r at hx
  let Y := s + 2 ^ e * (j + 3 * (X / N))
  have hXrep : X = r + N * (X / N) := by simpa only [hx] using (Nat.mod_add_div X N).symm
  refine ⟨Y, ?_, ?_⟩
  · dsimp [Y]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
  · calc
      3 * X + 1 = (3 * r + 1) + 3 * (N * (X / N)) := by
        conv => lhs; rw [hXrep]
        ring
      _ = _ := by
        have hprod := congrArg (fun n : ℕ => n * (X / N)) hN
        rw [hZrep, hprod]
        dsimp [Y]
        ring

/-- Pull a merger progression back through one parametrized odd step on each arm. -/
theorem triplingAnchorMergeProgression_pullBack {R k c q p e s : ℕ}
    (hR : 3 * R = 2 ^ k + 2 ^ c * q) (hq : Odd q) (hc : c < k + p) (hp : 0 < p)
    (profile : TriplingAnchorMergeProgression ((q + 1) / 2) (k + p - c - 1) e s) :
    ∃ r, Nonempty (TriplingAnchorMergeProgression R k (p + e) r) := by
  obtain ⟨r, hr, hro, hpre⟩ := integerAnchor_pullBackResidue hp profile.residue_lt profile.residue_odd
  refine ⟨r, ⟨⟨by omega, hr, hro, profile.lowerClock + (c + 1), profile.upperClock + p, ?_⟩⟩⟩
  intro X hmod
  obtain ⟨Y, hY, hXY⟩ := hpre X hmod
  rw [iterate_add_apply, triplingIntegerAnchor_lowerIterate hR hq hc hXY,
    iterate_add_apply, integerAnchor_upperIterate hp hXY]
  exact profile.merge Y hY

/-- Adding common initial lower halvings preserves the certified merger class. -/
def TriplingAnchorMergeProgression.scale {R k e s : ℕ}
    (profile : TriplingAnchorMergeProgression R k e s) (a : ℕ) :
    TriplingAnchorMergeProgression (2 ^ a * R) (a + k) e s := by
  refine ⟨profile.precision_pos, profile.residue_lt, profile.residue_odd,
    profile.lowerClock + a, profile.upperClock, ?_⟩
  intro X hx
  rw [show (2 : ℕ) ^ a * R + 2 ^ (a + k) * X = 2 ^ a * (R + 2 ^ k * X) by rw [pow_add]; ring,
    iterate_add_apply, shortcutFork_halvings]
  exact profile.merge X hx

private def integerAnchor_terminal : TriplingAnchorMergeProgression 1 2 1 1 := by
  refine ⟨by decide, by decide, by decide, 3, 1, ?_⟩
  intro X hx
  have ho : Odd X := Nat.odd_iff.mpr hx
  have hmerge : 1 + 3 * X = 2 ^ 1 * shortcutStep X := by
    rw [pow_one, integerAnchor_oddStep ho]
    omega
  have hcycle : shortcutStep^[2] (1 + 2 ^ 2 * X) = 1 + 3 * X := by
    rw [shortcutIterate_add_pow, show shortcutStep^[2] 1 = 1 by decide,
      show shortcutSlope 2 1 = 3 by decide]
  rw [show 3 = 1 + 2 by decide, iterate_add_apply, hcycle, hmerge, shortcutFork_halvings, iterate_one]

/-- Every odd positive integer anchor has a binary progression with an ordinary merger. -/
theorem exists_triplingBalancedAnchorMergeProgression {r : ℕ} (hr : Odd r) :
    ∃ e s : ℕ, Nonempty (TriplingAnchorMergeProgression r 0 e s) := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_cases h1 : r = 1
    · subst r
      obtain ⟨s, hs⟩ := triplingAnchorMergeProgression_pullBack
        (R := 1) (k := 0) (c := 1) (q := 1) (p := 4)
        (by decide) (by decide) (by decide) (by decide) integerAnchor_terminal
      exact ⟨5, s, hs⟩
    have hrPos := hr.pos
    have hB : 0 < 3 * r - 1 := by omega
    obtain ⟨c, q, hqrep, hq⟩ := adaptive_exists_odd_part _ hB
    have hR : 3 * r = 2 ^ 0 + 2 ^ c * q := by rw [pow_zero]; omega
    have hc : 0 < c := by
      by_contra! hc
      have hc0 : c = 0 := by omega
      rw [hc0, pow_zero, one_mul] at hqrep
      have := Nat.odd_iff.mp hr
      have := Nat.odd_iff.mp hq
      omega
    let R' := (q + 1) / 2
    have hqPos := hq.pos
    have hR' : 0 < R' := by dsimp [R']; omega
    have hlt : R' < r := by
      have hc2 : 2 ≤ (2 : ℕ) ^ c := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hc
      have hle := Nat.mul_le_mul_right q hc2
      dsimp [R']
      omega
    obtain ⟨a, r', hrep, hr'⟩ := adaptive_exists_odd_part _ hR'
    have hr'le : r' ≤ R' := by rw [hrep]; exact Nat.le_mul_of_pos_left _ (by positivity)
    obtain ⟨e, s, ⟨p⟩⟩ := ih r' (hr'le.trans_lt hlt) hr'
    let P := c + 1 + a
    have hp : 0 < P := by dsimp [P]; omega
    have hcP : c < 0 + P := by dsimp [P]; omega
    have hnext : 0 + P - c - 1 = a := by dsimp [P]; omega
    have hprofile : TriplingAnchorMergeProgression ((q + 1) / 2) (0 + P - c - 1) e s := by
      rw [hnext, show (q + 1) / 2 = 2 ^ a * r' from hrep]
      simpa only [Nat.add_zero] using p.scale a
    obtain ⟨s', hs'⟩ := triplingAnchorMergeProgression_pullBack hR hq hcP hp hprofile
    exact ⟨P + e, s', hs'⟩

/-- Every positive anchor at matching binary precision has a full merger class. -/
theorem exists_triplingAnchorMergeProgression_of_balanced {R a r : ℕ}
    (hR : R = 2 ^ a * r) (hr : Odd r) :
    ∃ e s : ℕ, Nonempty (TriplingAnchorMergeProgression R a e s) := by
  obtain ⟨e, s, ⟨p⟩⟩ := exists_triplingBalancedAnchorMergeProgression hr
  exact ⟨e, s, ⟨by simpa only [hR, Nat.add_zero] using p.scale a⟩⟩

/-- An unbalanced entry also works when its first synchronized odd steps leave
enough binary precision to align at the next positive anchor. -/
theorem exists_triplingAnchorMergeProgression_of_alignedNext {R k c q a r : ℕ}
    (hR : 3 * R = 2 ^ k + 2 ^ c * q) (hq : Odd q)
    (hnext : (q + 1) / 2 = 2 ^ a * r) (hr : Odd r) (hprec : k ≤ c + a) :
    ∃ e s : ℕ, Nonempty (TriplingAnchorMergeProgression R k e s) := by
  obtain ⟨e, s, ⟨profile⟩⟩ := exists_triplingAnchorMergeProgression_of_balanced hnext hr
  let p := c + a + 1 - k
  have hp : 0 < p := by dsimp [p]; omega
  have hc : c < k + p := by dsimp [p]; omega
  have hA : k + p - c - 1 = a := by dsimp [p]; omega
  have hprofile : TriplingAnchorMergeProgression ((q + 1) / 2) (k + p - c - 1) e s := by
    rwa [hA]
  obtain ⟨s', hs'⟩ := triplingAnchorMergeProgression_pullBack hR hq hc hp hprofile
  exact ⟨p + e, s', hs'⟩

/-- A signed lower reference has cleared its ternary denominator at an integer anchor. -/
structure TriplingShiftedIntegerLanding (M : ℕ) (A : ℤ) (R : ℕ) where
  clock : ℕ
  seed : ℕ
  offset : ℤ
  seed_lt : seed < 2 ^ clock
  residue : (3 : ℤ) ^ M * seed + A = 2 ^ clock * offset
  destination : (shortcutStep^[clock] seed : ℤ) = R + offset
  slope : shortcutSlope clock seed = 3 ^ M

/-- The first integer anchor keeps the original cofactor coefficient. -/
theorem triplingShiftedInteger_lift {M R u k X : ℕ} {A : ℤ}
    (profile : TriplingShiftedIntegerLanding M A R) (hR : 0 < R)
    (hshape : (3 : ℤ) ^ M * u + A = 2 ^ (profile.clock + k) * X) :
    shortcutStep^[profile.clock] u = R + 2 ^ k * X := by
  let t := profile.clock
  let r := R - 1
  have hr : R = 1 + r := by dsimp [r]; omega
  have hrInt : (R : ℤ) = 1 + r := by exact_mod_cast hr
  let replay : TriplingShiftedPositiveLanding M (A + 2 ^ t * r) :=
    ⟨t, 0, profile.seed, profile.offset + r, profile.seed_lt,
      by calc
        _ = ((3 : ℤ) ^ M * profile.seed + A) + 2 ^ t * r := by ring
        _ = _ := by rw [profile.residue]; ring,
      by rw [show (shortcutStep^[t] profile.seed : ℤ) = R + profile.offset from profile.destination,
          hrInt]; ring,
      by simpa only [Nat.add_zero] using profile.slope⟩
  have hs : (3 : ℤ) ^ M * u + (A + 2 ^ t * r) = 2 ^ (t + 0) * (2 ^ k * X + r : ℕ) := calc
    _ = ((3 : ℤ) ^ M * u + A) + 2 ^ t * r := by ring
    _ = _ := by rw [hshape, pow_add, Nat.add_zero]; dsimp [t]; ring
  have hl := triplingShiftedPositive_lift replay hs
  change shortcutStep^[t] u = 1 + 2 ^ 0 * (3 ^ 0 * (2 ^ k * X + r)) at hl
  calc
    _ = 1 + (2 ^ k * X + r) := by simpa only [pow_zero, one_mul] using hl
    _ = _ := by omega

private theorem integerAnchor_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {j x y : ℕ} (h : shortcutStep^[j] x = y) : P x ↔ P y := by
  subst y
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- A signed integer landing and an ordinary anchor merger close the upper prefix. -/
theorem triplingAgreement_of_upperPrefixIntegerAnchor {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b d D u g v h m z w H X R k e s : ℕ}
    (profile : TriplingShiftedIntegerLanding (D + m) ((2 : ℤ) ^ g * z - 3 ^ m) R)
    (hR : 0 < R) (hphase : D = d + 2 ∨ D = d + 3) (hb : b = 2 ^ d * u) (hg : 2 ≤ g)
    (hu : 3 ^ D * u = 1 + 2 ^ g * v) (hrun : shortcutStep^[h] v = w)
    (ha : 2 ^ h * w = 3 ^ m * v + z) (hw : w = 2 ^ H * X)
    (hclock : g + h + H = profile.clock + k)
    (merger : TriplingAnchorMergeProgression R k e s) (hmod : X % 2 ^ e = s) : P b ↔ P (9 * b - 1) := by
  have huPos : 0 < u := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at hu
    omega
  have hs := triplingUpperPrefix_shape hu ha hw
  rw [hclock] at hs
  have hlow := triplingShiftedInteger_lift profile hR hs
  have hL : P b ↔ P (R + 2 ^ k * X) := by
    rw [hb]
    exact (integerAnchor_label hp (shortcutFork_halvings d u)).trans (integerAnchor_label hp hlow)
  have hR' : P (9 * b - 1) ↔ P X := by
    rw [hb]
    exact (triplingUpperHalving_upperLabel hp huPos hg hphase hu).trans
      ((integerAnchor_label hp hrun).trans (integerAnchor_label hp (hw ▸ shortcutFork_halvings H X)))
  have hm := integerAnchor_label hp (merger.merge X hmod)
  have hU : P X ↔ P (shortcutStep^[merger.upperClock] X) :=
    integerAnchor_label hp (j := merger.upperClock) (x := X) rfl
  exact hL.trans (hm.trans (hU.symm.trans hR'.symm))

private def integerAnchorThree : TriplingAnchorMergeProgression 3 0 7 21 := by
  refine ⟨by decide, by decide, by decide, 7, 7, ?_⟩
  intro X hx
  change X % 128 = 21 at hx
  let j := X / 128
  let Y := 1 + 6 * j
  have hrep : X = 21 + 128 * j := by simpa [j, hx] using (Nat.mod_add_div X 128).symm
  have hXY : 3 * X + 1 = 2 ^ 6 * Y := by dsimp [Y]; omega
  have hY : Y % 2 = 1 := by dsimp [Y]; omega
  have hlow : shortcutStep^[4] (3 + 2 ^ 0 * X) = 1 + 2 ^ 2 * Y :=
    triplingIntegerAnchor_lowerIterate (c := 3) (q := 1) (p := 6)
      (by decide) (by decide) (by decide) hXY
  have hup := integerAnchor_upperIterate (by decide : 0 < (6 : ℕ)) hXY
  calc
    _ = shortcutStep^[3] (shortcutStep^[4] (3 + 2 ^ 0 * X)) := by rw [← iterate_add_apply]
    _ = shortcutStep^[3] (1 + 2 ^ 2 * Y) := by rw [hlow]
    _ = shortcutStep^[1] Y := integerAnchor_terminal.merge Y hY
    _ = shortcutStep^[1] (shortcutStep^[6] X) := by rw [hup]
    _ = _ := by rw [← iterate_add_apply]

private def integerAnchorSix : TriplingShiftedIntegerLanding (4 + 2) ((2 : ℤ) ^ 5 * 5 - 3 ^ 2) 3 :=
  ⟨11, 1809, 644, by decide, by decide, by decide, by decide⟩

/-- A short two-odd class misses the first landing at one but merges from integer anchor three. -/
def TriplingIntegerAnchorTwoOddCovered (b : ℕ) : Prop :=
  ∃ d u : ℕ, (d = 1 ∨ d = 2) ∧ b = 2 ^ d * u ∧ u % 262144 = 249617

theorem triplingAgreement_of_integerAnchorTwoOddCovered {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {b : ℕ} (h : TriplingIntegerAnchorTwoOddCovered b) :
    P b ↔ P (9 * b - 1) := by
  obtain ⟨d, u, hd, hb, hmod⟩ := h
  let j := u / 262144
  let v := 631843 + 663552 * j
  let X := 88853 + 93312 * j
  let w := (2 : ℕ) ^ 4 * X
  have huRep : u = 249617 + 262144 * j := by
    simpa [j, hmod] using (Nat.mod_add_div u 262144).symm
  have hu : 3 ^ 4 * u = 1 + 2 ^ 5 * v := by dsimp [v]; omega
  have hrun : shortcutStep^[2] v = w := by
    rw [show v = 631843 + 2 ^ 2 * (165888 * j) by dsimp [v]; ring, shortcutIterate_add_pow,
      show shortcutStep^[2] 631843 = 1421648 by decide, show shortcutSlope 2 631843 = 9 by decide]
    dsimp [w, X]
    ring
  have ha : 2 ^ 2 * w = 3 ^ 2 * v + 5 := by dsimp [w, v, X]; omega
  have hX : X % 2 ^ 7 = 21 := by
    change X % 128 = 21
    rw [show X = 21 + 128 * (694 + 729 * j) by dsimp [X]; ring, Nat.add_mul_mod_self_left]
  exact triplingAgreement_of_upperPrefixIntegerAnchor hp (H := 4) (X := X) integerAnchorSix
    (by decide) (by omega) hb (by decide) hu hrun ha rfl (by decide) integerAnchorThree hX

#print axioms triplingIntegerAnchor_lowerIterate
#print axioms exists_triplingBalancedAnchorMergeProgression
#print axioms exists_triplingAnchorMergeProgression_of_balanced
#print axioms exists_triplingAnchorMergeProgression_of_alignedNext
#print axioms triplingAgreement_of_upperPrefixIntegerAnchor
#print axioms triplingAgreement_of_integerAnchorTwoOddCovered

end CollatzConjecture
