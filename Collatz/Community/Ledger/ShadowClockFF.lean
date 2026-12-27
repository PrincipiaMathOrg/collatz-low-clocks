/- Shadow-clock F/F' arithmetic (part lean-25db7bbe0660, triage
   classification n-0b16f3c3b0, source jackrichardson n-1a1e7c8307,
   building on tcejvan19 n-f8a569c5f8).

   Conventions: shortcut step T (even x/2, odd (3x+1)/2), K = 196609,
   oddCount j p = number of odd values among p, T p, ..., T^(j-1) p,
   Clock p i := K * 3^(oddCount i p) < 2^i, and IsF p F says F is the
   least such i.  ShiftClock p tau o j := K * 3^(o+3+oddCount j p) <
   2^(tau+j), and IsFp p tau o j says j is the least such index (the
   F'(p; tau, o) of the source note).

   Contents: the four record-holder F reproductions with boundary
   failures and odd counts (kernel decide via an incremental scan, so
   minimality is checked in one pass); odd-count additivity; the exact
   margin criterion F'(p) <= F(p) iff ShiftClock holds at F(p), proved
   in general from F-minimality (the source note had it grid-verified);
   D_tau >= 0 (3^(o+3) <= 2^tau) sufficient but not necessary, with the
   source counterexamples; and the composition unfolding
   ShiftClock (T^tau c) tau o j iff Clock c (tau+j) when
   oddCount tau c = o+3.

   Template attainability, i* <= tau + F'(p) for actual templates, and
   G <= 550 remain explicit hypotheses (composition_bound_of_template
   takes them as inputs).  This file alone pays no buyer, discharges
   neither callback, and does not prove Collatz. -/

namespace ShadowClockFF

/-- Shortcut Collatz step. -/
def T (x : Nat) : Nat := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- Iterated shortcut step. -/
def iter : Nat -> Nat -> Nat
  | 0, x => x
  | n + 1, x => iter n (T x)

/-- Number of odd values among `x, T x, ..., T^(j-1) x`. -/
def oddCount : Nat -> Nat -> Nat
  | 0, _ => 0
  | j + 1, x => (if x % 2 = 1 then 1 else 0) + oddCount j (T x)

/-- The slope-form clock predicate at index `i`, with `K = 196609`. -/
def Clock (p i : Nat) : Prop := 196609 * 3 ^ oddCount i p < 2 ^ i

instance (p i : Nat) : Decidable (Clock p i) := Nat.decLt _ _

/-- `F` is the least clock index for `p` (the `F(p)` of the note). -/
def IsF (p F : Nat) : Prop := Clock p F ∧ ∀ i, i < F -> ¬ Clock p i

/-- Shifted clock predicate with prephase credit `o + 3` odd steps over
    `tau` clocks. -/
def ShiftClock (p tau o j : Nat) : Prop :=
  196609 * 3 ^ (o + 3 + oddCount j p) < 2 ^ (tau + j)

instance (p tau o j : Nat) : Decidable (ShiftClock p tau o j) := Nat.decLt _ _

/-- `j` is the least shifted clock index (the `F'(p; tau, o)`). -/
def IsFp (p tau o j : Nat) : Prop :=
  ShiftClock p tau o j ∧ ∀ i, i < j -> ¬ ShiftClock p tau o i

/-! ## Incremental scan for minimality -/

/-- One-pass check that no clock inequality holds at the next `fuel`
    indices, starting from value `x`, accumulated odd count `o`, and
    index `i`. -/
def scan : Nat -> Nat -> Nat -> Nat -> Bool
  | 0, _, _, _ => true
  | fuel + 1, x, o, i =>
      !(196609 * 3 ^ o < 2 ^ i) &&
        scan fuel (T x) (o + (if x % 2 = 1 then 1 else 0)) (i + 1)

theorem scan_sound : ∀ (fuel x o i : Nat), scan fuel x o i = true ->
    ∀ k, k < fuel -> ¬ (196609 * 3 ^ (o + oddCount k x) < 2 ^ (i + k))
  | 0, _, _, _, _, k, hk => by omega
  | fuel + 1, x, o, i, h, k, hk => by
      simp only [scan, Bool.and_eq_true] at h
      obtain ⟨h0, hrest⟩ := h
      cases k with
      | zero => simpa [oddCount] using h0
      | succ k =>
          have hrec := scan_sound fuel (T x)
            (o + (if x % 2 = 1 then 1 else 0)) (i + 1) hrest k (by omega)
          have e1 : o + oddCount (k + 1) x =
              (o + (if x % 2 = 1 then 1 else 0)) + oddCount k (T x) := by
            simp [oddCount]; omega
          have e2 : i + (k + 1) = (i + 1) + k := by omega
          rwa [e1, e2]

theorem isF_of_scan {p F : Nat} (hclock : Clock p F)
    (hscan : scan F p 0 0 = true) : IsF p F := by
  refine ⟨hclock, fun i hi => ?_⟩
  have h := scan_sound F p 0 0 hscan i hi
  simpa [Clock] using h

theorem isFp_of_scan {p tau o j : Nat} (hclock : ShiftClock p tau o j)
    (hscan : scan j p (o + 3) tau = true) : IsFp p tau o j := by
  refine ⟨hclock, fun i hi => ?_⟩
  have h := scan_sound j p (o + 3) tau hscan i hi
  simpa [ShiftClock, Nat.add_assoc] using h

/-! ## The four record holders (source n-1a1e7c8307) -/

set_option maxRecDepth 16384 in
theorem holder1 : IsF 9780657630 628 ∧ oddCount 628 9780657630 = 385 ∧
    ¬ Clock 9780657630 627 ∧ oddCount 627 9780657630 = 385 := by
  refine ⟨isF_of_scan (by decide +kernel) (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem holder2 : IsF 670617279 517 ∧ oddCount 517 670617279 = 315 ∧
    ¬ Clock 670617279 516 ∧ oddCount 516 670617279 = 315 := by
  refine ⟨isF_of_scan (by decide +kernel) (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem holder3 : IsF 63728127 559 ∧ oddCount 559 63728127 = 341 ∧
    ¬ Clock 63728127 558 ∧ oddCount 558 63728127 = 341 := by
  refine ⟨isF_of_scan (by decide +kernel) (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel⟩

set_option maxRecDepth 16384 in
theorem holder4 : IsF 8400511 417 ∧ oddCount 417 8400511 = 252 ∧
    ¬ Clock 8400511 416 ∧ oddCount 416 8400511 = 252 := by
  refine ⟨isF_of_scan (by decide +kernel) (by decide +kernel),
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## Odd-count additivity -/

theorem iter_add (tau j c : Nat) : iter (tau + j) c = iter j (iter tau c) := by
  induction tau generalizing c with
  | zero => simp [iter]
  | succ tau ih =>
      have e : tau + 1 + j = (tau + j) + 1 := by omega
      rw [e]
      show iter (tau + j) (T c) = iter j (iter tau (T c))
      exact ih (c := T c)

theorem oddCount_add (tau j x : Nat) :
    oddCount (tau + j) x = oddCount tau x + oddCount j (iter tau x) := by
  induction tau generalizing x with
  | zero => simp [oddCount, iter]
  | succ tau ih =>
      have e : tau + 1 + j = (tau + j) + 1 := by omega
      rw [e]
      show (if x % 2 = 1 then 1 else 0) + oddCount (tau + j) (T x) =
        ((if x % 2 = 1 then 1 else 0) + oddCount tau (T x)) +
          oddCount j (iter tau (T x))
      rw [ih (x := T x)]
      omega

theorem oddCount_mono {a b p : Nat} (h : a ≤ b) :
    oddCount a p ≤ oddCount b p := by
  obtain ⟨d, rfl⟩ := Nat.le.dest h
  rw [oddCount_add]
  omega

/-! ## Exact margin criterion -/

private theorem pow_add_nat (a m n : Nat) : a ^ (m + n) = a ^ m * a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have e : m + (n + 1) = (m + n) + 1 := by omega
      rw [e, Nat.pow_succ, ih, Nat.pow_succ, Nat.mul_assoc]

private theorem mul_pow_rearrange (K a d : Nat) :
    K * 3 ^ (a + d) = 3 ^ d * (K * 3 ^ a) := by
  rw [pow_add_nat, Nat.mul_comm (3 ^ a) (3 ^ d), ← Nat.mul_assoc,
    Nat.mul_comm K (3 ^ d), Nat.mul_assoc]

/-- If the shifted clock inequality holds at some `j ≤ F`, it holds at
    `F` itself: F-minimality bounds the odd-count growth on `[j, F)` by
    `3^(odd_F - odd_j) < 2^(F-j)`. -/
theorem shiftClock_at_F_of_le {p F tau o j : Nat} (hF : IsF p F)
    (hj : j ≤ F) (hshift : ShiftClock p tau o j) :
    ShiftClock p tau o F := by
  rcases Nat.eq_or_lt_of_le hj with rfl | hjlt
  · exact hshift
  · obtain ⟨hclockF, hmin⟩ := hF
    have hnot : 2 ^ j ≤ 196609 * 3 ^ oddCount j p :=
      Nat.le_of_not_gt (hmin j hjlt)
    have hmono : oddCount j p ≤ oddCount F p := oddCount_mono hj
    obtain ⟨d, hd⟩ := Nat.le.dest hmono
    -- 3^d * 2^j ≤ K * 3^(odd_F) < 2^F
    have hstep : 3 ^ d * 2 ^ j < 2 ^ F := by
      have h1 : 3 ^ d * 2 ^ j ≤ 3 ^ d * (196609 * 3 ^ oddCount j p) :=
        Nat.mul_le_mul_left _ hnot
      have h2 : 3 ^ d * (196609 * 3 ^ oddCount j p) =
          196609 * 3 ^ oddCount F p := by
        rw [← hd]
        exact (mul_pow_rearrange 196609 (oddCount j p) d).symm
      exact Nat.lt_of_le_of_lt h1 (h2 ▸ hclockF)
    -- hence 3^d < 2^(F-j)
    have hpow : 3 ^ d < 2 ^ (F - j) := by
      rcases Nat.lt_or_ge (3 ^ d) (2 ^ (F - j)) with hlt | hge
      · exact hlt
      · have hmul : 2 ^ j * 2 ^ (F - j) ≤ 2 ^ j * 3 ^ d :=
          Nat.mul_le_mul_left _ hge
        rw [← pow_add_nat, Nat.add_sub_cancel' hj] at hmul
        rw [Nat.mul_comm (2 ^ j) (3 ^ d)] at hmul
        omega
    -- transport the shifted inequality from j to F
    have e1 : o + 3 + oddCount F p = (o + 3 + oddCount j p) + d := by omega
    have hlt1 : 196609 * 3 ^ (o + 3 + oddCount F p) <
        3 ^ d * 2 ^ (tau + j) := by
      rw [e1, mul_pow_rearrange]
      exact Nat.mul_lt_mul_of_pos_left hshift (Nat.pow_pos (show 0 < 3 by decide))
    have hlt2 : 3 ^ d * 2 ^ (tau + j) < 2 ^ (tau + F) := by
      have hmul : 3 ^ d * 2 ^ (tau + j) < 2 ^ (F - j) * 2 ^ (tau + j) :=
        Nat.mul_lt_mul_of_pos_right hpow (Nat.pow_pos (show 0 < 2 by decide))
      have e2 : (F - j) + (tau + j) = tau + F := by omega
      rwa [← pow_add_nat, e2] at hmul
    exact Nat.lt_trans hlt1 hlt2

/-- Margin criterion, existential form: some shifted index `j ≤ F`
    works iff the shifted inequality holds at `F`. -/
theorem margin_iff_exists_le {p F tau o : Nat} (hF : IsF p F) :
    (∃ j, j ≤ F ∧ ShiftClock p tau o j) ↔ ShiftClock p tau o F := by
  constructor
  · rintro ⟨j, hj, hshift⟩
    exact shiftClock_at_F_of_le hF hj hshift
  · intro h
    exact ⟨F, Nat.le_refl F, h⟩

/-- Margin criterion: `F'(p; tau, o) ≤ F(p)` iff the shifted
    inequality holds at `F(p)`. -/
theorem fp_le_iff {p F tau o j : Nat} (hF : IsF p F)
    (hFp : IsFp p tau o j) : j ≤ F ↔ ShiftClock p tau o F := by
  constructor
  · intro hj
    exact shiftClock_at_F_of_le hF hj hFp.1
  · intro h
    rcases Nat.lt_or_ge F j with hlt | hge
    · exact absurd h (hFp.2 F hlt)
    · exact hge

/-- `D_tau ≥ 0`, i.e. `3^(o+3) ≤ 2^tau`, is sufficient for the shifted
    inequality at `F` (hence for `F' ≤ F`). -/
theorem shiftClock_at_F_of_D_nonneg {p F tau o : Nat} (hF : IsF p F)
    (hD : 3 ^ (o + 3) ≤ 2 ^ tau) : ShiftClock p tau o F := by
  have e1 : o + 3 + oddCount F p = oddCount F p + (o + 3) := by omega
  have hlt1 : 196609 * 3 ^ (o + 3 + oddCount F p) <
      3 ^ (o + 3) * 2 ^ F := by
    rw [e1, mul_pow_rearrange]
    exact Nat.mul_lt_mul_of_pos_left hF.1 (Nat.pow_pos (show 0 < 3 by decide))
  have hle : 3 ^ (o + 3) * 2 ^ F ≤ 2 ^ tau * 2 ^ F :=
    Nat.mul_le_mul_right _ hD
  rw [← pow_add_nat] at hle
  exact Nat.lt_of_lt_of_le hlt1 hle

/- But `D_tau ≥ 0` is not necessary: at holder 1 with `o = 45`,
    `tau = 76`, we have `2^76 < 3^48` yet `F' = F = 628`. -/
set_option maxRecDepth 16384 in
theorem D_nonneg_not_necessary :
    IsF 9780657630 628 ∧ IsFp 9780657630 76 45 628 ∧
      ¬ 3 ^ (45 + 3) ≤ 2 ^ 76 := by
  refine ⟨holder1.1, isFp_of_scan (by decide +kernel) (by decide +kernel),
    by decide +kernel⟩

/- Nearby margin-exceeded case: `o = 44`, `tau = 74` gives
    `F' = 629 = F + 1`, and the shifted inequality fails at `F`. -/
set_option maxRecDepth 16384 in
theorem margin_exceeded_example :
    IsFp 9780657630 74 44 629 ∧ ¬ ShiftClock 9780657630 74 44 628 := by
  refine ⟨isFp_of_scan (by decide +kernel) (by decide +kernel),
    by decide +kernel⟩

/-! ## Composition unfolding -/

/-- With prephase `p = T^tau c` and `oddCount tau c = o + 3`, the
    shifted inequality at `j` is exactly the clock inequality for `c`
    at index `tau + j`. -/
theorem shiftClock_iter_iff_clock_add {c tau o j : Nat}
    (hpre : oddCount tau c = o + 3) :
    ShiftClock (iter tau c) tau o j ↔ Clock c (tau + j) := by
  unfold ShiftClock Clock
  rw [oddCount_add, hpre]

/-- Existential form: a shifted index within budget `i` exists iff a
    clock index for `c` in `[tau, i]` exists. -/
theorem composition_exists_iff {c tau o i : Nat}
    (hpre : oddCount tau c = o + 3) :
    (∃ j, ShiftClock (iter tau c) tau o j ∧ tau + j ≤ i) ↔
      ∃ m, tau ≤ m ∧ m ≤ i ∧ Clock c m := by
  constructor
  · rintro ⟨j, hshift, hj⟩
    exact ⟨tau + j, Nat.le_add_right tau j, hj,
      (shiftClock_iter_iff_clock_add hpre).mp hshift⟩
  · rintro ⟨m, htau, hm, hclock⟩
    refine ⟨m - tau, ?_, by omega⟩
    have e : tau + (m - tau) = m := Nat.add_sub_cancel' htau
    apply (shiftClock_iter_iff_clock_add hpre).mpr
    rwa [e]

/-- Composition bound packaging: template attainability
    (`iStar ≤ tau + F'`) and `G ≤ 550` are explicit hypotheses; under
    them the shifted index gives a genuine clock index for `c`. -/
theorem composition_bound_of_template {c tau o iStar G : Nat}
    (hpre : oddCount tau c = o + 3)
    (hTemplate : ∃ j, IsFp (iter tau c) tau o j ∧ iStar ≤ tau + j)
    (hG : G ≤ 550) :
    ∃ j, Clock c (tau + j) ∧ iStar ≤ tau + j ∧ G ≤ 550 := by
  obtain ⟨j, hFp, hj⟩ := hTemplate
  exact ⟨j, (shiftClock_iter_iff_clock_add hpre).mp hFp.1, hj, hG⟩

#print axioms holder1
#print axioms holder2
#print axioms holder3
#print axioms holder4
#print axioms oddCount_add
#print axioms fp_le_iff
#print axioms shiftClock_at_F_of_D_nonneg
#print axioms D_nonneg_not_necessary
#print axioms margin_exceeded_example
#print axioms composition_bound_of_template

end ShadowClockFF
