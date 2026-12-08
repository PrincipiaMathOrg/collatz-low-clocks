import Collatz.Ledger.GapTwoDyadicAdaptive

/-! An exact test for a shorter pure-odd origin at an actual exit.
A fixed odd denominator lets signed rational parity be read from the numerator. -/

namespace CollatzConjecture

open Function

def shortcutRationalNumeratorStep (D x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else (3 * x + D) / 2

def shortcutRationalOddCount (D : ℤ) (n : ℕ) (x : ℤ) : ℕ :=
  match n with
  | 0 => 0
  | n + 1 => (if x % 2 = 0 then 0 else 1) +
      shortcutRationalOddCount D n (shortcutRationalNumeratorStep D x)

private theorem shortcutRationalNumeratorStep_add_double (D x t : ℤ) :
    shortcutRationalNumeratorStep D (x + 2 * t) =
      shortcutRationalNumeratorStep D x + (if x % 2 = 0 then 1 else 3) * t := by
  have h : (x + 2 * t) % 2 = 0 ↔ x % 2 = 0 := by omega
  simp only [shortcutRationalNumeratorStep, h]
  split_ifs <;> omega

theorem shortcutRationalNumeratorIterate_add_pow (D : ℤ) (n : ℕ) (x t : ℤ) :
    (shortcutRationalNumeratorStep D)^[n] (x + 2 ^ n * t) =
      (shortcutRationalNumeratorStep D)^[n] x + 3 ^ (shortcutRationalOddCount D n x) * t := by
  induction n generalizing x t with
  | zero => simp [shortcutRationalOddCount]
  | succ n ih =>
    have hstep : shortcutRationalNumeratorStep D (x + 2 ^ (n + 1) * t) =
        shortcutRationalNumeratorStep D x + 2 ^ n * ((if x % 2 = 0 then 1 else 3) * t) := by
      rw [pow_succ, show x + 2 ^ n * 2 * t = x + 2 * (2 ^ n * t) by ring,
        shortcutRationalNumeratorStep_add_double]
      ring
    rw [iterate_succ_apply, iterate_succ_apply, hstep, ih, shortcutRationalOddCount]
    split_ifs <;> simp [pow_add]
    ring

private theorem shortcutRationalNumeratorStep_mul_nat {D : ℤ} (hD : D % 2 = 1) (v : ℕ) :
    shortcutRationalNumeratorStep D (D * (v : ℤ)) = D * (shortcutStep v : ℤ) := by
  have hp : (D * (v : ℤ)) % 2 = 0 ↔ v % 2 = 0 := by
    rw [Int.mul_emod, hD, one_mul]
    omega
  simp only [shortcutRationalNumeratorStep, shortcutStep, Nat.even_iff, hp]
  split_ifs with h
  · have hv : (v : ℤ) = 2 * (↑(v / 2) : ℤ) := by omega
    have hmul : D * (v : ℤ) = 2 * (D * (↑(v / 2) : ℤ)) := by rw [hv]; ring
    rw [hmul]
    omega
  · have hv : 3 * (v : ℤ) + 1 = 2 * (↑((3 * v + 1) / 2) : ℤ) := by omega
    rw [show 3 * (D * (v : ℤ)) + D = D * (3 * (v : ℤ) + 1) by ring, hv,
      show D * (2 * (↑((3 * v + 1) / 2) : ℤ)) =
        2 * (D * (↑((3 * v + 1) / 2) : ℤ)) by ring]
    omega

theorem shortcutRationalNumeratorIterate_mul_nat {D : ℤ} (hD : D % 2 = 1) (n v : ℕ) :
    (shortcutRationalNumeratorStep D)^[n] (D * (v : ℤ)) = D * (shortcutStep^[n] v : ℤ) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply, iterate_succ_apply, shortcutRationalNumeratorStep_mul_nat hD, ih]

/-- After shortening an initial odd run, the exact checkpoint is determined
by the signed control and the ratio of the two odd multipliers. -/
theorem shortcut_pureOddRestart_scaledCheckpoint {H d u n k X : ℕ} {C : ℤ}
    (hd : d ≤ H) (hu : 0 < u)
    (hX : (2 : ℤ) ^ n * (X : ℤ) = 3 ^ (H + k) * (u : ℤ) + C) :
    let D := (3 : ℤ) ^ (k + d)
    let w := -D - C
    D * (shortcutStep^[n + (H - d)] (2 ^ (H - d) * u - 1) : ℤ) =
      (shortcutRationalNumeratorStep D)^[n] w + 3 ^ (shortcutRationalOddCount D n w) * (X : ℤ) := by
  let D := (3 : ℤ) ^ (k + d)
  let w := -D - C
  have hpowMod (p : ℕ) : (3 : ℤ) ^ p % 2 = 1 := by
    induction p with
    | zero => decide
    | succ p ih => rw [pow_succ, Int.mul_emod, ih]; decide
  have hDmod : D % 2 = 1 := hpowMod (k + d)
  have hpow : D * (3 : ℤ) ^ (H - d) = 3 ^ (H + k) := by
    dsimp only [D]
    rw [← pow_add, show k + d + (H - d) = H + k by omega]
  have hp : 1 ≤ 3 ^ (H - d) * u := by
    have ht : 0 < 3 ^ (H - d) * u := by positivity
    exact ht
  have hrepr : D * (↑(3 ^ (H - d) * u - 1) : ℤ) = w + 2 ^ n * (X : ℤ) := by
    rw [Nat.cast_sub hp]
    push_cast
    rw [mul_sub, ← mul_assoc, hpow, hX]
    dsimp only [w]
    ring
  change D * (shortcutStep^[n + (H - d)] (2 ^ (H - d) * u - 1) : ℤ) = _
  rw [iterate_add_apply, adaptive_odd_shift (H - d) u hu,
    ← shortcutRationalNumeratorIterate_mul_nat hDmod, hrepr, shortcutRationalNumeratorIterate_add_pow]

/-- A signed rational control reaching one with one extra odd input puts
the shorter history at three times the old checkpoint plus one. -/
theorem shortcut_pureOddRestart_checkpointOne {H d u n k X : ℕ} {C : ℤ}
    (hd : d ≤ H) (hu : 0 < u)
    (hX : (2 : ℤ) ^ n * (X : ℤ) = 3 ^ (H + k) * (u : ℤ) + C)
    (hctl : let D := (3 : ℤ) ^ (k + d)
      (shortcutRationalNumeratorStep D)^[n] (-D - C) = D)
    (hcount : let D := (3 : ℤ) ^ (k + d)
      shortcutRationalOddCount D n (-D - C) = k + d + 1) :
    shortcutStep^[n + (H - d)] (2 ^ (H - d) * u - 1) = 3 * X + 1 := by
  have he := shortcut_pureOddRestart_scaledCheckpoint hd hu hX
  dsimp only at he hctl hcount
  rw [hctl, hcount, pow_succ] at he
  have hmul : (3 : ℤ) ^ (k + d) * (↑(shortcutStep^[n + (H - d)] (2 ^ (H - d) * u - 1)) : ℤ) =
      (3 : ℤ) ^ (k + d) * (↑(3 * X + 1) : ℤ) := by
    rw [he]
    push_cast
    ring
  have hcast := mul_left_cancel₀ (by positivity : (3 : ℤ) ^ (k + d) ≠ 0) hmul
  exact_mod_cast hcast

private theorem shortcutStep_three_mul_add_one_merge {X : ℕ} (hodd : Odd X) :
    shortcutStep (3 * X + 1) = shortcutStep X := by
  have hx : X % 2 = 1 := Nat.odd_iff.mp hodd
  have hEven : Even (3 * X + 1) := by rw [Nat.even_iff]; omega
  have hOdd : ¬Even X := by rw [Nat.even_iff, hx]; decide
  rw [shortcutStep, ite_eq_left hEven, shortcutStep, ite_eq_right hOdd]

/-- A signed rational control reaching one with one extra odd input makes
the shorter start meet the old path at the next odd departure. -/
theorem shortcut_pureOddRestart_of_scaledOne {H d u n k X : ℕ} {C : ℤ}
    (hd : d ≤ H) (hu : 0 < u) (hodd : Odd X)
    (hX : (2 : ℤ) ^ n * (X : ℤ) = 3 ^ (H + k) * (u : ℤ) + C)
    (hctl : let D := (3 : ℤ) ^ (k + d)
      (shortcutRationalNumeratorStep D)^[n] (-D - C) = D)
    (hcount : let D := (3 : ℤ) ^ (k + d)
      shortcutRationalOddCount D n (-D - C) = k + d + 1) :
    shortcutStep^[1 + (n + (H - d))] (2 ^ (H - d) * u - 1) = shortcutStep X := by
  rw [iterate_add_apply, shortcut_pureOddRestart_checkpointOne hd hu hX hctl hcount,
    iterate_one, shortcutStep_three_mul_add_one_merge hodd]

private theorem shortcutIterate_shortExit_halve (n x : ℕ) :
    shortcutStep^[n] (2 ^ n * x) = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply, pow_succ, show 2 ^ n * 2 * x = 2 * (2 ^ n * x) by ring]
    have hs (w : ℕ) : shortcutStep (2 * w) = w := by
      rw [shortcutStep, ite_eq_left (show Even (2 * w) from ⟨w, by omega⟩)]
      omega
    rw [hs, ih]

/-- Every initial depth on the sixteen-halving short exit has a smaller
positive origin. For large initial depth the origin saves seven odd inputs. -/
theorem shortcut_physicalGapTwo_shortOddExit_sixteenHalvings {H u X : ℕ} (hH : 2 ≤ H)
    (hu : 0 < u) (hodd : Odd X) (hX : 2 ^ 20 * X = 27 * (3 ^ H * u) + 11) :
    ∃ b i j : ℕ, 0 < b ∧ b < 2 ^ H * u - 1 ∧
      shortcutStep^[i] (2 ^ H * u - 1) = shortcutStep^[j] b := by
  let N := 3 ^ H * u
  let t := N / 16
  change 2 ^ 20 * X = 27 * N + 11 at hX
  have hN : N = 15 + 2 ^ 4 * t := by dsimp only [t]; norm_num at hX ⊢; omega
  have hword : shortcutStep^[4] (N - 1) = 26 + 27 * t := by
    rw [show N - 1 = 14 + 2 ^ 4 * t by rw [hN]; norm_num, shortcutIterate_add_pow,
      show shortcutStep^[4] 14 = 26 by decide, show shortcutSlope 4 14 = 27 by decide]
  have hy : 26 + 27 * t = 2 ^ 16 * X := by rw [hN] at hX; norm_num at hX ⊢; omega
  have hold : shortcutStep^[20 + H] (2 ^ H * u - 1) = X := by
    rw [iterate_add_apply shortcutStep 20 H, adaptive_odd_shift H u hu,
      show (20 : ℕ) = 16 + 4 by decide, iterate_add_apply shortcutStep 16 4]
    change shortcutStep^[16] (shortcutStep^[4] (N - 1)) = X
    rw [hword, hy, shortcutIterate_shortExit_halve]
  by_cases h : 7 < H
  · have hXi : (2 : ℤ) ^ 20 * (X : ℤ) = 3 ^ (H + 3) * (u : ℤ) + 11 := by
      dsimp only [N] at hX
      rw [pow_add]
      exact_mod_cast (show 2 ^ 20 * X = 3 ^ H * 3 ^ 3 * u + 11 by rw [hX]; ring)
    have hnew := shortcut_pureOddRestart_of_scaledOne (d := 7) (k := 3) (C := 11)
      (by omega : 7 ≤ H) hu hodd hXi (by decide) (by decide)
    have hbpos : 2 ≤ 2 ^ (H - 7) * u := by
      calc
        2 = (2 : ℕ) ^ 1 := by decide
        _ ≤ 2 ^ (H - 7) := pow_le_pow_right₀ (by decide) (by omega)
        _ ≤ _ := Nat.le_mul_of_pos_right _ hu
    have hbscale : 2 ^ H * u = 128 * (2 ^ (H - 7) * u) := by
      calc
        _ = 2 ^ ((H - 7) + 7) * u := congrArg (fun i : ℕ => 2 ^ i * u) (by omega)
        _ = _ := by rw [pow_add]; norm_num; ring
    refine ⟨2 ^ (H - 7) * u - 1, 1 + (20 + H), 1 + (20 + (H - 7)), by omega, by omega, ?_⟩
    rw [iterate_add_apply, hold, iterate_one, hnew]
  · have hNle : N ≤ 2187 * u := by
      exact Nat.mul_le_mul_right u (pow_le_pow_right₀ (by decide) (show H ≤ 7 by omega))
    have hXlt : X < u := by norm_num at hX; omega
    have hapos : u ≤ 2 ^ H * u - 1 := by
      have hh : 2 * u ≤ 2 ^ H * u :=
        Nat.mul_le_mul_right u (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (show 1 ≤ H by omega))
      omega
    exact ⟨X, 20 + H, 0, hodd.pos, hXlt.trans_le hapos, hold⟩

/-- At depth one, seven actual upper halvings either give a merger at
the parity break or return to a numerically smaller admissible pair. -/
theorem shortcutInvariant_gapTwo_depthOne_of_sevenUpperHalvings {P : ℕ → Prop}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (k : ℕ)
    (hdiv : 2 ^ 7 ∣ 27 * (9 * k + 4) - 1)
    (hsmall : ∀ w : ℕ, w < 12 * k + 5 → w % 3 = 2 → (P w ↔ P (9 * w + 2))) :
    P (12 * k + 5) ↔ P (9 * (12 * k + 5) + 2) := by
  let u := 16 * k + 7
  let b := 2 * u - 1
  obtain ⟨X, hX⟩ := hdiv
  have hXi : (2 : ℤ) ^ 11 * (X : ℤ) = 3 ^ (2 + 3) * (u : ℤ) + 11 := by
    dsimp only [u]
    push_cast
    norm_num at hX
    omega
  have hside : shortcutStep^[12] b = 3 * X + 1 := by
    exact shortcut_pureOddRestart_checkpointOne (H := 2) (d := 1) (k := 3) (C := 11)
      (by decide) (by dsimp only [u]; omega) hXi (by decide) (by decide)
  clear hXi
  have hblow : shortcutStep^[3] b = 12 * k + 5 := by
    have hb := (allOddExitTwo_endpoints (j := 1) (u := u)
      (by dsimp only [u]; omega) (by dsimp only [u]; norm_num; omega)).2
    change shortcutStep^[3] b = (3 * u) / 4 at hb
    dsimp only [u] at hb
    omega
  have hword : shortcutStep^[2] (9 * (12 * k + 5) + 2) = 27 * (9 * k + 4) - 1 := by
    rw [show 9 * (12 * k + 5) + 2 = 47 + 2 ^ 2 * (27 * k) by ring,
      shortcutIterate_add_pow, show shortcutStep^[2] 47 = 107 by decide,
      show shortcutSlope 2 47 = 9 by decide]
    omega
  have hhigh : shortcutStep^[9] (9 * (12 * k + 5) + 2) = X := by
    rw [show (9 : ℕ) = 7 + 2 by decide, iterate_add_apply, hword, hX, shortcutIterate_shortExit_halve]
  have hlabel (n x : ℕ) : P x ↔ P (shortcutStep^[n] x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
  have hl := hlabel 3 b
  have hr := hlabel 12 b
  have hu := hlabel 9 (9 * (12 * k + 5) + 2)
  rw [hblow] at hl
  rw [hside] at hr
  rw [hhigh] at hu
  suffices hm : P X ↔ P (3 * X + 1) from
    hl.symm.trans (hr.trans (hm.symm.trans hu.symm))
  by_cases hodd : Odd X
  · have hm := hp (3 * X + 1)
    rw [shortcutStep_three_mul_add_one_merge hodd] at hm
    exact (hp X).trans hm.symm
  · have he : Even X := Nat.not_odd_iff_even.mp hodd
    obtain ⟨w, hw⟩ := he
    have hwform : X = 2 * w := by simpa only [two_mul] using hw
    have hY : 27 * (9 * k + 4) - 1 = 256 * w := by
      rw [hX, hwform]
      ring
    have hwlt : w < 12 * k + 5 := by omega
    have hw3 : w % 3 = 2 := by omega
    have hwl : shortcutStep X = w := by
      rw [hwform, shortcutStep, ite_eq_left (show Even (2 * w) from ⟨w, by omega⟩)]
      omega
    have hwr : shortcutStep (3 * X + 1) = 9 * w + 2 := by
      rw [hwform, shortcutStep, ite_eq_right]
      · omega
      · rw [Nat.even_iff]
        omega
    have ha := hp X
    have hb := hp (3 * X + 1)
    rw [hwl] at ha
    rw [hwr] at hb
    exact ha.trans ((hsmall w hwlt hw3).trans hb.symm)

#print axioms shortcut_pureOddRestart_scaledCheckpoint
#print axioms shortcut_pureOddRestart_checkpointOne
#print axioms shortcut_pureOddRestart_of_scaledOne
#print axioms shortcut_physicalGapTwo_shortOddExit_sixteenHalvings
#print axioms shortcutInvariant_gapTwo_depthOne_of_sevenUpperHalvings

end CollatzConjecture
