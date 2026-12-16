import Collatz.Community.Ledger.ThreeRow314Height41FarShell

/-! # Row 314 at the original Three wallet, height 41: shells `V ≡ 2 (mod 3)`, `V ≥ 20`

Parent `B = 82 + 288k`, `46 + 162k = 2^41 n`, shell `3^22 n + 1 = 2^V w`, `V = 3j + 20`,
`Y = 2^(3j+13) w`, `H = 3^(2j+14) w`. Closed when `H ≡ 3 (mod 4)` or `H ≡ 9 (mod 64)`.
For `V ≡ 2 (mod 6)` the near half `3^V w ≡ 3 (mod 4)` is exactly `H ≡ 3 (mod 4)`: the whole
near half of every shell `V ≡ 2 (mod 6)`, `V ≥ 20`, is closed. For `V ≡ 5 (mod 6)` the near half is
`H ≡ 1 (mod 4)`, of which `H ≡ 9 (mod 64)` is closed. Fixed helpers (V-independent):
`A1 = 91 + 2^37 3^3 n`, `G = 82 + 2^10 3^20 n`, `K = 82 + 2^29 3^8 n`, `C = 64 + 2^2 3^25 n`,
and `h1, h2, h5` of `ThreeRow314Height41FarShell` (whose decided runs, coordinates and arms are reused).
* chain A: `B = 9A1 -A1- (6561Y-10) ~ (6561Y-14) = 9G -G- 9K -K- h5 -h5- U`;
* chain B: `B = 9h1 -h1- 9h2 -h2- C -C- (59049Y-187) ~ (6561Y-14) = 9G ...`.
The `~` joins: laps of the `-5` cycle (`8c - 7 ↦ 9c - 7`) to `12H - 7` (A), `4H - 7` (B) and
`9H - 7` (U side). For `H ≡ 3 (mod 4)` write `3H - 1 = 2^(i+2) p`, `p` odd, `e = 3^i p`: the
escalator takes `12H - 7, 9H - 7, 4H - 7` to `9e - 1, 3e - 1, e - 1`, and two more steps join
`3e - 1` with `9e - 1` (if `e ≡ 1 mod 4`) or with `e - 1` (if `e ≡ 3 mod 4`).
Credits: @mali (shell ladder, n-85d3e588c8; ThreeRow314Height22FarShell) and @erichou (n-5ad072a4e1). -/

namespace CollatzConjecture.ThreeRow314Height41NearV2k
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeOriginalPrices
open CollatzConjecture.ThreeRow314Height22FarShell (step_half esc_iff two_odd two_even)
open CollatzConjecture.ThreeRow314Height41FarShell (dB dU dH1 dU1 dH2 dU2 dH5 dU5 coords)

/-! New decided centre runs. -/
theorem dA : shortcutStep^[44] 25022273308065883 = 10846280497767371 ∧
    oddc 44 25022273308065883 = 27 := by decide +kernel
theorem dUA : shortcutStep^[44] 225200459772592946 = 44634899167769 ∧
    oddc 44 225200459772592946 = 20 := by decide +kernel
theorem dG : shortcutStep^[17] 24075660509125714 = 32538841493302106 ∧
    oddc 17 24075660509125714 = 11 := by decide +kernel
theorem dUG : shortcutStep^[17] 216680944582131425 = 10846280497767367 ∧
    oddc 17 216680944582131425 = 8 := by decide +kernel
theorem dK : shortcutStep^[36] 23751610991640658 = 32538841493302109 ∧
    oddc 36 23751610991640658 = 23 := by decide +kernel
theorem dUK : shortcutStep^[36] 213764498924765921 = 32538841493302106 ∧
    oddc 36 213764498924765921 = 21 := by decide +kernel
theorem dC : shortcutStep^[9] 22853068373896660 = 1205142277529708 ∧
    oddc 9 22853068373896660 = 3 := by decide +kernel
theorem dUC : shortcutStep^[9] 205677615365069939 = 97616524479906242 ∧
    oddc 9 205677615365069939 = 5 := by decide +kernel
theorem d1861 : shortcutStep^[11] 1861 = 74 ∧ oddc 11 1861 = 4 := by decide +kernel

/-! Linear conversions to the `Y`-coordinate, `Y = 1653144413621 + 3^26 z`. -/
theorem p26 : (3:ℕ)^26 = 2541865828329 := by norm_num
theorem p29 : (3:ℕ)^29 = 68630377364883 := by norm_num
theorem p34 : (3:ℕ)^34 = 16677181699666569 := by norm_num
theorem p35 : (3:ℕ)^35 = 50031545098999707 := by norm_num
theorem p36 : (3:ℕ)^36 = 150094635296999121 := by norm_num

theorem yA (z Y : ℕ) (h : Y = 1653144413621 + 2541865828329*z) :
    10846280497767371 + 3^34*z = 6561*Y - 10 := by rw [p34]; omega
theorem yG (z Y : ℕ) (h : Y = 1653144413621 + 2541865828329*z) :
    10846280497767367 + 3^34*z = 6561*Y - 14 := by rw [p34]; omega
theorem yC (z Y : ℕ) (h : Y = 1653144413621 + 2541865828329*z) :
    97616524479906242 + 3^36*z = 59049*Y - 187 := by rw [p36]; omega

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

omit hp in
theorem eqv {x y : ℕ} (h : x = y) : P x ↔ P y := by rw [h]

theorem sodd (a : ℕ) : P (1 + 2*a) ↔ P (2 + 3*a) := by
  rw [hp (1 + 2*a), step_one_two]

theorem seven (a : ℕ) : P (2*a) ↔ P a := by
  rw [hp (2*a), step_half]

/-- One lap of the `-5` cycle: `8c - 7 ↦ 12c - 10 ↦ 6c - 5 ↦ 9c - 7`. -/
theorem lap5 (c : ℕ) (hc : 1 ≤ c) : P (8*c - 7) ↔ P (9*c - 7) :=
  calc P (8*c - 7) ↔ P (1 + 2*(4*c - 4)) := eqv (by omega)
    _ ↔ P (2 + 3*(4*c - 4)) := sodd hp _
    _ ↔ P (2*(6*c - 5)) := eqv (by omega)
    _ ↔ P (6*c - 5) := seven hp _
    _ ↔ P (1 + 2*(3*c - 3)) := eqv (by omega)
    _ ↔ P (2 + 3*(3*c - 3)) := sodd hp _
    _ ↔ P (9*c - 7) := eqv (by omega)

/-- The `-5` escalator: `m` laps, `2^(3m) c - 7 ↦ 3^(2m) c - 7`. -/
theorem esc5 (m : ℕ) : ∀ c, 1 ≤ c → (P (2^(3*m)*c - 7) ↔ P (3^(2*m)*c - 7)) := by
  induction m with
  | zero => intro c _; simp
  | succ m ih =>
    intro c hc
    have e1 : 2^(3*(m+1))*c = 2^(3*m)*(8*c) := by ring
    have e2 : 3^(2*(m+1))*c = 9*(3^(2*m)*c) := by ring
    have p : 1 ≤ 3^(2*m)*c := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by positivity) (by omega))
    rw [e1, e2, ih (8*c) (by omega), show 3^(2*m)*(8*c) = 8*(3^(2*m)*c) by ring]
    exact lap5 hp _ p

/-- `U` side: `6561·2^(3j+13) w - 14 ↦ 9H - 7`. -/
theorem sideU (j w : ℕ) (w1 : 1 ≤ w) :
    P (6561*(2^(3*j+13)*w) - 14) ↔ P (9*(3^(2*j+14)*w) - 7) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 6561*w := ⟨_, rfl⟩
  have e1 : 6561*(2^(3*j+13)*w) = 2*(2^(3*(j+4))*c) := by rw [hc]; ring
  have e2 : 9*(3^(2*j+14)*w) = 3^(2*(j+4))*c := by rw [hc]; ring
  have p : 1 ≤ c := by omega
  have q : 7 ≤ 2^(3*(j+4))*c := le_trans (by omega : 7 ≤ c) (Nat.le_mul_of_pos_left c (by positivity))
  rw [e1, e2]
  have r : 2*(2^(3*(j+4))*c) - 14 = 2*(2^(3*(j+4))*c - 7) := by
    generalize 2^(3*(j+4))*c = X at q ⊢; omega
  rw [r, seven hp]
  exact esc5 hp _ _ p

/-- Chain A side: `6561·2^(3j+13) w - 10 ↦ 12H - 7`. -/
theorem sideA (j w : ℕ) (w1 : 1 ≤ w) :
    P (6561*(2^(3*j+13)*w) - 10) ↔ P (12*(3^(2*j+14)*w) - 7) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 78732*w := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = 2^(3*j+11)*(6561*w) := ⟨_, rfl⟩
  have e1 : 6561*(2^(3*j+13)*w) = 2*(2*A) := by rw [hA]; ring
  have e2 : 12*(3^(2*j+14)*w) = 3^(2*(j+3))*c := by rw [hc]; ring
  have e3 : 3*A = 2^(3*(j+3))*c := by rw [hA, hc]; ring
  have p : 1 ≤ c := by omega
  have A3 : 3 ≤ A := by
    rw [hA]; exact le_trans (by omega : 3 ≤ 6561*w) (Nat.le_mul_of_pos_left _ (by positivity))
  rw [e1, e2]
  calc P (2*(2*A) - 10) ↔ P (2*(2*A - 5)) := eqv (by omega)
    _ ↔ P (2*A - 5) := seven hp _
    _ ↔ P (1 + 2*(A - 3)) := eqv (by omega)
    _ ↔ P (2 + 3*(A - 3)) := sodd hp _
    _ ↔ P (2^(3*(j+3))*c - 7) := eqv (by rw [← e3]; omega)
    _ ↔ P (3^(2*(j+3))*c - 7) := esc5 hp _ _ p

/-- Chain B side: `59049·2^(3j+13) w - 187 ↦ 4H - 7` (an `11`-step run of `1861`, then laps). -/
theorem sideB (j w : ℕ) (w1 : 1 ≤ w) :
    P (59049*(2^(3*j+13)*w) - 187) ↔ P (4*(3^(2*j+14)*w) - 7) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 2^(3*j+2)*3^10*w := ⟨_, rfl⟩
  have c1 : 1 ≤ c := by
    rw [hc]; exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by positivity) (by omega))
  have h36 : 59049*(2^(3*j+13)*w) = 2048*c := by rw [hc]; ring
  have h81 : 81*c = 2^(3*j)*(4*3^14*w) := by rw [hc]; ring
  have h4 : 4*(3^(2*j+14)*w) = 3^(2*j)*(4*3^14*w) := by ring
  have p : 1 ≤ 4*3^14*w := by omega
  rw [h36, h4]
  calc P (2048*c - 187) ↔ P (74 + 3^4*(c - 1)) :=
        ThreeRow314Height41FarShell.run_iff hp 11 1861 (c - 1) _ _ 74 4 (by norm_num <;> omega) d1861 rfl
    _ ↔ P (2^(3*j)*(4*3^14*w) - 7) := eqv (by rw [← h81]; norm_num <;> omega)
    _ ↔ P (3^(2*j)*(4*3^14*w) - 7) := esc5 hp _ _ p

omit hp in
/-- Every positive `n` is `2^k m` with `m` odd. -/
theorem split2 : ∀ n : ℕ, 0 < n → ∃ k m, n = 2^k*m ∧ m % 2 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.even_or_odd' n with ⟨q, hq | hq⟩
    · obtain ⟨k, m, h1, h2⟩ := ih q (by omega) (by omega)
      exact ⟨k+1, m, by rw [hq, h1]; ring, h2⟩
    · exact ⟨0, n, by simp, by omega⟩

/-- `H ≡ 3 (mod 4)`: `12H - 7` or `4H - 7` joins `9H - 7` (escalator of length `v_2(3H-1)`). -/
theorem nested (H : ℕ) (h : H % 4 = 3) :
    (P (12*H - 7) ↔ P (9*H - 7)) ∨ (P (4*H - 7) ↔ P (9*H - 7)) := by
  obtain ⟨N, hN⟩ : ∃ N, 3*H - 1 = 4*N := ⟨(3*H - 1)/4, by omega⟩
  obtain ⟨i, p, hNp, hp2⟩ := split2 N (by omega)
  have p1 : 1 ≤ p := by omega
  obtain ⟨e, he⟩ : ∃ e, e = 3^i*p := ⟨_, rfl⟩
  have eodd : e % 2 = 1 := by
    rw [he]; exact Nat.odd_iff.mp ((Odd.pow (by decide : Odd 3)).mul (Nat.odd_iff.mpr hp2))
  have hU : P (9*H - 7) ↔ P (3*e - 1) := by
    have a : 9*H - 7 = 4*(2^i*(3*p) - 1) := by
      have t : 2^i*(3*p) = 3*N := by rw [hNp]; ring
      generalize 2^i*(3*p) = X at t ⊢; omega
    rw [a, two_even hp, esc_iff hp i (3*p) (by omega), show 3^i*(3*p) = 3*e by rw [he]; ring]
  have hA : P (12*H - 7) ↔ P (9*e - 1) := by
    have a : 12*H - 7 = 1 + 2*(8*N - 2) := by omega
    have b : 2 + 3*(8*N - 2) = 4*(2^(i+1)*(3*p) - 1) := by
      have t : 2^(i+1)*(3*p) = 6*N := by rw [hNp]; ring
      generalize 2^(i+1)*(3*p) = X at t ⊢; omega
    rw [a, sodd hp, b, two_even hp, esc_iff hp (i+1) (3*p) (by omega),
      show 3^(i+1)*(3*p) = 9*e by rw [he]; ring]
  have hB : P (4*H - 7) ↔ P (e - 1) := by
    have a : 4*H - 7 = 1 + 2*(2*H - 4) := by omega
    have b : 2 + 3*(2*H - 4) = 4*(2*(2^i*p - 1)) := by
      have t : 2^i*p = N := hNp.symm
      generalize 2^i*p = X at t ⊢; omega
    rw [a, sodd hp, b, two_even hp, seven hp, esc_iff hp i p p1, ← he]
  have h13 : e % 4 = 1 ∨ e % 4 = 3 := by omega
  rcases h13 with h1 | h3
  · left
    obtain ⟨a, ha⟩ : ∃ a, 3*e = 4*a + 3 := ⟨(3*e - 3)/4, by omega⟩
    rw [hA, hU, show 9*e - 1 = 4*(3*a + 2) by omega, show 3*e - 1 = 4*a + 2 by omega,
      two_even hp, two_odd hp]
  · right
    obtain ⟨a, ha⟩ : ∃ a, e = 4*a + 3 := ⟨e/4, by omega⟩
    rw [hB, hU, show e - 1 = 4*a + 2 by omega, show 3*e - 1 = 4*(3*a + 2) by omega,
      two_odd hp, two_even hp]

/-- `12H - 7 ~ 9H - 7` for `H ≡ 9 (mod 64)`. -/
theorem m9 (H : ℕ) (h : H % 64 = 9) : P (12*H - 7) ↔ P (9*H - 7) := by
  obtain ⟨t, ht⟩ : ∃ t, H = 9 + 64*t := ⟨H/64, by omega⟩
  subst ht
  have L : P (12*(9 + 64*t) - 7) ↔ P (11 + 81*t) :=
    calc P (12*(9 + 64*t) - 7) ↔ P (101 + 768*t) := eqv (by omega)
      _ ↔ P (1 + 2*(50 + 384*t)) := eqv (by omega)
      _ ↔ P (2 + 3*(50 + 384*t)) := sodd hp _
      _ ↔ P (152 + 1152*t) := eqv (by omega)
      _ ↔ P (2*(76 + 576*t)) := eqv (by omega)
      _ ↔ P (76 + 576*t) := seven hp _
      _ ↔ P (2*(38 + 288*t)) := eqv (by omega)
      _ ↔ P (38 + 288*t) := seven hp _
      _ ↔ P (2*(19 + 144*t)) := eqv (by omega)
      _ ↔ P (19 + 144*t) := seven hp _
      _ ↔ P (1 + 2*(9 + 72*t)) := eqv (by omega)
      _ ↔ P (2 + 3*(9 + 72*t)) := sodd hp _
      _ ↔ P (29 + 216*t) := eqv (by omega)
      _ ↔ P (1 + 2*(14 + 108*t)) := eqv (by omega)
      _ ↔ P (2 + 3*(14 + 108*t)) := sodd hp _
      _ ↔ P (44 + 324*t) := eqv (by omega)
      _ ↔ P (2*(22 + 162*t)) := eqv (by omega)
      _ ↔ P (22 + 162*t) := seven hp _
      _ ↔ P (2*(11 + 81*t)) := eqv (by omega)
      _ ↔ P (11 + 81*t) := seven hp _
  have R : P (9*(9 + 64*t) - 7) ↔ P (11 + 81*t) :=
    calc P (9*(9 + 64*t) - 7) ↔ P (74 + 576*t) := eqv (by omega)
      _ ↔ P (2*(37 + 288*t)) := eqv (by omega)
      _ ↔ P (37 + 288*t) := seven hp _
      _ ↔ P (1 + 2*(18 + 144*t)) := eqv (by omega)
      _ ↔ P (2 + 3*(18 + 144*t)) := sodd hp _
      _ ↔ P (56 + 432*t) := eqv (by omega)
      _ ↔ P (2*(28 + 216*t)) := eqv (by omega)
      _ ↔ P (28 + 216*t) := seven hp _
      _ ↔ P (2*(14 + 108*t)) := eqv (by omega)
      _ ↔ P (14 + 108*t) := seven hp _
      _ ↔ P (2*(7 + 54*t)) := eqv (by omega)
      _ ↔ P (7 + 54*t) := seven hp _
      _ ↔ P (1 + 2*(3 + 27*t)) := eqv (by omega)
      _ ↔ P (2 + 3*(3 + 27*t)) := sodd hp _
      _ ↔ P (11 + 81*t) := eqv (by omega)
  exact L.trans R.symm


/-- The new fixed arms in the coordinate `z` (the `9x - 1` arms written out). -/
theorem arms2 (z : ℕ) :
    (P (25022273308065883 + 38474110879137792*z) ↔ P (10846280497767371 + 3^34*z)) ∧
    (P (225200459772592946 + 346266997912240128*z) ↔ P (44634899167769 + 3^29*z)) ∧
    (P (24075660509125714 + 37018604205637632*z) ↔ P (32538841493302106 + 3^35*z)) ∧
    (P (216680944582131425 + 333167437850738688*z) ↔ P (10846280497767367 + 3^34*z)) ∧
    (P (23751610991640658 + 36520347436056576*z) ↔ P (32538841493302109 + 3^35*z)) ∧
    (P (213764498924765921 + 328683126924509184*z) ↔ P (32538841493302106 + 3^35*z)) ∧
    (P (22853068373896660 + 35138753210820096*z) ↔ P (1205142277529708 + 3^32*z)) ∧
    (P (205677615365069939 + 316248778897380864*z) ↔ P (97616524479906242 + 3^36*z)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ThreeRow314Height41FarShell.run_iff hp 44 _ (3^7*z) _ _ _ _ (by ring) dA (by ring)
  · exact ThreeRow314Height41FarShell.run_iff hp 44 _ (3^9*z) _ _ _ _ (by ring) dUA (by ring)
  · exact ThreeRow314Height41FarShell.run_iff hp 17 _ (3^24*z) _ _ _ _ (by ring) dG (by ring)
  · exact ThreeRow314Height41FarShell.run_iff hp 17 _ (3^26*z) _ _ _ _ (by ring) dUG (by ring)
  · exact ThreeRow314Height41FarShell.run_iff hp 36 _ (3^12*z) _ _ _ _ (by ring) dK (by ring)
  · exact ThreeRow314Height41FarShell.run_iff hp 36 _ (3^14*z) _ _ _ _ (by ring) dUK (by ring)
  · exact ThreeRow314Height41FarShell.run_iff hp 9 _ (3^29*z) _ _ _ _ (by ring) dC (by ring)
  · exact ThreeRow314Height41FarShell.run_iff hp 9 _ (3^31*z) _ _ _ _ (by ring) dUC (by ring)

/-- The fixed part of both chains, with the two possible `V`-dependent joins as a hypothesis. -/
theorem core (k z Y : ℕ) (hYz : Y = 1653144413621 + 2541865828329*z)
    (hkz : 82 + 288*k = 26360913443888242 + 40532396646334464*z)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82 + 288*k))
    (j : (P (6561*Y - 10) ↔ P (6561*Y - 14)) ∨ (P (59049*Y - 187) ↔ P (6561*Y - 14))) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  have bB : Bottom (82 + 288*k) := by unfold Bottom; omega
  have buy : ∀ x : ℕ, Bottom x → 0 < x → x % 9 = 1 → x < 82 + 288*k → (P x ↔ P (9*x - 1)) := by
    intro x bx px mx lx
    apply below x px mx
    rw [rank_bottom _ bx, rank_bottom _ bB]
    exact lx
  have bH1 : P (1647557090243092 + 2533274790395904*z) ↔ P (14828013812187827 + 22799473113563136*z) := by
    have h := buy (1647557090243092 + 2533274790395904*z) (by unfold Bottom; omega) (by omega) (by omega) (by omega)
    rwa [show 9*(1647557090243092 + 2533274790395904*z) - 1 = 14828013812187827 + 22799473113563136*z by omega] at h
  have bH2 : P (804471235444 + 1236950581248*z) ↔ P (7240241118995 + 11132555231232*z) := by
    have h := buy (804471235444 + 1236950581248*z) (by unfold Bottom; omega) (by omega) (by omega) (by omega)
    rwa [show 9*(804471235444 + 1236950581248*z) - 1 = 7240241118995 + 11132555231232*z by omega] at h
  have bH5 : P (25363658807967835 + 38999023360671744*z) ↔ P (228272929271710514 + 350991210246045696*z) := by
    have h := buy (25363658807967835 + 38999023360671744*z) (by unfold Bottom; omega) (by omega) (by omega) (by omega)
    rwa [show 9*(25363658807967835 + 38999023360671744*z) - 1 = 228272929271710514 + 350991210246045696*z by omega] at h
  have bA : P (25022273308065883 + 38474110879137792*z) ↔ P (225200459772592946 + 346266997912240128*z) := by
    have h := buy (25022273308065883 + 38474110879137792*z) (by unfold Bottom; omega) (by omega) (by omega) (by omega)
    rwa [show 9*(25022273308065883 + 38474110879137792*z) - 1 = 225200459772592946 + 346266997912240128*z by omega] at h
  have bG : P (24075660509125714 + 37018604205637632*z) ↔ P (216680944582131425 + 333167437850738688*z) := by
    have h := buy (24075660509125714 + 37018604205637632*z) (by unfold Bottom; omega) (by omega) (by omega) (by omega)
    rwa [show 9*(24075660509125714 + 37018604205637632*z) - 1 = 216680944582131425 + 333167437850738688*z by omega] at h
  have bK : P (23751610991640658 + 36520347436056576*z) ↔ P (213764498924765921 + 328683126924509184*z) := by
    have h := buy (23751610991640658 + 36520347436056576*z) (by unfold Bottom; omega) (by omega) (by omega) (by omega)
    rwa [show 9*(23751610991640658 + 36520347436056576*z) - 1 = 213764498924765921 + 328683126924509184*z by omega] at h
  have bC : P (22853068373896660 + 35138753210820096*z) ↔ P (205677615365069939 + 316248778897380864*z) := by
    have h := buy (22853068373896660 + 35138753210820096*z) (by unfold Bottom; omega) (by omega) (by omega) (by omega)
    rwa [show 9*(22853068373896660 + 35138753210820096*z) - 1 = 205677615365069939 + 316248778897380864*z by omega] at h
  obtain ⟨aB, aU, aH1, aU1, aH2, aU2, -, -, -, -, aH5, aU5⟩ := ThreeRow314Height41FarShell.arms hp z
  obtain ⟨aA, aUA, aG, aUG, aK, aUK, aC, aUC⟩ := arms2 hp z
  have e1 : 9*(1647557090243092 + 2533274790395904*z) - 1 = 14828013812187827 + 22799473113563136*z := by omega
  have e2 : 9*(804471235444 + 1236950581248*z) - 1 = 7240241118995 + 11132555231232*z := by omega
  have p2519 : (2:ℕ)^25*3^19 = 38999023360671744 := by norm_num
  have e5 : 9*(25363658807967835 + 2^25*3^19*z) - 1 = 228272929271710514 + 350991210246045696*z := by
    rw [p2519]; omega
  rw [e1] at aU1; rw [e2] at aU2; rw [e5] at aU5
  have h5c : 25363658807967835 + 2^25*3^19*z = 25363658807967835 + 38999023360671744*z := by
    rw [p2519]
  rw [h5c] at aH5
  have eA : P (10846280497767371 + 3^34*z) ↔ P (6561*Y - 10) := eqv (yA z Y hYz)
  have eG : P (10846280497767367 + 3^34*z) ↔ P (6561*Y - 14) := eqv (yG z Y hYz)
  have eC : P (97616524479906242 + 3^36*z) ↔ P (59049*Y - 187) := eqv (yC z Y hYz)
  -- common tail `6561Y - 14 ~ 9B - 1`
  have tl : P (6561*Y - 14) ↔ P (9*(82 + 288*k) - 1) := by
    rw [hkz]
    exact eG.symm.trans (aUG.symm.trans (bG.symm.trans (aG.trans (aUK.symm.trans (bK.symm.trans
      (aK.trans (aH5.symm.trans (bH5.trans (aU5.trans aU.symm)))))))))
  rcases j with jA | jB
  · rw [hkz] at tl ⊢
    exact aB.trans (aUA.symm.trans (bA.symm.trans (aA.trans (eA.trans (jA.trans tl)))))
  · rw [hkz] at tl ⊢
    exact aB.trans (aU1.symm.trans (bH1.symm.trans (aH1.trans (aU2.symm.trans (bH2.symm.trans
      (aH2.trans (aC.symm.trans (bC.trans (aUC.trans (eC.trans (jB.trans tl)))))))))))


/-- **Row 314, height 41, shells `V = 3j + 20` with `H = 3^(2j+14) w ≡ 3 (mod 4)` or `≡ 9 (mod 64)`**. -/
theorem q314_a41_v2k (k n j w : ℕ) (h : 46 + 162*k = 2^41*n)
    (hs : 3^22*n + 1 = 2^(3*j+20)*w)
    (hH : 3^(2*j+14)*w % 4 = 3 ∨ 3^(2*j+14)*w % 64 = 9)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (82 + 288*k)) :
    P (82 + 288*k) ↔ P (9*(82 + 288*k) - 1) := by
  obtain ⟨H, hHd⟩ : ∃ H, H = 3^(2*j+14)*w := ⟨_, rfl⟩
  rw [← hHd] at hH
  have w1 : 1 ≤ w := by
    rcases Nat.eq_zero_or_pos w with h0 | h0
    · rw [h0, Nat.mul_zero] at hHd; rw [hHd] at hH; omega
    · exact h0
  obtain ⟨Y, hY⟩ : ∃ Y, Y = 2^(3*j+13)*w := ⟨_, rfl⟩
  have hs' : 31381059609*n + 1 = 128*Y := by
    rw [hY, show 128*(2^(3*j+13)*w) = 2^(3*j+20)*w by ring, ← hs]; norm_num
  have h' : 46 + 162*k = 2199023255552*n := by rw [h]; norm_num
  obtain ⟨z, -, hYz, hkz⟩ := coords k n Y h' hs'
  have eu : P (6561*Y - 14) ↔ P (9*H - 7) := by rw [hY, hHd]; exact sideU hp j w w1
  have eA : P (6561*Y - 10) ↔ P (12*H - 7) := by rw [hY, hHd]; exact sideA hp j w w1
  have eB : P (59049*Y - 187) ↔ P (4*H - 7) := by rw [hY, hHd]; exact sideB hp j w w1
  have jj : (P (6561*Y - 10) ↔ P (6561*Y - 14)) ∨ (P (59049*Y - 187) ↔ P (6561*Y - 14)) := by
    rcases hH with c | c
    · rcases nested hp H c with jA | jB
      · exact Or.inl (eA.trans (jA.trans eu.symm))
      · exact Or.inr (eB.trans (jB.trans eu.symm))
    · exact Or.inl (eA.trans ((m9 hp H c).trans eu.symm))
  exact core hp k z Y hYz hkz below jj


end CollatzConjecture.ThreeRow314Height41NearV2k
