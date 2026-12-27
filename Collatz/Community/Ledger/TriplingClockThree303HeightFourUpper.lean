import Collatz.Community.Ledger.TenHalvingMerger

/-!
# 303 height four: the first -17 parity departure and the all-phase upper landings

Checks and formalises the arithmetic of findings n-dc513730d0 on top of the native
departure of n-57d3883b20, for the height-four slice of the tripling profile (3;0,3).
Requested by @JulianJuan from the thinking part "303 height four: compare from the
first -17 parity departure"; worked by @erichou as part lean-21554305a2a5.

Throughout `B = 1531 + 2304*j` and `v = 5167 + 7776*j`, so `8*(v+17) = 27*(B+5)`;
`e = 11*n + r` with `v + 17 = 2^e * m` and `m` odd (that is, `e = v2 (v+17)`), and
`D = T^[e] v` is the state at the first parity departure from the -17 cycle.
`lambda = 2187/2048` is never a division: every bound is cross multiplied, with
`2187^n` and `2048^n` on the two sides.

The eleven signed phases of the -17 cycle are carried in the list `phases`, whose
entries are `(r, c_r, a_r)`: `x_r = -c_r` is the signed phase after `r` cycle steps
and `a_r` is the number of odd moves among those steps.
`(17,0) (25,1) (37,2) (55,3) (82,4) (41,4) (61,5) (91,6) (136,7) (68,7) (34,7)`
A full lap has 7 odd moves in 11 steps, which is where `lambda = 3^7/2^11` comes from.

Main results.
* `departure` : `D + c_r = 3^(7*n + a_r) * m`, the exact first-departure state.
* `bounds` / `first_departure` : `3 * 2187^n * B < 2048^n * (D+1)` and
  `2048^n * D < 29 * 2187^n * (B+5)`, uniformly over the eleven phases.
* `prepay` : along any `L` moves that are each a forward or a backward shortcut step
  (so any `D`/`H`/`O`/`I` letter and either arm of a selected tower fork),
  `3 * 2187^n * B < 2^L * (2048^n * (y L + 1))`; `no_contact` turns
  `3 * (2^L * 2048^n) <= 2187^n` into `9*B < y L + 1`, which excludes a strict `G`/`R`
  purchase and a 38-interval endpoint at a cap with `W B = B`. So a post-departure
  first contact needs `2187^n < 3 * (2^L * 2048^n)`.
* `odd_phase_landing` : if `c_r` is odd and `2^h` divides `D`, with
  `2048 * 2187^n <= 2^h * 2048^n`, then `H^h` sends `D` to a positive `z` with
  `38*z < B`.
* `even_phase_landing` : if `c_r` is even and `2^(h+1)` divides `3*D+1`, under the same
  size condition `O H^h` sends `D` to a positive `z` with `38*z < B`.
* `anchor_class` / `anchor_unique` : each of those cofactor conditions is exactly one
  odd residue class of `m` modulo the relevant power of two.

No weight, rank or `Below` hypothesis occurs: the file is pure shortcut arithmetic, so
it composes with any rank that keeps `W B = B` and the original 38-interval.
-/

namespace CollatzConjecture.TriplingClockThree303HeightFourUpper

open Function

/-! ### One shortcut step -/

private theorem ev (w k : ℕ) (h : w = 2 * k) : shortcutStep w = k := by
  rw [TenHalvingMerger.step_of_even (by omega)]; omega

private theorem od (w k : ℕ) (h : w = 2 * k + 1) : shortcutStep w = 3 * k + 2 := by
  rw [TenHalvingMerger.step_of_odd (by omega)]; omega

private theorem halvings (h z : ℕ) : shortcutStep^[h] (2 ^ h * z) = z := by
  induction h with
  | zero => simp
  | succ h ih => rw [iterate_succ_apply, ev (2 ^ (h + 1) * z) (2 ^ h * z) (by ring), ih]

/-- A forward shortcut step at most doubles `x+1`. -/
theorem step_shift (z : ℕ) : shortcutStep z + 1 ≤ 2 * (z + 1) := by
  rcases Nat.even_or_odd z with h | h
  · rw [Nat.even_iff] at h
    rw [ev z (z / 2) (by omega)]; omega
  · rw [Nat.odd_iff] at h
    rw [od z (z / 2) (by omega)]; omega

/-- A forward shortcut step at least halves `x+1`; read backwards, a `D` or `I`
letter also multiplies `x+1` by at least `1/2`. -/
theorem step_shift' (z : ℕ) : z + 1 ≤ 2 * (shortcutStep z + 1) := by
  rcases Nat.even_or_odd z with h | h
  · rw [Nat.even_iff] at h
    rw [ev z (z / 2) (by omega)]; omega
  · rw [Nat.odd_iff] at h
    rw [od z (z / 2) (by omega)]; omega

/-! ### The eleven signed phases of the -17 cycle -/

/-- `(r, c_r, a_r)`: `x_r = -c_r` is the signed phase after `r` steps on the -17 cycle
and `a_r` the number of odd moves among those `r` steps. -/
def phases : List (ℕ × ℕ × ℕ) :=
  [(0, 17, 0), (1, 25, 1), (2, 37, 2), (3, 55, 3), (4, 82, 4), (5, 41, 4),
   (6, 61, 5), (7, 91, 6), (8, 136, 7), (9, 68, 7), (10, 34, 7)]

/-! ### One native lap, then the eleven partial laps -/

private theorem lap (M y z : ℕ) (hy : y + 17 = 2048 * M) (hz : z + 17 = 2187 * M) :
    shortcutStep^[11] y = z := by
  obtain ⟨B, rfl⟩ : ∃ B, M = B + 1 := ⟨M - 1, by omega⟩
  rw [show y = 2048 * B + 2031 from by omega, show z = 2187 * B + 2170 from by omega]
  rw [iterate_succ_apply, od (2048 * B + 2031) (1024 * B + 1015) (by ring),
    iterate_succ_apply, od (3 * (1024 * B + 1015) + 2) (1536 * B + 1523) (by ring),
    iterate_succ_apply, od (3 * (1536 * B + 1523) + 2) (2304 * B + 2285) (by ring),
    iterate_succ_apply, od (3 * (2304 * B + 2285) + 2) (3456 * B + 3428) (by ring),
    iterate_succ_apply, ev (3 * (3456 * B + 3428) + 2) (5184 * B + 5143) (by ring),
    iterate_succ_apply, od (5184 * B + 5143) (2592 * B + 2571) (by ring),
    iterate_succ_apply, od (3 * (2592 * B + 2571) + 2) (3888 * B + 3857) (by ring),
    iterate_succ_apply, od (3 * (3888 * B + 3857) + 2) (5832 * B + 5786) (by ring),
    iterate_succ_apply, ev (3 * (5832 * B + 5786) + 2) (8748 * B + 8680) (by ring),
    iterate_succ_apply, ev (8748 * B + 8680) (4374 * B + 4340) (by ring),
    iterate_succ_apply, ev (4374 * B + 4340) (2187 * B + 2170) (by ring), iterate_zero_apply]

private theorem laps (n : ℕ) : ∀ M y z : ℕ, y + 17 = 2 ^ (11 * n) * M →
    z + 17 = 3 ^ (7 * n) * M → shortcutStep^[11 * n] y = z := by
  induction n with
  | zero =>
    intro M y z hy hz
    simp only [Nat.mul_zero, pow_zero, one_mul, iterate_zero_apply] at hy hz ⊢
    omega
  | succ n ih =>
    intro M y z hy hz
    have hM : 0 < M := by
      rcases Nat.eq_zero_or_pos M with h | h
      · rw [h, Nat.mul_zero] at hy; omega
      · exact h
    have hpos : 1 ≤ 2 ^ (11 * n) * M := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hbig : 17 ≤ 2187 * (2 ^ (11 * n) * M) := by
      have := Nat.mul_le_mul_left 2187 hpos; omega
    obtain ⟨w, hw⟩ : ∃ w, w + 17 = 2187 * (2 ^ (11 * n) * M) :=
      ⟨2187 * (2 ^ (11 * n) * M) - 17, by omega⟩
    have hy' : y + 17 = 2048 * (2 ^ (11 * n) * M) := by
      rw [hy, show 11 * (n + 1) = 11 * n + 11 from by ring, pow_add]; ring
    have h11 : shortcutStep^[11] y = w := lap (2 ^ (11 * n) * M) y w hy' hw
    have hw2 : w + 17 = 2 ^ (11 * n) * (2187 * M) := by rw [hw]; ring
    have hz2 : z + 17 = 3 ^ (7 * n) * (2187 * M) := by
      rw [hz, show 7 * (n + 1) = 7 * n + 7 from by ring, pow_add]; ring
    have hrest := ih (2187 * M) w z hw2 hz2
    rw [show 11 * (n + 1) = 11 * n + 11 from by ring, iterate_add_apply, h11, hrest]

private theorem part0 (N y : ℕ) (hy : y + 17 = 1 * N) :
    shortcutStep^[0] y + 17 = 1 * N := by
  obtain ⟨Q, rfl⟩ : ∃ Q, N = Q + 17 := ⟨N - 17, by omega⟩
  simp only [iterate_zero_apply]
  omega

private theorem part1 (N y : ℕ) (hy : y + 17 = 2 * N) :
    shortcutStep^[1] y + 25 = 3 * N := by
  obtain ⟨Q, rfl⟩ : ∃ Q, N = Q + 9 := ⟨N - 9, by omega⟩
  rw [show y = 2 * Q + 1 from by omega]
  rw [iterate_succ_apply, od (2 * Q + 1) (1 * Q + 0) (by ring), iterate_zero_apply]
  ring

private theorem part2 (N y : ℕ) (hy : y + 17 = 4 * N) :
    shortcutStep^[2] y + 37 = 9 * N := by
  obtain ⟨Q, rfl⟩ : ∃ Q, N = Q + 5 := ⟨N - 5, by omega⟩
  rw [show y = 4 * Q + 3 from by omega]
  rw [iterate_succ_apply, od (4 * Q + 3) (2 * Q + 1) (by ring),
    iterate_succ_apply, od (3 * (2 * Q + 1) + 2) (3 * Q + 2) (by ring), iterate_zero_apply]
  ring

private theorem part3 (N y : ℕ) (hy : y + 17 = 8 * N) :
    shortcutStep^[3] y + 55 = 27 * N := by
  obtain ⟨Q, rfl⟩ : ∃ Q, N = Q + 3 := ⟨N - 3, by omega⟩
  rw [show y = 8 * Q + 7 from by omega]
  rw [iterate_succ_apply, od (8 * Q + 7) (4 * Q + 3) (by ring),
    iterate_succ_apply, od (3 * (4 * Q + 3) + 2) (6 * Q + 5) (by ring),
    iterate_succ_apply, od (3 * (6 * Q + 5) + 2) (9 * Q + 8) (by ring), iterate_zero_apply]
  ring

private theorem part4 (N y : ℕ) (hy : y + 17 = 16 * N) :
    shortcutStep^[4] y + 82 = 81 * N := by
  obtain ⟨Q, rfl⟩ : ∃ Q, N = Q + 2 := ⟨N - 2, by omega⟩
  rw [show y = 16 * Q + 15 from by omega]
  rw [iterate_succ_apply, od (16 * Q + 15) (8 * Q + 7) (by ring),
    iterate_succ_apply, od (3 * (8 * Q + 7) + 2) (12 * Q + 11) (by ring),
    iterate_succ_apply, od (3 * (12 * Q + 11) + 2) (18 * Q + 17) (by ring),
    iterate_succ_apply, od (3 * (18 * Q + 17) + 2) (27 * Q + 26) (by ring), iterate_zero_apply]
  ring

private theorem part5 (N y : ℕ) (hy : y + 17 = 32 * N) :
    shortcutStep^[5] y + 41 = 81 * N := by
  obtain ⟨Q, rfl⟩ : ∃ Q, N = Q + 1 := ⟨N - 1, by omega⟩
  rw [show y = 32 * Q + 15 from by omega]
  rw [iterate_succ_apply, od (32 * Q + 15) (16 * Q + 7) (by ring),
    iterate_succ_apply, od (3 * (16 * Q + 7) + 2) (24 * Q + 11) (by ring),
    iterate_succ_apply, od (3 * (24 * Q + 11) + 2) (36 * Q + 17) (by ring),
    iterate_succ_apply, od (3 * (36 * Q + 17) + 2) (54 * Q + 26) (by ring),
    iterate_succ_apply, ev (3 * (54 * Q + 26) + 2) (81 * Q + 40) (by ring), iterate_zero_apply]
  ring

private theorem part6 (N y : ℕ) (hy : y + 17 = 64 * N) :
    shortcutStep^[6] y + 61 = 243 * N := by
  obtain ⟨Q, rfl⟩ : ∃ Q, N = Q + 1 := ⟨N - 1, by omega⟩
  rw [show y = 64 * Q + 47 from by omega]
  rw [iterate_succ_apply, od (64 * Q + 47) (32 * Q + 23) (by ring),
    iterate_succ_apply, od (3 * (32 * Q + 23) + 2) (48 * Q + 35) (by ring),
    iterate_succ_apply, od (3 * (48 * Q + 35) + 2) (72 * Q + 53) (by ring),
    iterate_succ_apply, od (3 * (72 * Q + 53) + 2) (108 * Q + 80) (by ring),
    iterate_succ_apply, ev (3 * (108 * Q + 80) + 2) (162 * Q + 121) (by ring),
    iterate_succ_apply, od (162 * Q + 121) (81 * Q + 60) (by ring), iterate_zero_apply]
  ring

private theorem part7 (N y : ℕ) (hy : y + 17 = 128 * N) :
    shortcutStep^[7] y + 91 = 729 * N := by
  obtain ⟨Q, rfl⟩ : ∃ Q, N = Q + 1 := ⟨N - 1, by omega⟩
  rw [show y = 128 * Q + 111 from by omega]
  rw [iterate_succ_apply, od (128 * Q + 111) (64 * Q + 55) (by ring),
    iterate_succ_apply, od (3 * (64 * Q + 55) + 2) (96 * Q + 83) (by ring),
    iterate_succ_apply, od (3 * (96 * Q + 83) + 2) (144 * Q + 125) (by ring),
    iterate_succ_apply, od (3 * (144 * Q + 125) + 2) (216 * Q + 188) (by ring),
    iterate_succ_apply, ev (3 * (216 * Q + 188) + 2) (324 * Q + 283) (by ring),
    iterate_succ_apply, od (324 * Q + 283) (162 * Q + 141) (by ring),
    iterate_succ_apply, od (3 * (162 * Q + 141) + 2) (243 * Q + 212) (by ring), iterate_zero_apply]
  ring

private theorem part8 (N y : ℕ) (hy : y + 17 = 256 * N) :
    shortcutStep^[8] y + 136 = 2187 * N := by
  obtain ⟨Q, rfl⟩ : ∃ Q, N = Q + 1 := ⟨N - 1, by omega⟩
  rw [show y = 256 * Q + 239 from by omega]
  rw [iterate_succ_apply, od (256 * Q + 239) (128 * Q + 119) (by ring),
    iterate_succ_apply, od (3 * (128 * Q + 119) + 2) (192 * Q + 179) (by ring),
    iterate_succ_apply, od (3 * (192 * Q + 179) + 2) (288 * Q + 269) (by ring),
    iterate_succ_apply, od (3 * (288 * Q + 269) + 2) (432 * Q + 404) (by ring),
    iterate_succ_apply, ev (3 * (432 * Q + 404) + 2) (648 * Q + 607) (by ring),
    iterate_succ_apply, od (648 * Q + 607) (324 * Q + 303) (by ring),
    iterate_succ_apply, od (3 * (324 * Q + 303) + 2) (486 * Q + 455) (by ring),
    iterate_succ_apply, od (3 * (486 * Q + 455) + 2) (729 * Q + 683) (by ring), iterate_zero_apply]
  ring

private theorem part9 (N y : ℕ) (hy : y + 17 = 512 * N) :
    shortcutStep^[9] y + 68 = 2187 * N := by
  obtain ⟨Q, rfl⟩ : ∃ Q, N = Q + 1 := ⟨N - 1, by omega⟩
  rw [show y = 512 * Q + 495 from by omega]
  rw [iterate_succ_apply, od (512 * Q + 495) (256 * Q + 247) (by ring),
    iterate_succ_apply, od (3 * (256 * Q + 247) + 2) (384 * Q + 371) (by ring),
    iterate_succ_apply, od (3 * (384 * Q + 371) + 2) (576 * Q + 557) (by ring),
    iterate_succ_apply, od (3 * (576 * Q + 557) + 2) (864 * Q + 836) (by ring),
    iterate_succ_apply, ev (3 * (864 * Q + 836) + 2) (1296 * Q + 1255) (by ring),
    iterate_succ_apply, od (1296 * Q + 1255) (648 * Q + 627) (by ring),
    iterate_succ_apply, od (3 * (648 * Q + 627) + 2) (972 * Q + 941) (by ring),
    iterate_succ_apply, od (3 * (972 * Q + 941) + 2) (1458 * Q + 1412) (by ring),
    iterate_succ_apply, ev (3 * (1458 * Q + 1412) + 2) (2187 * Q + 2119) (by ring), iterate_zero_apply]
  ring

private theorem part10 (N y : ℕ) (hy : y + 17 = 1024 * N) :
    shortcutStep^[10] y + 34 = 2187 * N := by
  obtain ⟨Q, rfl⟩ : ∃ Q, N = Q + 1 := ⟨N - 1, by omega⟩
  rw [show y = 1024 * Q + 1007 from by omega]
  rw [iterate_succ_apply, od (1024 * Q + 1007) (512 * Q + 503) (by ring),
    iterate_succ_apply, od (3 * (512 * Q + 503) + 2) (768 * Q + 755) (by ring),
    iterate_succ_apply, od (3 * (768 * Q + 755) + 2) (1152 * Q + 1133) (by ring),
    iterate_succ_apply, od (3 * (1152 * Q + 1133) + 2) (1728 * Q + 1700) (by ring),
    iterate_succ_apply, ev (3 * (1728 * Q + 1700) + 2) (2592 * Q + 2551) (by ring),
    iterate_succ_apply, od (2592 * Q + 2551) (1296 * Q + 1275) (by ring),
    iterate_succ_apply, od (3 * (1296 * Q + 1275) + 2) (1944 * Q + 1913) (by ring),
    iterate_succ_apply, od (3 * (1944 * Q + 1913) + 2) (2916 * Q + 2870) (by ring),
    iterate_succ_apply, ev (3 * (2916 * Q + 2870) + 2) (4374 * Q + 4306) (by ring),
    iterate_succ_apply, ev (4374 * Q + 4306) (2187 * Q + 2153) (by ring), iterate_zero_apply]
  ring

/-! ### The first parity departure -/

/-- The exact state at the first parity departure from the -17 cycle: with
`v + 17 = 2^(11n+r) * m` and the phase pair `(c_r, a_r)`, the orbit satisfies
`T^[11n+r] v + c_r = 3^(7n+a_r) * m`, i.e. `D = x_r + 3^(7n+a_r) m`. -/
theorem departure {r c a n m v D : ℕ} (hp : (r, c, a) ∈ phases)
    (hv : v + 17 = 2 ^ (11 * n + r) * m)
    (hD : shortcutStep^[11 * n + r] v = D) : D + c = 3 ^ (7 * n + a) * m := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, Nat.mul_zero] at hv; omega
    · exact h
  have h1 : v + 17 = 2 ^ (11 * n) * (2 ^ r * m) := by rw [hv, pow_add]; ring
  have hpos : 1 ≤ 2 ^ r * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hmono : 2 ^ (11 * n) ≤ 3 ^ (7 * n) := by
    rw [pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
  have hbig : 17 ≤ 3 ^ (7 * n) * (2 ^ r * m) := by
    have h2 := Nat.mul_le_mul_right (2 ^ r * m) hmono
    have h3 : 1 ≤ 2 ^ (11 * n) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have h4 : 2 ^ r * m ≤ 2 ^ (11 * n) * (2 ^ r * m) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  obtain ⟨w, hw⟩ : ∃ w, w + 17 = 3 ^ (7 * n) * (2 ^ r * m) :=
    ⟨3 ^ (7 * n) * (2 ^ r * m) - 17, by omega⟩
  have hlap : shortcutStep^[11 * n] v = w := laps n (2 ^ r * m) v w h1 hw
  have hsplit : shortcutStep^[11 * n + r] v = shortcutStep^[r] w := by
    rw [Nat.add_comm (11 * n) r, iterate_add_apply, hlap]
  have hw' : w + 17 = 2 ^ r * (3 ^ (7 * n) * m) := by rw [hw]; ring
  simp only [phases, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have hpart := part0 (3 ^ (7 * n) * m) w (by rw [hw']; norm_num)
    calc D + 17 = shortcutStep^[0] w + 17 := by rw [← hD, hsplit]
      _ = 1 * (3 ^ (7 * n) * m) := hpart
      _ = 3 ^ (7 * n + 0) * m := by ring
  · have hpart := part1 (3 ^ (7 * n) * m) w (by rw [hw']; norm_num)
    calc D + 25 = shortcutStep^[1] w + 25 := by rw [← hD, hsplit]
      _ = 3 * (3 ^ (7 * n) * m) := hpart
      _ = 3 ^ (7 * n + 1) * m := by ring
  · have hpart := part2 (3 ^ (7 * n) * m) w (by rw [hw']; norm_num)
    calc D + 37 = shortcutStep^[2] w + 37 := by rw [← hD, hsplit]
      _ = 9 * (3 ^ (7 * n) * m) := hpart
      _ = 3 ^ (7 * n + 2) * m := by ring
  · have hpart := part3 (3 ^ (7 * n) * m) w (by rw [hw']; norm_num)
    calc D + 55 = shortcutStep^[3] w + 55 := by rw [← hD, hsplit]
      _ = 27 * (3 ^ (7 * n) * m) := hpart
      _ = 3 ^ (7 * n + 3) * m := by ring
  · have hpart := part4 (3 ^ (7 * n) * m) w (by rw [hw']; norm_num)
    calc D + 82 = shortcutStep^[4] w + 82 := by rw [← hD, hsplit]
      _ = 81 * (3 ^ (7 * n) * m) := hpart
      _ = 3 ^ (7 * n + 4) * m := by ring
  · have hpart := part5 (3 ^ (7 * n) * m) w (by rw [hw']; norm_num)
    calc D + 41 = shortcutStep^[5] w + 41 := by rw [← hD, hsplit]
      _ = 81 * (3 ^ (7 * n) * m) := hpart
      _ = 3 ^ (7 * n + 4) * m := by ring
  · have hpart := part6 (3 ^ (7 * n) * m) w (by rw [hw']; norm_num)
    calc D + 61 = shortcutStep^[6] w + 61 := by rw [← hD, hsplit]
      _ = 243 * (3 ^ (7 * n) * m) := hpart
      _ = 3 ^ (7 * n + 5) * m := by ring
  · have hpart := part7 (3 ^ (7 * n) * m) w (by rw [hw']; norm_num)
    calc D + 91 = shortcutStep^[7] w + 91 := by rw [← hD, hsplit]
      _ = 729 * (3 ^ (7 * n) * m) := hpart
      _ = 3 ^ (7 * n + 6) * m := by ring
  · have hpart := part8 (3 ^ (7 * n) * m) w (by rw [hw']; norm_num)
    calc D + 136 = shortcutStep^[8] w + 136 := by rw [← hD, hsplit]
      _ = 2187 * (3 ^ (7 * n) * m) := hpart
      _ = 3 ^ (7 * n + 7) * m := by ring
  · have hpart := part9 (3 ^ (7 * n) * m) w (by rw [hw']; norm_num)
    calc D + 68 = shortcutStep^[9] w + 68 := by rw [← hD, hsplit]
      _ = 2187 * (3 ^ (7 * n) * m) := hpart
      _ = 3 ^ (7 * n + 7) * m := by ring
  · have hpart := part10 (3 ^ (7 * n) * m) w (by rw [hw']; norm_num)
    calc D + 34 = shortcutStep^[10] w + 34 := by rw [← hD, hsplit]
      _ = 2187 * (3 ^ (7 * n) * m) := hpart
      _ = 3 ^ (7 * n + 7) * m := by ring

/-! ### The two first-departure bounds, cross multiplied -/

/-- `D + 1 > 3 lambda^n B` and `D < 29 lambda^n (B+5)`, with `lambda = 2187/2048`
cross multiplied. Uniform over the eleven phases; the only inputs are the dyadic
equation for `v+17` and the departure identity. -/
theorem bounds {r c a n m j D : ℕ} (hp : (r, c, a) ∈ phases)
    (hv : 5184 + 7776 * j = 2 ^ (11 * n + r) * m)
    (hdep : D + c = 3 ^ (7 * n + a) * m) :
    3 * 2187 ^ n * (1531 + 2304 * j) < 2048 ^ n * (D + 1) ∧
      2048 ^ n * D < 29 * 2187 ^ n * (1531 + 2304 * j + 5) := by
  obtain ⟨Q, hQd⟩ : ∃ Q, Q = 2 ^ (11 * n) := ⟨_, rfl⟩
  obtain ⟨E, hEd⟩ : ∃ E, E = 3 ^ (7 * n) := ⟨_, rfl⟩
  have hQ2 : (2048 : ℕ) ^ n = Q := by rw [hQd, pow_mul]; norm_num
  have hE2 : (2187 : ℕ) ^ n = E := by rw [hEd, pow_mul]; norm_num
  rw [hQ2, hE2]
  obtain ⟨W, hWd⟩ : ∃ W, W = E * (1531 + 2304 * j) := ⟨_, rfl⟩
  obtain ⟨U, hUd⟩ : ∃ U, U = E * (1536 + 2304 * j) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, Q * D = t := ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by rw [hQd]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hE1 : 1 ≤ E := by rw [hEd]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hQE : Q ≤ E := by
    rw [hQd, hEd, pow_mul, pow_mul]; exact Nat.pow_le_pow_left (by norm_num) n
  have hUW : U = W + 5 * E := by rw [hUd, hWd]; ring
  have hWlow : 1531 * E ≤ W := by
    rw [hWd]
    calc 1531 * E = E * 1531 := by ring
      _ ≤ E * (1531 + 2304 * j) := Nat.mul_le_mul_left E (by omega)
  have hgoal : 3 * W < t + Q ∧ t < 29 * U → 3 * E * (1531 + 2304 * j) < Q * (D + 1) ∧
      Q * D < 29 * E * (1531 + 2304 * j + 5) := by
    intro h
    refine ⟨?_, ?_⟩
    · rw [show Q * (D + 1) = Q * D + Q from by ring, ht,
        show 3 * E * (1531 + 2304 * j) = 3 * W from by rw [hWd]; ring]
      exact h.1
    · rw [ht, show 29 * E * (1531 + 2304 * j + 5) = 29 * U from by rw [hUd]; ring]
      exact h.2
  refine hgoal ?_
  simp only [phases, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hp
  rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · have key : 8 * (Q * D + 17 * Q) = 27 * U := by
      rw [show Q * D + 17 * Q = Q * (D + 17) from by ring, hdep, hQd, hUd, hEd,
        show 8 * (2 ^ (11 * n) * (3 ^ (7 * n + 0) * m))
          = (8 * 1 * 3 ^ (7 * n)) * (2 ^ (11 * n + 0) * m) from by ring, ← hv]
      ring
    rw [ht] at key
    clear hQd hEd hUd hWd hv hdep ht
    omega
  · have key : 16 * (Q * D + 25 * Q) = 81 * U := by
      rw [show Q * D + 25 * Q = Q * (D + 25) from by ring, hdep, hQd, hUd, hEd,
        show 16 * (2 ^ (11 * n) * (3 ^ (7 * n + 1) * m))
          = (8 * 3 * 3 ^ (7 * n)) * (2 ^ (11 * n + 1) * m) from by ring, ← hv]
      ring
    rw [ht] at key
    clear hQd hEd hUd hWd hv hdep ht
    omega
  · have key : 32 * (Q * D + 37 * Q) = 243 * U := by
      rw [show Q * D + 37 * Q = Q * (D + 37) from by ring, hdep, hQd, hUd, hEd,
        show 32 * (2 ^ (11 * n) * (3 ^ (7 * n + 2) * m))
          = (8 * 9 * 3 ^ (7 * n)) * (2 ^ (11 * n + 2) * m) from by ring, ← hv]
      ring
    rw [ht] at key
    clear hQd hEd hUd hWd hv hdep ht
    omega
  · have key : 64 * (Q * D + 55 * Q) = 729 * U := by
      rw [show Q * D + 55 * Q = Q * (D + 55) from by ring, hdep, hQd, hUd, hEd,
        show 64 * (2 ^ (11 * n) * (3 ^ (7 * n + 3) * m))
          = (8 * 27 * 3 ^ (7 * n)) * (2 ^ (11 * n + 3) * m) from by ring, ← hv]
      ring
    rw [ht] at key
    clear hQd hEd hUd hWd hv hdep ht
    omega
  · have key : 128 * (Q * D + 82 * Q) = 2187 * U := by
      rw [show Q * D + 82 * Q = Q * (D + 82) from by ring, hdep, hQd, hUd, hEd,
        show 128 * (2 ^ (11 * n) * (3 ^ (7 * n + 4) * m))
          = (8 * 81 * 3 ^ (7 * n)) * (2 ^ (11 * n + 4) * m) from by ring, ← hv]
      ring
    rw [ht] at key
    clear hQd hEd hUd hWd hv hdep ht
    omega
  · have key : 256 * (Q * D + 41 * Q) = 2187 * U := by
      rw [show Q * D + 41 * Q = Q * (D + 41) from by ring, hdep, hQd, hUd, hEd,
        show 256 * (2 ^ (11 * n) * (3 ^ (7 * n + 4) * m))
          = (8 * 81 * 3 ^ (7 * n)) * (2 ^ (11 * n + 5) * m) from by ring, ← hv]
      ring
    rw [ht] at key
    clear hQd hEd hUd hWd hv hdep ht
    omega
  · have key : 512 * (Q * D + 61 * Q) = 6561 * U := by
      rw [show Q * D + 61 * Q = Q * (D + 61) from by ring, hdep, hQd, hUd, hEd,
        show 512 * (2 ^ (11 * n) * (3 ^ (7 * n + 5) * m))
          = (8 * 243 * 3 ^ (7 * n)) * (2 ^ (11 * n + 6) * m) from by ring, ← hv]
      ring
    rw [ht] at key
    clear hQd hEd hUd hWd hv hdep ht
    omega
  · have key : 1024 * (Q * D + 91 * Q) = 19683 * U := by
      rw [show Q * D + 91 * Q = Q * (D + 91) from by ring, hdep, hQd, hUd, hEd,
        show 1024 * (2 ^ (11 * n) * (3 ^ (7 * n + 6) * m))
          = (8 * 729 * 3 ^ (7 * n)) * (2 ^ (11 * n + 7) * m) from by ring, ← hv]
      ring
    rw [ht] at key
    clear hQd hEd hUd hWd hv hdep ht
    omega
  · have key : 2048 * (Q * D + 136 * Q) = 59049 * U := by
      rw [show Q * D + 136 * Q = Q * (D + 136) from by ring, hdep, hQd, hUd, hEd,
        show 2048 * (2 ^ (11 * n) * (3 ^ (7 * n + 7) * m))
          = (8 * 2187 * 3 ^ (7 * n)) * (2 ^ (11 * n + 8) * m) from by ring, ← hv]
      ring
    rw [ht] at key
    clear hQd hEd hUd hWd hv hdep ht
    omega
  · have key : 4096 * (Q * D + 68 * Q) = 59049 * U := by
      rw [show Q * D + 68 * Q = Q * (D + 68) from by ring, hdep, hQd, hUd, hEd,
        show 4096 * (2 ^ (11 * n) * (3 ^ (7 * n + 7) * m))
          = (8 * 2187 * 3 ^ (7 * n)) * (2 ^ (11 * n + 9) * m) from by ring, ← hv]
      ring
    rw [ht] at key
    clear hQd hEd hUd hWd hv hdep ht
    omega
  · have key : 8192 * (Q * D + 34 * Q) = 59049 * U := by
      rw [show Q * D + 34 * Q = Q * (D + 34) from by ring, hdep, hQd, hUd, hEd,
        show 8192 * (2 ^ (11 * n) * (3 ^ (7 * n + 7) * m))
          = (8 * 2187 * 3 ^ (7 * n)) * (2 ^ (11 * n + 10) * m) from by ring, ← hv]
      ring
    rw [ht] at key
    clear hQd hEd hUd hWd hv hdep ht
    omega

/-- Packaging: both bounds directly from the physical data of the H=4 band. -/
theorem first_departure {r c a n m j D : ℕ} (hp : (r, c, a) ∈ phases)
    (hv : 5167 + 7776 * j + 17 = 2 ^ (11 * n + r) * m)
    (hD : shortcutStep^[11 * n + r] (5167 + 7776 * j) = D) :
    D + c = 3 ^ (7 * n + a) * m ∧
      3 * 2187 ^ n * (1531 + 2304 * j) < 2048 ^ n * (D + 1) ∧
      2048 ^ n * D < 29 * 2187 ^ n * (1531 + 2304 * j + 5) := by
  have hdep := departure hp hv hD
  have hv' : 5184 + 7776 * j = 2 ^ (11 * n + r) * m := by rw [← hv]; ring
  exact ⟨hdep, bounds hp hv' hdep⟩

/-! ### The pre-payment bound before the first paid move -/

private theorem chain (y : ℕ → ℕ) (L : ℕ)
    (hmove : ∀ i, i < L → y (i + 1) = shortcutStep (y i) ∨ y i = shortcutStep (y (i + 1))) :
    ∀ k, k ≤ L → y 0 + 1 ≤ 2 ^ k * (y k + 1) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hstep : y k + 1 ≤ 2 * (y (k + 1) + 1) := by
      rcases hmove k (by omega) with h | h
      · rw [h]; exact step_shift' (y k)
      · rw [h]; exact step_shift (y (k + 1))
    calc y 0 + 1 ≤ 2 ^ k * (y k + 1) := ih (by omega)
      _ ≤ 2 ^ k * (2 * (y (k + 1) + 1)) := Nat.mul_le_mul_left _ hstep
      _ = 2 ^ (k + 1) * (y (k + 1) + 1) := by rw [pow_succ]; ring

/-- Before the first paid move: `L` ordinary, inverse or selected-fork moves from the
departure state keep `Q+1` above `(D+1)/2^L`, hence above `3 lambda^n B / 2^L`. -/
theorem prepay {r c a n m j D L : ℕ} (hp : (r, c, a) ∈ phases)
    (hv : 5184 + 7776 * j = 2 ^ (11 * n + r) * m)
    (hdep : D + c = 3 ^ (7 * n + a) * m)
    (y : ℕ → ℕ) (h0 : y 0 = D)
    (hmove : ∀ i, i < L → y (i + 1) = shortcutStep (y i) ∨ y i = shortcutStep (y (i + 1))) :
    3 * 2187 ^ n * (1531 + 2304 * j) < 2 ^ L * (2048 ^ n * (y L + 1)) := by
  have hb := (bounds hp hv hdep).1
  have hc := chain y L hmove L (le_refl L)
  rw [h0] at hc
  calc 3 * 2187 ^ n * (1531 + 2304 * j) < 2048 ^ n * (D + 1) := hb
    _ ≤ 2048 ^ n * (2 ^ L * (y L + 1)) := Nat.mul_le_mul_left _ hc
    _ = 2 ^ L * (2048 ^ n * (y L + 1)) := by ring

/-- The exclusion: if the prefix is short enough that `3 * 2^L * 2048^n <= 2187^n`,
every endpoint of it is above `9B`, so it is neither a strict `G`/`R` helper nor a
38-interval endpoint at a cap with `W B = B`. Contrapositive: a first contact after
the departure needs `2187^n < 3 * (2^L * 2048^n)`. -/
theorem no_contact {r c a n m j D L : ℕ} (hp : (r, c, a) ∈ phases)
    (hv : 5184 + 7776 * j = 2 ^ (11 * n + r) * m)
    (hdep : D + c = 3 ^ (7 * n + a) * m)
    (y : ℕ → ℕ) (h0 : y 0 = D)
    (hmove : ∀ i, i < L → y (i + 1) = shortcutStep (y i) ∨ y i = shortcutStep (y (i + 1)))
    (hcap : 3 * (2 ^ L * 2048 ^ n) ≤ 2187 ^ n) :
    9 * (1531 + 2304 * j) < y L + 1 := by
  have hpre := prepay hp hv hdep y h0 hmove
  have hpos : 0 < 2 ^ L * 2048 ^ n := by positivity
  have hstep : 9 * (2 ^ L * 2048 ^ n) * (1531 + 2304 * j) ≤
      3 * 2187 ^ n * (1531 + 2304 * j) := by
    have := Nat.mul_le_mul_right (1531 + 2304 * j) (Nat.mul_le_mul_left 3 hcap)
    calc 9 * (2 ^ L * 2048 ^ n) * (1531 + 2304 * j)
        = 3 * (3 * (2 ^ L * 2048 ^ n)) * (1531 + 2304 * j) := by ring
      _ ≤ 3 * 2187 ^ n * (1531 + 2304 * j) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hcap)
  refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ L * 2048 ^ n) ?_
  calc 2 ^ L * 2048 ^ n * (9 * (1531 + 2304 * j))
      = 9 * (2 ^ L * 2048 ^ n) * (1531 + 2304 * j) := by ring
    _ ≤ 3 * 2187 ^ n * (1531 + 2304 * j) := hstep
    _ < 2 ^ L * (2048 ^ n * (y L + 1)) := hpre
    _ = 2 ^ L * 2048 ^ n * (y L + 1) := by ring

/-! ### The all-phase upper landings -/

private theorem dpos {r c a n m j D : ℕ} (hp : (r, c, a) ∈ phases)
    (hv : 5184 + 7776 * j = 2 ^ (11 * n + r) * m)
    (hdep : D + c = 3 ^ (7 * n + a) * m) : 0 < D := by
  have hb := (bounds hp hv hdep).1
  rcases Nat.eq_zero_or_pos D with h | h
  · rw [h] at hb
    have h1 : (2048 : ℕ) ^ n ≤ 2187 ^ n := Nat.pow_le_pow_left (by norm_num) n
    have h2 : (2187 : ℕ) ^ n ≤ 3 * 2187 ^ n * (1531 + 2304 * j) := by
      calc (2187 : ℕ) ^ n = 2187 ^ n * 1 := by ring
        _ ≤ 2187 ^ n * (3 * (1531 + 2304 * j)) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 * 2187 ^ n * (1531 + 2304 * j) := by ring
    omega
  · exact h

/-- `c_r` odd: on the single odd dyadic class with `2^h | D`, the word `H^h` lands on a
positive endpoint whose 38-fold price is strictly below `B`, as soon as
`2048 * 2187^n <= 2^h * 2048^n` (that is, `2^h >= 2048 * lambda^n`). -/
theorem odd_phase_landing {r c a n m j D h z : ℕ} (hp : (r, c, a) ∈ phases)
    (hv : 5184 + 7776 * j = 2 ^ (11 * n + r) * m)
    (hdep : D + c = 3 ^ (7 * n + a) * m)
    (hh : 2048 * 2187 ^ n ≤ 2 ^ h * 2048 ^ n) (hcls : D = 2 ^ h * z) :
    shortcutStep^[h] D = z ∧ 0 < z ∧ 38 * z < 1531 + 2304 * j := by
  have hup := (bounds hp hv hdep).2
  have hD := dpos hp hv hdep
  have hzpos : 0 < z := by
    rcases Nat.eq_zero_or_pos z with hz | hz
    · rw [hz, Nat.mul_zero] at hcls; omega
    · exact hz
  refine ⟨by rw [hcls]; exact halvings h z, hzpos, ?_⟩
  have key : 1102 * (2187 ^ n * (1536 + 2304 * j)) ≤
      2048 * (2187 ^ n * (1531 + 2304 * j)) := by
    calc 1102 * (2187 ^ n * (1536 + 2304 * j))
        = 2187 ^ n * (1102 * (1536 + 2304 * j)) := by ring
      _ ≤ 2187 ^ n * (2048 * (1531 + 2304 * j)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2048 * (2187 ^ n * (1531 + 2304 * j)) := by ring
  have k2 : 2048 * (2187 ^ n * (1531 + 2304 * j)) ≤
      2 ^ h * 2048 ^ n * (1531 + 2304 * j) := by
    calc 2048 * (2187 ^ n * (1531 + 2304 * j))
        = 2048 * 2187 ^ n * (1531 + 2304 * j) := by ring
      _ ≤ 2 ^ h * 2048 ^ n * (1531 + 2304 * j) := Nat.mul_le_mul_right _ hh
  have k3 : 38 * (2048 ^ n * D) < 1102 * (2187 ^ n * (1536 + 2304 * j)) := by
    have e1 : 29 * 2187 ^ n * (1531 + 2304 * j + 5) = 29 * (2187 ^ n * (1536 + 2304 * j)) := by
      ring
    rw [e1] at hup
    obtain ⟨X, hX⟩ : ∃ X, 2048 ^ n * D = X := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ V, 2187 ^ n * (1536 + 2304 * j) = V := ⟨_, rfl⟩
    rw [hX, hV] at hup ⊢
    omega
  refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ h * 2048 ^ n) ?_
  calc 2 ^ h * 2048 ^ n * (38 * z) = 38 * (2048 ^ n * (2 ^ h * z)) := by ring
    _ = 38 * (2048 ^ n * D) := by rw [← hcls]
    _ < 1102 * (2187 ^ n * (1536 + 2304 * j)) := k3
    _ ≤ 2048 * (2187 ^ n * (1531 + 2304 * j)) := key
    _ ≤ 2 ^ h * 2048 ^ n * (1531 + 2304 * j) := k2

/-- `c_r` even (so `D` is odd): on the single odd dyadic class with `2^(h+1) | 3*D+1`,
the word `O H^h` lands on a positive endpoint whose 38-fold price is strictly below
`B`, as soon as `2048 * 2187^n <= 2^h * 2048^n`. -/
theorem even_phase_landing {r c a n m j D h z : ℕ} (hp : (r, c, a) ∈ phases)
    (hv : 5184 + 7776 * j = 2 ^ (11 * n + r) * m)
    (hdep : D + c = 3 ^ (7 * n + a) * m)
    (hh : 2048 * 2187 ^ n ≤ 2 ^ h * 2048 ^ n) (hcls : 3 * D + 1 = 2 ^ (h + 1) * z) :
    shortcutStep^[h + 1] D = z ∧ 0 < z ∧ 38 * z < 1531 + 2304 * j := by
  have hup := (bounds hp hv hdep).2
  have hDpos := dpos hp hv hdep
  have hzpos : 0 < z := by
    rcases Nat.eq_zero_or_pos z with hz | hz
    · rw [hz, Nat.mul_zero] at hcls; omega
    · exact hz
  have hodd : D % 2 = 1 := by
    have h2 : 2 ^ (h + 1) * z = 2 * (2 ^ h * z) := by rw [pow_succ]; ring
    rw [h2] at hcls; omega
  have hland : shortcutStep^[h + 1] D = z := by
    have h1 : shortcutStep D = 2 ^ h * z := by
      rw [od D (D / 2) (by omega)]
      have h2 : 2 ^ (h + 1) * z = 2 * (2 ^ h * z) := by rw [pow_succ]; ring
      rw [h2] at hcls; omega
    rw [iterate_succ_apply, h1]; exact halvings h z
  refine ⟨hland, hzpos, ?_⟩
  have k3 : 114 * (2048 ^ n * D) + 38 * 2048 ^ n <
      3306 * (2187 ^ n * (1536 + 2304 * j)) + 38 * 2187 ^ n := by
    have e1 : 29 * 2187 ^ n * (1531 + 2304 * j + 5) = 29 * (2187 ^ n * (1536 + 2304 * j)) := by
      ring
    rw [e1] at hup
    have hle : (2048 : ℕ) ^ n ≤ 2187 ^ n := Nat.pow_le_pow_left (by norm_num) n
    obtain ⟨X, hX⟩ : ∃ X, 2048 ^ n * D = X := ⟨_, rfl⟩
    obtain ⟨V, hV⟩ : ∃ V, 2187 ^ n * (1536 + 2304 * j) = V := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y, (2048 : ℕ) ^ n = Y := ⟨_, rfl⟩
    obtain ⟨Z, hZ⟩ : ∃ Z, (2187 : ℕ) ^ n = Z := ⟨_, rfl⟩
    rw [hX, hV] at hup
    rw [hY, hZ] at hle
    rw [hX, hV, hY, hZ]
    omega
  have k4 : 3306 * (2187 ^ n * (1536 + 2304 * j)) + 38 * 2187 ^ n ≤
      2 * (2048 * 2187 ^ n) * (1531 + 2304 * j) := by
    calc 3306 * (2187 ^ n * (1536 + 2304 * j)) + 38 * 2187 ^ n
        = 2187 ^ n * (3306 * (1536 + 2304 * j) + 38) := by ring
      _ ≤ 2187 ^ n * (4096 * (1531 + 2304 * j)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (2048 * 2187 ^ n) * (1531 + 2304 * j) := by ring
  have k5 : 2 * (2048 * 2187 ^ n) * (1531 + 2304 * j) ≤
      2 ^ (h + 1) * 2048 ^ n * (1531 + 2304 * j) := by
    have h6 : 2 * (2048 * 2187 ^ n) ≤ 2 ^ (h + 1) * 2048 ^ n := by
      calc 2 * (2048 * 2187 ^ n) ≤ 2 * (2 ^ h * 2048 ^ n) := Nat.mul_le_mul_left 2 hh
        _ = 2 ^ (h + 1) * 2048 ^ n := by rw [pow_succ]; ring
    exact Nat.mul_le_mul_right _ h6
  refine Nat.lt_of_mul_lt_mul_left (a := 2 ^ (h + 1) * 2048 ^ n) ?_
  calc 2 ^ (h + 1) * 2048 ^ n * (38 * z)
      = 38 * (2048 ^ n * (2 ^ (h + 1) * z)) := by ring
    _ = 38 * (2048 ^ n * (3 * D + 1)) := by rw [← hcls]
    _ = 114 * (2048 ^ n * D) + 38 * 2048 ^ n := by ring
    _ < 3306 * (2187 ^ n * (1536 + 2304 * j)) + 38 * 2187 ^ n := k3
    _ ≤ 2 * (2048 * 2187 ^ n) * (1531 + 2304 * j) := k4
    _ ≤ 2 ^ (h + 1) * 2048 ^ n * (1531 + 2304 * j) := k5

/-! ### The cofactor class is exactly one odd residue class -/

private theorem two_pow_mod_three (h : ℕ) : 2 ^ h % 3 = 1 ∨ 2 ^ h % 3 = 2 := by
  induction h with
  | zero => left; rfl
  | succ h ih =>
    rw [pow_succ]
    rcases ih with h1 | h1
    · right; omega
    · left; omega

private theorem inv_two_pow (h : ℕ) (hh : 1 ≤ h) :
    ∃ w, w % 2 = 1 ∧ 3 * w % 2 ^ h = 1 % 2 ^ h := by
  obtain ⟨A, hA⟩ : ∃ A, 2 ^ h = 2 * A := by
    obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
    exact ⟨2 ^ k, by rw [pow_succ]; ring⟩
  have hmod := two_pow_mod_three h
  rcases hmod with h1 | h1
  · obtain ⟨w, hw⟩ : ∃ w, 3 * w = 2 ^ h * 2 + 1 := ⟨(2 ^ h * 2 + 1) / 3, by omega⟩
    exact ⟨w, by omega, by rw [hw, Nat.mul_add_mod]⟩
  · obtain ⟨w, hw⟩ : ∃ w, 3 * w = 2 ^ h * 1 + 1 := ⟨(2 ^ h * 1 + 1) / 3, by omega⟩
    exact ⟨w, by omega, by rw [hw, Nat.mul_add_mod]⟩

/-- For `h >= 1` and odd `c` there is an odd residue `u` modulo `2^h` with
`3^U * u ≡ c`. With `U = 7n + a_r` and `c = c_r` (odd case) this is the odd dyadic
class of the cofactor `m` that makes `2^h | D`; the even case is the same statement
at `U+1`, `c = 3*c_r - 1` and modulus `2^(h+1)`. -/
theorem anchor_class (U h c : ℕ) (hc : c % 2 = 1) (hh : 1 ≤ h) :
    ∃ u, u < 2 ^ h ∧ u % 2 = 1 ∧ 3 ^ U * u ≡ c [MOD 2 ^ h] := by
  obtain ⟨w, hwodd, hw⟩ := inv_two_pow h hh
  have hinv : 3 ^ U * w ^ U ≡ 1 [MOD 2 ^ h] := by
    have hp := Nat.ModEq.pow U hw
    rw [Nat.mul_pow, one_pow] at hp
    exact hp
  refine ⟨w ^ U * c % 2 ^ h, Nat.mod_lt _ (by positivity), ?_, ?_⟩
  · rw [Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega)), Nat.mul_mod, Nat.pow_mod, hwodd, hc]
    simp
  · calc 3 ^ U * (w ^ U * c % 2 ^ h) ≡ 3 ^ U * (w ^ U * c) [MOD 2 ^ h] :=
        Nat.ModEq.mul_left _ (Nat.mod_modEq _ _)
      _ = 3 ^ U * w ^ U * c := by ring
      _ ≡ 1 * c [MOD 2 ^ h] := Nat.ModEq.mul_right c hinv
      _ = c := one_mul c

/-- Uniqueness: the cofactor condition cuts out a single residue class modulo `2^h`. -/
theorem anchor_unique (U h c m m' : ℕ) (h1 : 3 ^ U * m ≡ c [MOD 2 ^ h])
    (h2 : 3 ^ U * m' ≡ c [MOD 2 ^ h]) : m ≡ m' [MOD 2 ^ h] :=
  Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow h U (by norm_num))
    (h1.trans h2.symm)

#print axioms step_shift
#print axioms step_shift'
#print axioms departure
#print axioms bounds
#print axioms first_departure
#print axioms prepay
#print axioms no_contact
#print axioms odd_phase_landing
#print axioms even_phase_landing
#print axioms anchor_class
#print axioms anchor_unique

end CollatzConjecture.TriplingClockThree303HeightFourUpper
