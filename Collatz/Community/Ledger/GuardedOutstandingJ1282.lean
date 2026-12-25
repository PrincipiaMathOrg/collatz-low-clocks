set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1282.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1282, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1282 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1282.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1282

/-- Shortcut Collatz step. -/
def T (n : Nat) : Nat := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- `iter k n` is the k-fold shortcut iterate. -/
def iter : Nat → Nat → Nat
  | 0, n => n
  | k + 1, n => T (iter k n)

theorem iter_succ (k n : Nat) : iter (k + 1) n = T (iter k n) := rfl

theorem iter_add (m k n : Nat) : iter (m + k) n = iter m (iter k n) := by
  induction m with
  | zero => simp [iter]
  | succ m ih =>
      have e : m + 1 + k = (m + k) + 1 := by omega
      rw [e, iter_succ, ih, ← iter_succ]

theorem iter_one_even (t : Nat) : iter (2 * t) 1 = 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
      have h : 2 * (t + 1) = 2 + 2 * t := by omega
      rw [h, iter_add, ih]
      rfl

theorem iter_one_odd (t : Nat) : iter (2 * t + 1) 1 = 2 := by
  have h : 2 * t + 1 = 1 + 2 * t := by omega
  rw [h, iter_add, iter_one_even]
  rfl

theorem iter_one_eq (s : Nat) :
    iter s 1 = if s % 2 = 0 then 1 else 2 := by
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have hs : s = 2 * (s / 2) := by omega
    rw [hs, iter_one_even]
    simp [h]
  · have hs : s = 2 * (s / 2) + 1 := by omega
    rw [hs, iter_one_odd]
    simp [h]

/-- Opposite-parity arrivals at 1 never meet at equal clocks. -/
theorem never_meet_of_arrivals {x y a b : Nat}
    (hx : iter a x = 1) (hy : iter b y = 1) (hpar : a % 2 ≠ b % 2) :
    ∀ k, iter k x ≠ iter k y := by
  intro k hk
  have hK : iter (a + b + k) x = iter (a + b + k) y := by
    calc iter (a + b + k) x = iter (a + b) (iter k x) := iter_add (a + b) k x
      _ = iter (a + b) (iter k y) := by rw [hk]
      _ = iter (a + b + k) y := (iter_add (a + b) k y).symm
  have ex : iter (a + b + k) x = iter (b + k) 1 := by
    have e : a + b + k = (b + k) + a := by omega
    rw [e, iter_add, hx]
  have ey : iter (a + b + k) y = iter (a + k) 1 := by
    have e : a + b + k = (a + k) + b := by omega
    rw [e, iter_add, hy]
  rw [ex, ey, iter_one_eq, iter_one_eq] at hK
  have hpar' : (b + k) % 2 ≠ (a + k) % 2 := by omega
  by_cases hb : (b + k) % 2 = 0 <;> by_cases ha : (a + k) % 2 = 0 <;>
    simp [hb, ha] at hK
  · exact hpar' (by rw [hb, ha])
  · exact hpar' (by omega)

/-- Explicit-hinv Q transfer from unequal-clock meeting at 1. -/
theorem q_of_arrivals {P : Nat → Prop} {x y a b : Nat}
    (hinv : ∀ n, P n ↔ P (T n))
    (hx : iter a x = 1) (hy : iter b y = 1) : P x ↔ P y := by
  have key : ∀ (k n : Nat), P n ↔ P (iter k n) := by
    intro k
    induction k with
    | zero => intro n; exact Iff.rfl
    | succ k ih =>
        intro n
        exact (ih n).trans (hinv (iter k n))
  exact (key a x).trans (by rw [hx, ← hy]; exact (key b y).symm)










/-- Cell 0 at j = 1282: u = 0 + 1282*2 = 2564, B = 1476946, arrivals 81/111. -/
theorem cell0_arrivals :
    iter 81 1476946 = 1 ∧ iter 111 13292513 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1476946 ↔ P 13292513 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 110, value 2. -/
theorem cell0_meet : iter 110 1476946 = iter 110 13292513 := by
  decide +kernel
/-- Cell 1 at j = 1282: u = 1 + 1282*4 = 5129, B = 2954386, arrivals 158/82. -/
theorem cell1_arrivals :
    iter 158 2954386 = 1 ∧ iter 82 26589473 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2954386 ↔ P 26589473 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 157, value 2. -/
theorem cell1_meet : iter 157 2954386 = iter 157 26589473 := by
  decide +kernel
/-- Cell 2 at j = 1282: u = 7 + 1282*8 = 10263, B = 5911570, arrivals 97/75. -/
theorem cell2_arrivals :
    iter 97 5911570 = 1 ∧ iter 75 53204129 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5911570 ↔ P 53204129 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 96, value 2. -/
theorem cell2_meet : iter 96 5911570 = iter 96 53204129 := by
  decide +kernel
/-- Cell 3 at j = 1282: u = 11 + 1282*16 = 20523, B = 11821330, arrivals 130/122. -/
theorem cell3_arrivals :
    iter 130 11821330 = 1 ∧ iter 122 106391969 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11821330 ↔ P 106391969 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 129, value 2. -/
theorem cell3_meet : iter 129 11821330 = iter 129 106391969 := by
  decide +kernel
/-- Cell 4 at j = 1282: u = 19 + 1282*32 = 41043, B = 23640850, arrivals 161/172. -/
theorem cell4_arrivals :
    iter 161 23640850 = 1 ∧ iter 172 212767649 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23640850 ↔ P 212767649 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23640850 ≠ iter k 212767649 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1282: u = 3 + 1282*64 = 82051, B = 47261458, arrivals 105/105. -/
theorem cell5_arrivals :
    iter 105 47261458 = 1 ∧ iter 105 425353121 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47261458 ↔ P 425353121 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 266447. -/
theorem cell5_meet : iter 36 47261458 = iter 36 425353121 := by
  decide +kernel
/-- Cell 6 at j = 1282: u = 99 + 1282*128 = 164195, B = 94576402, arrivals 182/274. -/
theorem cell6_arrivals :
    iter 182 94576402 = 1 ∧ iter 274 851187617 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94576402 ↔ P 851187617 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 273, value 2. -/
theorem cell6_meet : iter 273 94576402 = iter 273 851187617 := by
  decide +kernel
/-- Cell 7 at j = 1282: u = 35 + 1282*256 = 328227, B = 189058834, arrivals 191/126. -/
theorem cell7_arrivals :
    iter 191 189058834 = 1 ∧ iter 126 1701529505 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189058834 ↔ P 1701529505 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 189058834 ≠ iter k 1701529505 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1282: u = 419 + 1282*512 = 656803, B = 378318610, arrivals 81/146. -/
theorem cell8_arrivals :
    iter 81 378318610 = 1 ∧ iter 146 3404867489 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378318610 ↔ P 3404867489 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 378318610 ≠ iter k 3404867489 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1282: u = 675 + 1282*1024 = 1313443, B = 756543250, arrivals 155/128. -/
theorem cell9_arrivals :
    iter 155 756543250 = 1 ∧ iter 128 6808889249 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 756543250 ↔ P 6808889249 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 756543250 ≠ iter k 6808889249 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1282: u = 163 + 1282*2048 = 2625699, B = 1512402706, arrivals 121/121. -/
theorem cell10_arrivals :
    iter 121 1512402706 = 1 ∧ iter 121 13611624353 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1512402706 ↔ P 13611624353 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 95, value 9137. -/
theorem cell10_meet : iter 95 1512402706 = iter 95 13611624353 := by
  decide +kernel
/-- Cell 11 at j = 1282: u = 1187 + 1282*4096 = 5252259, B = 3025301266, arrivals 106/130. -/
theorem cell11_arrivals :
    iter 106 3025301266 = 1 ∧ iter 130 27227711393 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3025301266 ↔ P 27227711393 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 129, value 2. -/
theorem cell11_meet : iter 129 3025301266 = iter 129 27227711393 := by
  decide +kernel
/-- Cell 12 at j = 1282: u = 7331 + 1282*8192 = 10509475, B = 6053457682, arrivals 107/85. -/
theorem cell12_arrivals :
    iter 107 6053457682 = 1 ∧ iter 85 54481119137 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6053457682 ↔ P 54481119137 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 106, value 2. -/
theorem cell12_meet : iter 106 6053457682 = iter 106 54481119137 := by
  decide +kernel
/-- Cell 13 at j = 1282: u = 3235 + 1282*16384 = 21007523, B = 12100333330, arrivals 197/192. -/
theorem cell13_arrivals :
    iter 197 12100333330 = 1 ∧ iter 192 108902999969 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12100333330 ↔ P 108902999969 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 12100333330 ≠ iter k 108902999969 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1282: u = 11427 + 1282*32768 = 42020003, B = 24203521810, arrivals 95/179. -/
theorem cell14_arrivals :
    iter 95 24203521810 = 1 ∧ iter 179 217831696289 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24203521810 ↔ P 217831696289 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 178, value 2. -/
theorem cell14_meet : iter 178 24203521810 = iter 178 217831696289 := by
  decide +kernel
/-- Cell 16 at j = 1282: u = 27811 + 1282*131072 = 168062115, B = 96803778322, arrivals 181/181. -/
theorem cell16_arrivals :
    iter 181 96803778322 = 1 ∧ iter 181 871234004897 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96803778322 ↔ P 871234004897 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 143737058. -/
theorem cell16_meet : iter 30 96803778322 = iter 30 871234004897 := by
  decide +kernel
/-- Cell 17 at j = 1282: u = 224419 + 1282*262144 = 336293027, B = 193704783634, arrivals 174/112. -/
theorem cell17_arrivals :
    iter 174 193704783634 = 1 ∧ iter 112 1743343052705 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193704783634 ↔ P 1743343052705 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 193704783634 = iter 173 1743343052705 := by
  decide +kernel
/-- Cell 18 at j = 1282: u = 93347 + 1282*524288 = 672230563, B = 387204804370, arrivals 202/202. -/
theorem cell18_arrivals :
    iter 202 387204804370 = 1 ∧ iter 202 3484843239329 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387204804370 ↔ P 3484843239329 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 90, value 102674. -/
theorem cell18_meet : iter 90 387204804370 = iter 90 3484843239329 := by
  decide +kernel
/-- Cell 28 at j = 1282: u = 409824419 + 1282*452984832 = 581136379043, B = 334734554328850, arrivals 188/161. -/
theorem cell28_arrivals :
    iter 188 334734554328850 = 1 ∧ iter 161 3012610988959649 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334734554328850 ↔ P 3012610988959649 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 334734554328850 ≠ iter k 3012610988959649 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1282: [4, 7, 8, 9, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 23640850 ≠ iter k 212767649 ∧
    iter k 189058834 ≠ iter k 1701529505 ∧
    iter k 378318610 ≠ iter k 3404867489 ∧
    iter k 756543250 ≠ iter k 6808889249 ∧
    iter k 12100333330 ≠ iter k 108902999969 ∧
    iter k 334734554328850 ≠ iter k 3012610988959649 :=
  ⟨cell4_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1282
