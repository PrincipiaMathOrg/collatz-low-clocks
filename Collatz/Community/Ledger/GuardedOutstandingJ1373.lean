set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1373.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1373, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1373 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1373.  For the 13 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1373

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










/-- Cell 0 at j = 1373: u = 0 + 1373*2 = 2746, B = 1581778, arrivals 173/116. -/
theorem cell0_arrivals :
    iter 173 1581778 = 1 ∧ iter 116 14236001 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1581778 ↔ P 14236001 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1581778 ≠ iter k 14236001 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1373: u = 1 + 1373*4 = 5493, B = 3164050, arrivals 71/174. -/
theorem cell1_arrivals :
    iter 71 3164050 = 1 ∧ iter 174 28476449 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3164050 ↔ P 28476449 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3164050 ≠ iter k 28476449 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1373: u = 7 + 1373*8 = 10991, B = 6330898, arrivals 86/102. -/
theorem cell2_arrivals :
    iter 86 6330898 = 1 ∧ iter 102 56978081 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6330898 ↔ P 56978081 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 101, value 2. -/
theorem cell2_meet : iter 101 6330898 = iter 101 56978081 := by
  decide +kernel
/-- Cell 3 at j = 1373: u = 11 + 1373*16 = 21979, B = 12659986, arrivals 176/111. -/
theorem cell3_arrivals :
    iter 176 12659986 = 1 ∧ iter 111 113939873 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12659986 ↔ P 113939873 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 12659986 ≠ iter k 113939873 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1373: u = 19 + 1373*32 = 43955, B = 25318162, arrivals 142/139. -/
theorem cell4_arrivals :
    iter 142 25318162 = 1 ∧ iter 139 227863457 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25318162 ↔ P 227863457 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 25318162 ≠ iter k 227863457 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1373: u = 3 + 1373*64 = 87875, B = 50616082, arrivals 121/78. -/
theorem cell5_arrivals :
    iter 121 50616082 = 1 ∧ iter 78 455544737 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50616082 ↔ P 455544737 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 50616082 ≠ iter k 455544737 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1373: u = 99 + 1373*128 = 175843, B = 101285650, arrivals 225/106. -/
theorem cell6_arrivals :
    iter 225 101285650 = 1 ∧ iter 106 911570849 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101285650 ↔ P 911570849 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 101285650 ≠ iter k 911570849 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1373: u = 35 + 1373*256 = 351523, B = 202477330, arrivals 77/77. -/
theorem cell7_arrivals :
    iter 77 202477330 = 1 ∧ iter 77 1822295969 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202477330 ↔ P 1822295969 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 36, value 380504. -/
theorem cell7_meet : iter 36 202477330 = iter 36 1822295969 := by
  decide +kernel
/-- Cell 8 at j = 1373: u = 419 + 1373*512 = 703395, B = 405155602, arrivals 108/143. -/
theorem cell8_arrivals :
    iter 108 405155602 = 1 ∧ iter 143 3646400417 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 405155602 ↔ P 3646400417 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 405155602 ≠ iter k 3646400417 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1373: u = 675 + 1373*1024 = 1406627, B = 810217234, arrivals 117/182. -/
theorem cell9_arrivals :
    iter 117 810217234 = 1 ∧ iter 182 7291955105 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 810217234 ↔ P 7291955105 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 810217234 ≠ iter k 7291955105 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1373: u = 163 + 1373*2048 = 2812067, B = 1619750674, arrivals 183/164. -/
theorem cell10_arrivals :
    iter 183 1619750674 = 1 ∧ iter 164 14577756065 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1619750674 ↔ P 14577756065 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1619750674 ≠ iter k 14577756065 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1373: u = 1187 + 1373*4096 = 5624995, B = 3239997202, arrivals 176/176. -/
theorem cell11_arrivals :
    iter 176 3239997202 = 1 ∧ iter 176 29159974817 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3239997202 ↔ P 29159974817 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 43, value 312094559. -/
theorem cell11_meet : iter 43 3239997202 = iter 43 29159974817 := by
  decide +kernel
/-- Cell 12 at j = 1373: u = 7331 + 1373*8192 = 11254947, B = 6482849554, arrivals 112/185. -/
theorem cell12_arrivals :
    iter 112 6482849554 = 1 ∧ iter 185 58345645985 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6482849554 ↔ P 58345645985 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 6482849554 ≠ iter k 58345645985 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1373: u = 3235 + 1373*16384 = 22498467, B = 12959117074, arrivals 186/186. -/
theorem cell13_arrivals :
    iter 186 12959117074 = 1 ∧ iter 186 116632053665 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12959117074 ↔ P 116632053665 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 46, value 17337422. -/
theorem cell13_meet : iter 46 12959117074 = iter 46 116632053665 := by
  decide +kernel
/-- Cell 14 at j = 1373: u = 11427 + 1373*32768 = 45001891, B = 25921089298, arrivals 187/206. -/
theorem cell14_arrivals :
    iter 187 25921089298 = 1 ∧ iter 206 233289803681 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25921089298 ↔ P 233289803681 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 25921089298 ≠ iter k 233289803681 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1373: u = 27811 + 1373*131072 = 179989667, B = 103674048274, arrivals 100/116. -/
theorem cell16_arrivals :
    iter 100 103674048274 = 1 ∧ iter 116 933066434465 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 103674048274 ↔ P 933066434465 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 115, value 2. -/
theorem cell16_meet : iter 115 103674048274 = iter 115 933066434465 := by
  decide +kernel
/-- Cell 17 at j = 1373: u = 224419 + 1373*262144 = 360148131, B = 207445323538, arrivals 101/274. -/
theorem cell17_arrivals :
    iter 101 207445323538 = 1 ∧ iter 274 1867007911841 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 207445323538 ↔ P 1867007911841 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 207445323538 ≠ iter k 1867007911841 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1373: u = 93347 + 1373*524288 = 719940771, B = 414685884178, arrivals 118/218. -/
theorem cell18_arrivals :
    iter 118 414685884178 = 1 ∧ iter 218 3732172957601 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 414685884178 ↔ P 3732172957601 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 217, value 2. -/
theorem cell18_meet : iter 217 414685884178 = iter 217 3732172957601 := by
  decide +kernel
/-- Cell 28 at j = 1373: u = 409824419 + 1373*452984832 = 622357998755, B = 358478207282962, arrivals 123/234. -/
theorem cell28_arrivals :
    iter 123 358478207282962 = 1 ∧ iter 234 3226303865546657 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 358478207282962 ↔ P 3226303865546657 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 358478207282962 ≠ iter k 3226303865546657 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 13 opposite-parity cells at j = 1373: [0, 1, 3, 4, 5, 6, 8, 9, 10, 12, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1581778 ≠ iter k 14236001 ∧
    iter k 3164050 ≠ iter k 28476449 ∧
    iter k 12659986 ≠ iter k 113939873 ∧
    iter k 25318162 ≠ iter k 227863457 ∧
    iter k 50616082 ≠ iter k 455544737 ∧
    iter k 101285650 ≠ iter k 911570849 ∧
    iter k 405155602 ≠ iter k 3646400417 ∧
    iter k 810217234 ≠ iter k 7291955105 ∧
    iter k 1619750674 ≠ iter k 14577756065 ∧
    iter k 6482849554 ≠ iter k 58345645985 ∧
    iter k 25921089298 ≠ iter k 233289803681 ∧
    iter k 207445323538 ≠ iter k 1867007911841 ∧
    iter k 358478207282962 ≠ iter k 3226303865546657 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1373
