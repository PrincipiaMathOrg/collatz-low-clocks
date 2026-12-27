set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2217.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2217, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2217 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2217.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2217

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










/-- Cell 0 at j = 2217: u = 0 + 2217*2 = 4434, B = 2554066, arrivals 137/134. -/
theorem cell0_arrivals :
    iter 137 2554066 = 1 ∧ iter 134 22986593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2554066 ↔ P 22986593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2554066 ≠ iter k 22986593 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2217: u = 1 + 2217*4 = 8869, B = 5108626, arrivals 162/124. -/
theorem cell1_arrivals :
    iter 162 5108626 = 1 ∧ iter 124 45977633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5108626 ↔ P 45977633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 161, value 2. -/
theorem cell1_meet : iter 161 5108626 = iter 161 45977633 := by
  decide +kernel
/-- Cell 2 at j = 2217: u = 7 + 2217*8 = 17743, B = 10220050, arrivals 79/163. -/
theorem cell2_arrivals :
    iter 79 10220050 = 1 ∧ iter 163 91980449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10220050 ↔ P 91980449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 162, value 2. -/
theorem cell2_meet : iter 162 10220050 = iter 162 91980449 := by
  decide +kernel
/-- Cell 3 at j = 2217: u = 11 + 2217*16 = 35483, B = 20438290, arrivals 164/126. -/
theorem cell3_arrivals :
    iter 164 20438290 = 1 ∧ iter 126 183944609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20438290 ↔ P 183944609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 163, value 2. -/
theorem cell3_meet : iter 163 20438290 = iter 163 183944609 := by
  decide +kernel
/-- Cell 4 at j = 2217: u = 19 + 2217*32 = 70963, B = 40874770, arrivals 92/127. -/
theorem cell4_arrivals :
    iter 92 40874770 = 1 ∧ iter 127 367872929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40874770 ↔ P 367872929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 40874770 ≠ iter k 367872929 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2217: u = 3 + 2217*64 = 141891, B = 81729298, arrivals 139/147. -/
theorem cell5_arrivals :
    iter 139 81729298 = 1 ∧ iter 147 735563681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 81729298 ↔ P 735563681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 146, value 2. -/
theorem cell5_meet : iter 146 81729298 = iter 146 735563681 := by
  decide +kernel
/-- Cell 6 at j = 2217: u = 99 + 2217*128 = 283875, B = 163512082, arrivals 94/94. -/
theorem cell6_arrivals :
    iter 94 163512082 = 1 ∧ iter 94 1471608737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 163512082 ↔ P 1471608737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 41435732. -/
theorem cell6_meet : iter 21 163512082 = iter 21 1471608737 := by
  decide +kernel
/-- Cell 7 at j = 2217: u = 35 + 2217*256 = 567587, B = 326930194, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 326930194 = 1 ∧ iter 122 2942371745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 326930194 ↔ P 2942371745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 49094903. -/
theorem cell7_meet : iter 17 326930194 = iter 17 2942371745 := by
  decide +kernel
/-- Cell 8 at j = 2217: u = 419 + 2217*512 = 1135523, B = 654061330, arrivals 131/131. -/
theorem cell8_arrivals :
    iter 131 654061330 = 1 ∧ iter 131 5886551969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 654061330 ↔ P 5886551969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 36832493. -/
theorem cell8_meet : iter 20 654061330 = iter 20 5886551969 := by
  decide +kernel
/-- Cell 9 at j = 2217: u = 675 + 2217*1024 = 2270883, B = 1308028690, arrivals 94/94. -/
theorem cell9_arrivals :
    iter 94 1308028690 = 1 ∧ iter 94 11772258209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1308028690 ↔ P 11772258209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 36829847. -/
theorem cell9_meet : iter 21 1308028690 = iter 21 11772258209 := by
  decide +kernel
/-- Cell 10 at j = 2217: u = 163 + 2217*2048 = 4540579, B = 2615373586, arrivals 163/163. -/
theorem cell10_arrivals :
    iter 163 2615373586 = 1 ∧ iter 163 23538362273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2615373586 ↔ P 23538362273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 42, value 18661286. -/
theorem cell10_meet : iter 42 2615373586 = iter 42 23538362273 := by
  decide +kernel
/-- Cell 11 at j = 2217: u = 1187 + 2217*4096 = 9082019, B = 5231243026, arrivals 134/134. -/
theorem cell11_arrivals :
    iter 134 5231243026 = 1 ∧ iter 134 47081187233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5231243026 ↔ P 47081187233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 50, value 1312247. -/
theorem cell11_meet : iter 50 5231243026 = iter 50 47081187233 := by
  decide +kernel
/-- Cell 12 at j = 2217: u = 7331 + 2217*8192 = 18168995, B = 10465341202, arrivals 181/135. -/
theorem cell12_arrivals :
    iter 181 10465341202 = 1 ∧ iter 135 94188070817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10465341202 ↔ P 94188070817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 180, value 2. -/
theorem cell12_meet : iter 180 10465341202 = iter 180 94188070817 := by
  decide +kernel
/-- Cell 13 at j = 2217: u = 3235 + 2217*16384 = 36326563, B = 20924100370, arrivals 128/258. -/
theorem cell13_arrivals :
    iter 128 20924100370 = 1 ∧ iter 258 188316903329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20924100370 ↔ P 188316903329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 257, value 2. -/
theorem cell13_meet : iter 257 20924100370 = iter 257 188316903329 := by
  decide +kernel
/-- Cell 14 at j = 2217: u = 11427 + 2217*32768 = 72658083, B = 41851055890, arrivals 151/137. -/
theorem cell14_arrivals :
    iter 151 41851055890 = 1 ∧ iter 137 376659503009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41851055890 ↔ P 376659503009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 150, value 2. -/
theorem cell14_meet : iter 150 41851055890 = iter 150 376659503009 := by
  decide +kernel
/-- Cell 16 at j = 2217: u = 27811 + 2217*131072 = 290614435, B = 167393914642, arrivals 242/253. -/
theorem cell16_arrivals :
    iter 242 167393914642 = 1 ∧ iter 253 1506545231777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167393914642 ↔ P 1506545231777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 167393914642 ≠ iter k 1506545231777 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2217: u = 224419 + 2217*262144 = 581397667, B = 334885056274, arrivals 238/238. -/
theorem cell17_arrivals :
    iter 238 334885056274 = 1 ∧ iter 238 3013965506465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 334885056274 ↔ P 3013965506465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 74, value 23948804. -/
theorem cell17_meet : iter 74 334885056274 = iter 74 3013965506465 := by
  decide +kernel
/-- Cell 18 at j = 2217: u = 93347 + 2217*524288 = 1162439843, B = 669565349650, arrivals 152/155. -/
theorem cell18_arrivals :
    iter 152 669565349650 = 1 ∧ iter 155 6026088146849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 669565349650 ↔ P 6026088146849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 669565349650 ≠ iter k 6026088146849 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2217: u = 409824419 + 2217*452984832 = 1004677196963, B = 578694065450770, arrivals 146/146. -/
theorem cell28_arrivals :
    iter 146 578694065450770 = 1 ∧ iter 146 5208246589056929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578694065450770 ↔ P 5208246589056929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 181250521418. -/
theorem cell28_meet : iter 37 578694065450770 = iter 37 5208246589056929 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2217: [0, 4, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2554066 ≠ iter k 22986593 ∧
    iter k 40874770 ≠ iter k 367872929 ∧
    iter k 167393914642 ≠ iter k 1506545231777 ∧
    iter k 669565349650 ≠ iter k 6026088146849 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2217
