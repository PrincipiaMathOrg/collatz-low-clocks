set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1632.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1632, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1632 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1632.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1632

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










/-- Cell 0 at j = 1632: u = 0 + 1632*2 = 3264, B = 1880146, arrivals 75/113. -/
theorem cell0_arrivals :
    iter 75 1880146 = 1 ∧ iter 113 16921313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1880146 ↔ P 16921313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 112, value 2. -/
theorem cell0_meet : iter 112 1880146 = iter 112 16921313 := by
  decide +kernel
/-- Cell 1 at j = 1632: u = 1 + 1632*4 = 6529, B = 3760786, arrivals 122/122. -/
theorem cell1_arrivals :
    iter 122 3760786 = 1 ∧ iter 122 33847073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3760786 ↔ P 33847073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 79, value 2045. -/
theorem cell1_meet : iter 79 3760786 = iter 79 33847073 := by
  decide +kernel
/-- Cell 2 at j = 1632: u = 7 + 1632*8 = 13063, B = 7524370, arrivals 77/115. -/
theorem cell2_arrivals :
    iter 77 7524370 = 1 ∧ iter 115 67719329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7524370 ↔ P 67719329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 114, value 2. -/
theorem cell2_meet : iter 114 7524370 = iter 114 67719329 := by
  decide +kernel
/-- Cell 3 at j = 1632: u = 11 + 1632*16 = 26123, B = 15046930, arrivals 124/78. -/
theorem cell3_arrivals :
    iter 124 15046930 = 1 ∧ iter 78 135422369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15046930 ↔ P 135422369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 123, value 2. -/
theorem cell3_meet : iter 123 15046930 = iter 123 135422369 := by
  decide +kernel
/-- Cell 4 at j = 1632: u = 19 + 1632*32 = 52243, B = 30092050, arrivals 109/163. -/
theorem cell4_arrivals :
    iter 109 30092050 = 1 ∧ iter 163 270828449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30092050 ↔ P 270828449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 162, value 2. -/
theorem cell4_meet : iter 162 30092050 = iter 162 270828449 := by
  decide +kernel
/-- Cell 5 at j = 1632: u = 3 + 1632*64 = 104451, B = 60163858, arrivals 126/126. -/
theorem cell5_arrivals :
    iter 126 60163858 = 1 ∧ iter 126 541474721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60163858 ↔ P 541474721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 10164116. -/
theorem cell5_meet : iter 20 60163858 = iter 20 541474721 := by
  decide +kernel
/-- Cell 6 at j = 1632: u = 99 + 1632*128 = 208995, B = 120381202, arrivals 108/127. -/
theorem cell6_arrivals :
    iter 108 120381202 = 1 ∧ iter 127 1083430817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120381202 ↔ P 1083430817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 120381202 ≠ iter k 1083430817 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1632: u = 35 + 1632*256 = 417827, B = 240668434, arrivals 109/109. -/
theorem cell7_arrivals :
    iter 109 240668434 = 1 ∧ iter 109 2166015905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240668434 ↔ P 2166015905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 24094019. -/
theorem cell7_meet : iter 16 240668434 = iter 16 2166015905 := by
  decide +kernel
/-- Cell 8 at j = 1632: u = 419 + 1632*512 = 836003, B = 481537810, arrivals 110/110. -/
theorem cell8_arrivals :
    iter 110 481537810 = 1 ∧ iter 110 4333840289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481537810 ↔ P 4333840289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 36156116. -/
theorem cell8_meet : iter 18 481537810 = iter 18 4333840289 := by
  decide +kernel
/-- Cell 9 at j = 1632: u = 675 + 1632*1024 = 1671843, B = 962981650, arrivals 279/271. -/
theorem cell9_arrivals :
    iter 279 962981650 = 1 ∧ iter 271 8666834849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 962981650 ↔ P 8666834849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 278, value 2. -/
theorem cell9_meet : iter 278 962981650 = iter 278 8666834849 := by
  decide +kernel
/-- Cell 10 at j = 1632: u = 163 + 1632*2048 = 3342499, B = 1925279506, arrivals 66/131. -/
theorem cell10_arrivals :
    iter 66 1925279506 = 1 ∧ iter 131 17327515553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1925279506 ↔ P 17327515553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1925279506 ≠ iter k 17327515553 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1632: u = 1187 + 1632*4096 = 6685859, B = 3851054866, arrivals 208/208. -/
theorem cell11_arrivals :
    iter 208 3851054866 = 1 ∧ iter 208 34659493793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3851054866 ↔ P 34659493793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 4288619. -/
theorem cell11_meet : iter 32 3851054866 = iter 32 34659493793 := by
  decide +kernel
/-- Cell 12 at j = 1632: u = 7331 + 1632*8192 = 13376675, B = 7704964882, arrivals 87/125. -/
theorem cell12_arrivals :
    iter 87 7704964882 = 1 ∧ iter 125 69344683937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7704964882 ↔ P 69344683937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 124, value 2. -/
theorem cell12_meet : iter 124 7704964882 = iter 124 69344683937 := by
  decide +kernel
/-- Cell 13 at j = 1632: u = 3235 + 1632*16384 = 26741923, B = 15403347730, arrivals 153/153. -/
theorem cell13_arrivals :
    iter 153 15403347730 = 1 ∧ iter 153 138630129569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15403347730 ↔ P 138630129569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 72, value 54398. -/
theorem cell13_meet : iter 72 15403347730 = iter 72 138630129569 := by
  decide +kernel
/-- Cell 14 at j = 1632: u = 11427 + 1632*32768 = 53488803, B = 30809550610, arrivals 135/192. -/
theorem cell14_arrivals :
    iter 135 30809550610 = 1 ∧ iter 192 277285955489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30809550610 ↔ P 277285955489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 30809550610 ≠ iter k 277285955489 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1632: u = 27811 + 1632*131072 = 213937315, B = 123227893522, arrivals 121/221. -/
theorem cell16_arrivals :
    iter 121 123227893522 = 1 ∧ iter 221 1109051041697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123227893522 ↔ P 1109051041697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 220, value 2. -/
theorem cell16_meet : iter 220 123227893522 = iter 220 1109051041697 := by
  decide +kernel
/-- Cell 17 at j = 1632: u = 224419 + 1632*262144 = 428043427, B = 246553014034, arrivals 138/195. -/
theorem cell17_arrivals :
    iter 138 246553014034 = 1 ∧ iter 195 2218977126305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246553014034 ↔ P 2218977126305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 246553014034 ≠ iter k 2218977126305 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1632: u = 93347 + 1632*524288 = 855731363, B = 492901265170, arrivals 177/215. -/
theorem cell18_arrivals :
    iter 177 492901265170 = 1 ∧ iter 215 4436111386529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492901265170 ↔ P 4436111386529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 214, value 2. -/
theorem cell18_meet : iter 214 492901265170 = iter 214 4436111386529 := by
  decide +kernel
/-- Cell 28 at j = 1632: u = 409824419 + 1632*452984832 = 739681070243, B = 426056296460050, arrivals 136/136. -/
theorem cell28_arrivals :
    iter 136 426056296460050 = 1 ∧ iter 136 3834506668140449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 426056296460050 ↔ P 3834506668140449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 52, value 240469409036. -/
theorem cell28_meet : iter 52 426056296460050 = iter 52 3834506668140449 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1632: [6, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 120381202 ≠ iter k 1083430817 ∧
    iter k 1925279506 ≠ iter k 17327515553 ∧
    iter k 30809550610 ≠ iter k 277285955489 ∧
    iter k 246553014034 ≠ iter k 2218977126305 :=
  ⟨cell6_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1632
