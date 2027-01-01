set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3832.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3832, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3832 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3832.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3832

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










/-- Cell 0 at j = 3832: u = 0 + 3832*2 = 7664, B = 4414546, arrivals 249/138. -/
theorem cell0_arrivals :
    iter 249 4414546 = 1 ∧ iter 138 39730913 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4414546 ↔ P 39730913 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4414546 ≠ iter k 39730913 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3832: u = 1 + 3832*4 = 15329, B = 8829586, arrivals 120/101. -/
theorem cell1_arrivals :
    iter 120 8829586 = 1 ∧ iter 101 79466273 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8829586 ↔ P 79466273 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8829586 ≠ iter k 79466273 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3832: u = 7 + 3832*8 = 30663, B = 17661970, arrivals 67/159. -/
theorem cell2_arrivals :
    iter 67 17661970 = 1 ∧ iter 159 158957729 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17661970 ↔ P 158957729 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 158, value 2. -/
theorem cell2_meet : iter 158 17661970 = iter 158 158957729 := by
  decide +kernel
/-- Cell 3 at j = 3832: u = 11 + 3832*16 = 61323, B = 35322130, arrivals 103/168. -/
theorem cell3_arrivals :
    iter 103 35322130 = 1 ∧ iter 168 317899169 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35322130 ↔ P 317899169 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35322130 ≠ iter k 317899169 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3832: u = 19 + 3832*32 = 122643, B = 70642450, arrivals 131/104. -/
theorem cell4_arrivals :
    iter 131 70642450 = 1 ∧ iter 104 635782049 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70642450 ↔ P 635782049 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70642450 ≠ iter k 635782049 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3832: u = 3 + 3832*64 = 245251, B = 141264658, arrivals 246/105. -/
theorem cell5_arrivals :
    iter 246 141264658 = 1 ∧ iter 105 1271381921 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 141264658 ↔ P 1271381921 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 141264658 ≠ iter k 1271381921 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3832: u = 99 + 3832*128 = 490595, B = 282582802, arrivals 106/71. -/
theorem cell6_arrivals :
    iter 106 282582802 = 1 ∧ iter 71 2543245217 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 282582802 ↔ P 2543245217 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 282582802 ≠ iter k 2543245217 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3832: u = 35 + 3832*256 = 981027, B = 565071634, arrivals 134/134. -/
theorem cell7_arrivals :
    iter 134 565071634 = 1 ∧ iter 134 5085644705 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 565071634 ↔ P 5085644705 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 56570969. -/
theorem cell7_meet : iter 16 565071634 = iter 16 5085644705 := by
  decide +kernel
/-- Cell 8 at j = 3832: u = 419 + 3832*512 = 1962403, B = 1130344210, arrivals 70/70. -/
theorem cell8_arrivals :
    iter 70 1130344210 = 1 ∧ iter 70 10173097889 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1130344210 ↔ P 10173097889 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 84871541. -/
theorem cell8_meet : iter 18 1130344210 = iter 18 10173097889 := by
  decide +kernel
/-- Cell 9 at j = 3832: u = 675 + 3832*1024 = 3924643, B = 2260594450, arrivals 136/136. -/
theorem cell9_arrivals :
    iter 136 2260594450 = 1 ∧ iter 136 20345350049 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2260594450 ↔ P 20345350049 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 31, value 15104684. -/
theorem cell9_meet : iter 31 2260594450 = iter 31 20345350049 := by
  decide +kernel
/-- Cell 10 at j = 3832: u = 163 + 3832*2048 = 7848099, B = 4520505106, arrivals 129/213. -/
theorem cell10_arrivals :
    iter 129 4520505106 = 1 ∧ iter 213 40684545953 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4520505106 ↔ P 40684545953 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 212, value 2. -/
theorem cell10_meet : iter 212 4520505106 = iter 212 40684545953 := by
  decide +kernel
/-- Cell 11 at j = 3832: u = 1187 + 3832*4096 = 15697059, B = 9041506066, arrivals 214/214. -/
theorem cell11_arrivals :
    iter 214 9041506066 = 1 ∧ iter 214 81373554593 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9041506066 ↔ P 81373554593 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 70, value 383165. -/
theorem cell11_meet : iter 70 9041506066 = iter 70 81373554593 := by
  decide +kernel
/-- Cell 12 at j = 3832: u = 7331 + 3832*8192 = 31399075, B = 18085867282, arrivals 112/196. -/
theorem cell12_arrivals :
    iter 112 18085867282 = 1 ∧ iter 196 162772805537 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18085867282 ↔ P 162772805537 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 195, value 2. -/
theorem cell12_meet : iter 195 18085867282 = iter 195 162772805537 := by
  decide +kernel
/-- Cell 13 at j = 3832: u = 3235 + 3832*16384 = 62786723, B = 36165152530, arrivals 113/281. -/
theorem cell13_arrivals :
    iter 113 36165152530 = 1 ∧ iter 281 325486372769 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36165152530 ↔ P 325486372769 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 280, value 2. -/
theorem cell13_meet : iter 280 36165152530 = iter 280 325486372769 := by
  decide +kernel
/-- Cell 14 at j = 3832: u = 11427 + 3832*32768 = 125578403, B = 72333160210, arrivals 114/217. -/
theorem cell14_arrivals :
    iter 114 72333160210 = 1 ∧ iter 217 650998441889 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72333160210 ↔ P 650998441889 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 72333160210 ≠ iter k 650998441889 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3832: u = 27811 + 3832*131072 = 502295715, B = 289322331922, arrivals 265/219. -/
theorem cell16_arrivals :
    iter 265 289322331922 = 1 ∧ iter 219 2603900987297 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289322331922 ↔ P 2603900987297 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 264, value 2. -/
theorem cell16_meet : iter 264 289322331922 = iter 264 2603900987297 := by
  decide +kernel
/-- Cell 17 at j = 3832: u = 224419 + 3832*262144 = 1004760227, B = 578741890834, arrivals 144/258. -/
theorem cell17_arrivals :
    iter 144 578741890834 = 1 ∧ iter 258 5208677017505 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 578741890834 ↔ P 5208677017505 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 257, value 2. -/
theorem cell17_meet : iter 257 578741890834 = iter 257 5208677017505 := by
  decide +kernel
/-- Cell 18 at j = 3832: u = 93347 + 3832*524288 = 2009164963, B = 1157279018770, arrivals 145/267. -/
theorem cell18_arrivals :
    iter 145 1157279018770 = 1 ∧ iter 267 10415511168929 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1157279018770 ↔ P 10415511168929 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 266, value 2. -/
theorem cell18_meet : iter 266 1157279018770 = iter 266 10415511168929 := by
  decide +kernel
/-- Cell 28 at j = 3832: u = 409824419 + 3832*452984832 = 1736247700643, B = 1000078675570450, arrivals 264/264. -/
theorem cell28_arrivals :
    iter 264 1000078675570450 = 1 ∧ iter 264 9000708080134049 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1000078675570450 ↔ P 9000708080134049 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 59, value 1469927081. -/
theorem cell28_meet : iter 59 1000078675570450 = iter 59 9000708080134049 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3832: [0, 1, 3, 4, 5, 6, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4414546 ≠ iter k 39730913 ∧
    iter k 8829586 ≠ iter k 79466273 ∧
    iter k 35322130 ≠ iter k 317899169 ∧
    iter k 70642450 ≠ iter k 635782049 ∧
    iter k 141264658 ≠ iter k 1271381921 ∧
    iter k 282582802 ≠ iter k 2543245217 ∧
    iter k 72333160210 ≠ iter k 650998441889 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3832
