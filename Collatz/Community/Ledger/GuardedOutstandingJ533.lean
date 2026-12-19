set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 533.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 533, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 533 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 533.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ533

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










/-- Cell 0 at j = 533: u = 0 + 533*2 = 1066, B = 614098, arrivals 113/75. -/
theorem cell0_arrivals :
    iter 113 614098 = 1 ∧ iter 75 5526881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614098 ↔ P 5526881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 112, value 2. -/
theorem cell0_meet : iter 112 614098 = iter 112 5526881 := by
  decide +kernel
/-- Cell 1 at j = 533: u = 1 + 533*4 = 2133, B = 1228690, arrivals 95/95. -/
theorem cell1_arrivals :
    iter 95 1228690 = 1 ∧ iter 95 11058209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1228690 ↔ P 11058209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 54, value 4682. -/
theorem cell1_meet : iter 54 1228690 = iter 54 11058209 := by
  decide +kernel
/-- Cell 2 at j = 533: u = 7 + 533*8 = 4271, B = 2460178, arrivals 153/191. -/
theorem cell2_arrivals :
    iter 153 2460178 = 1 ∧ iter 191 22141601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2460178 ↔ P 22141601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 190, value 2. -/
theorem cell2_meet : iter 190 2460178 = iter 190 22141601 := by
  decide +kernel
/-- Cell 3 at j = 533: u = 11 + 533*16 = 8539, B = 4918546, arrivals 173/181. -/
theorem cell3_arrivals :
    iter 173 4918546 = 1 ∧ iter 181 44266913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4918546 ↔ P 44266913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 180, value 2. -/
theorem cell3_meet : iter 180 4918546 = iter 180 44266913 := by
  decide +kernel
/-- Cell 4 at j = 533: u = 19 + 533*32 = 17075, B = 9835282, arrivals 182/182. -/
theorem cell4_arrivals :
    iter 182 9835282 = 1 ∧ iter 182 88517537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9835282 ↔ P 88517537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 42, value 23393. -/
theorem cell4_meet : iter 42 9835282 = iter 42 88517537 := by
  decide +kernel
/-- Cell 5 at j = 533: u = 3 + 533*64 = 34115, B = 19650322, arrivals 137/64. -/
theorem cell5_arrivals :
    iter 137 19650322 = 1 ∧ iter 64 176852897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19650322 ↔ P 176852897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 19650322 ≠ iter k 176852897 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 533: u = 99 + 533*128 = 68323, B = 39354130, arrivals 165/130. -/
theorem cell6_arrivals :
    iter 165 39354130 = 1 ∧ iter 130 354187169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39354130 ↔ P 354187169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 39354130 ≠ iter k 354187169 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 533: u = 35 + 533*256 = 136483, B = 78614290, arrivals 115/93. -/
theorem cell7_arrivals :
    iter 115 78614290 = 1 ∧ iter 93 707528609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78614290 ↔ P 707528609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 114, value 2. -/
theorem cell7_meet : iter 114 78614290 = iter 114 707528609 := by
  decide +kernel
/-- Cell 8 at j = 533: u = 419 + 533*512 = 273315, B = 157429522, arrivals 186/186. -/
theorem cell8_arrivals :
    iter 186 157429522 = 1 ∧ iter 186 1416865697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 157429522 ↔ P 1416865697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 6649058. -/
theorem cell8_meet : iter 22 157429522 = iter 22 1416865697 := by
  decide +kernel
/-- Cell 9 at j = 533: u = 675 + 533*1024 = 546467, B = 314765074, arrivals 68/68. -/
theorem cell9_arrivals :
    iter 68 314765074 = 1 ∧ iter 68 2832885665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314765074 ↔ P 2832885665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 35, value 394346. -/
theorem cell9_meet : iter 35 314765074 = iter 35 2832885665 := by
  decide +kernel
/-- Cell 10 at j = 533: u = 163 + 533*2048 = 1091747, B = 628846354, arrivals 142/118. -/
theorem cell10_arrivals :
    iter 142 628846354 = 1 ∧ iter 118 5659617185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628846354 ↔ P 5659617185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 141, value 2. -/
theorem cell10_meet : iter 141 628846354 = iter 141 5659617185 := by
  decide +kernel
/-- Cell 11 at j = 533: u = 1187 + 533*4096 = 2184355, B = 1258188562, arrivals 105/116. -/
theorem cell11_arrivals :
    iter 105 1258188562 = 1 ∧ iter 116 11323697057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1258188562 ↔ P 11323697057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1258188562 ≠ iter k 11323697057 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 533: u = 7331 + 533*8192 = 4373667, B = 2519232274, arrivals 98/204. -/
theorem cell12_arrivals :
    iter 98 2519232274 = 1 ∧ iter 204 22673090465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2519232274 ↔ P 22673090465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 203, value 2. -/
theorem cell12_meet : iter 203 2519232274 = iter 203 22673090465 := by
  decide +kernel
/-- Cell 13 at j = 533: u = 3235 + 533*16384 = 8735907, B = 5031882514, arrivals 210/210. -/
theorem cell13_arrivals :
    iter 210 5031882514 = 1 ∧ iter 210 45286942625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5031882514 ↔ P 45286942625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 129, value 686. -/
theorem cell13_meet : iter 129 5031882514 = iter 129 45286942625 := by
  decide +kernel
/-- Cell 14 at j = 533: u = 11427 + 533*32768 = 17476771, B = 10066620178, arrivals 100/184. -/
theorem cell14_arrivals :
    iter 100 10066620178 = 1 ∧ iter 184 90599581601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10066620178 ↔ P 90599581601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 183, value 2. -/
theorem cell14_meet : iter 183 10066620178 = iter 183 90599581601 := by
  decide +kernel
/-- Cell 16 at j = 533: u = 27811 + 533*131072 = 69889187, B = 40256171794, arrivals 148/129. -/
theorem cell16_arrivals :
    iter 148 40256171794 = 1 ∧ iter 129 362305546145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 40256171794 ↔ P 362305546145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 40256171794 ≠ iter k 362305546145 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 533: u = 224419 + 533*262144 = 139947171, B = 80609570578, arrivals 111/125. -/
theorem cell17_arrivals :
    iter 111 80609570578 = 1 ∧ iter 125 725486135201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80609570578 ↔ P 725486135201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 124, value 2. -/
theorem cell17_meet : iter 124 80609570578 = iter 124 725486135201 := by
  decide +kernel
/-- Cell 18 at j = 533: u = 93347 + 533*524288 = 279538851, B = 161014378258, arrivals 142/272. -/
theorem cell18_arrivals :
    iter 142 161014378258 = 1 ∧ iter 272 1449129404321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 161014378258 ↔ P 1449129404321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 271, value 2. -/
theorem cell18_meet : iter 271 161014378258 = iter 271 1449129404321 := by
  decide +kernel
/-- Cell 28 at j = 533: u = 409824419 + 533*452984832 = 241850739875, B = 139306026168082, arrivals 163/163. -/
theorem cell28_arrivals :
    iter 163 139306026168082 = 1 ∧ iter 163 1253754235512737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139306026168082 ↔ P 1253754235512737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 49, value 7765469534. -/
theorem cell28_meet : iter 49 139306026168082 = iter 49 1253754235512737 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 533: [5, 6, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 19650322 ≠ iter k 176852897 ∧
    iter k 39354130 ≠ iter k 354187169 ∧
    iter k 1258188562 ≠ iter k 11323697057 ∧
    iter k 40256171794 ≠ iter k 362305546145 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ533
