set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 66.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 66, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 66 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 66.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ66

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










/-- Cell 0 at j = 66: u = 0 + 66*2 = 132, B = 76114, arrivals 129/129. -/
theorem cell0_arrivals :
    iter 129 76114 = 1 ∧ iter 129 685025 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76114 ↔ P 685025 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 63, value 47. -/
theorem cell0_meet : iter 63 76114 = iter 63 685025 := by
  decide +kernel
/-- Cell 1 at j = 66: u = 1 + 66*4 = 265, B = 152722, arrivals 41/41. -/
theorem cell1_arrivals :
    iter 41 152722 = 1 ∧ iter 41 1374497 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152722 ↔ P 1374497 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 18, value 11468. -/
theorem cell1_meet : iter 18 152722 = iter 18 1374497 := by
  decide +kernel
/-- Cell 2 at j = 66: u = 7 + 66*8 = 535, B = 308242, arrivals 131/74. -/
theorem cell2_arrivals :
    iter 131 308242 = 1 ∧ iter 74 2774177 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308242 ↔ P 2774177 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 308242 ≠ iter k 2774177 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 66: u = 11 + 66*16 = 1067, B = 614674, arrivals 132/59. -/
theorem cell3_arrivals :
    iter 132 614674 = 1 ∧ iter 59 5532065 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614674 ↔ P 5532065 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 614674 ≠ iter k 5532065 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 66: u = 19 + 66*32 = 2131, B = 1227538, arrivals 133/171. -/
theorem cell4_arrivals :
    iter 133 1227538 = 1 ∧ iter 171 11047841 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1227538 ↔ P 11047841 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 170, value 2. -/
theorem cell4_meet : iter 170 1227538 = iter 170 11047841 := by
  decide +kernel
/-- Cell 5 at j = 66: u = 3 + 66*64 = 4227, B = 2434834, arrivals 96/96. -/
theorem cell5_arrivals :
    iter 96 2434834 = 1 ∧ iter 96 21913505 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2434834 ↔ P 21913505 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 520607. -/
theorem cell5_meet : iter 26 2434834 = iter 26 21913505 := by
  decide +kernel
/-- Cell 6 at j = 66: u = 99 + 66*128 = 8547, B = 4923154, arrivals 135/135. -/
theorem cell6_arrivals :
    iter 135 4923154 = 1 ∧ iter 135 44308385 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4923154 ↔ P 44308385 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 701765. -/
theorem cell6_meet : iter 25 4923154 = iter 25 44308385 := by
  decide +kernel
/-- Cell 7 at j = 66: u = 35 + 66*256 = 16931, B = 9752338, arrivals 201/79. -/
theorem cell7_arrivals :
    iter 201 9752338 = 1 ∧ iter 79 87771041 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9752338 ↔ P 87771041 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 200, value 2. -/
theorem cell7_meet : iter 200 9752338 = iter 200 87771041 := by
  decide +kernel
/-- Cell 8 at j = 66: u = 419 + 66*512 = 34211, B = 19705618, arrivals 156/110. -/
theorem cell8_arrivals :
    iter 156 19705618 = 1 ∧ iter 110 177350561 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19705618 ↔ P 177350561 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 155, value 2. -/
theorem cell8_meet : iter 155 19705618 = iter 155 177350561 := by
  decide +kernel
/-- Cell 9 at j = 66: u = 675 + 66*1024 = 68259, B = 39317266, arrivals 100/241. -/
theorem cell9_arrivals :
    iter 100 39317266 = 1 ∧ iter 241 353855393 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39317266 ↔ P 353855393 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 39317266 ≠ iter k 353855393 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 66: u = 163 + 66*2048 = 135331, B = 77950738, arrivals 204/120. -/
theorem cell10_arrivals :
    iter 204 77950738 = 1 ∧ iter 120 701556641 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77950738 ↔ P 701556641 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 203, value 2. -/
theorem cell10_meet : iter 203 77950738 = iter 203 701556641 := by
  decide +kernel
/-- Cell 11 at j = 66: u = 1187 + 66*4096 = 271523, B = 156397330, arrivals 140/151. -/
theorem cell11_arrivals :
    iter 140 156397330 = 1 ∧ iter 151 1407575969 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 156397330 ↔ P 1407575969 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 156397330 ≠ iter k 1407575969 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 66: u = 7331 + 66*8192 = 548003, B = 315649810, arrivals 103/206. -/
theorem cell12_arrivals :
    iter 103 315649810 = 1 ∧ iter 206 2840848289 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 315649810 ↔ P 2840848289 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 315649810 ≠ iter k 2840848289 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 66: u = 3235 + 66*16384 = 1084579, B = 624717586, arrivals 104/180. -/
theorem cell13_arrivals :
    iter 104 624717586 = 1 ∧ iter 180 5622458273 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624717586 ↔ P 5622458273 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 179, value 2. -/
theorem cell13_meet : iter 179 624717586 = iter 179 5622458273 := by
  decide +kernel
/-- Cell 14 at j = 66: u = 11427 + 66*32768 = 2174115, B = 1252290322, arrivals 143/143. -/
theorem cell14_arrivals :
    iter 143 1252290322 = 1 ∧ iter 143 11270612897 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1252290322 ↔ P 11270612897 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 36, value 784451. -/
theorem cell14_meet : iter 36 1252290322 = iter 36 11270612897 := by
  decide +kernel
/-- Cell 16 at j = 66: u = 27811 + 66*131072 = 8678563, B = 4998852370, arrivals 145/229. -/
theorem cell16_arrivals :
    iter 145 4998852370 = 1 ∧ iter 229 44989671329 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4998852370 ↔ P 44989671329 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 228, value 2. -/
theorem cell16_meet : iter 228 4998852370 = iter 228 44989671329 := by
  decide +kernel
/-- Cell 17 at j = 66: u = 224419 + 66*262144 = 17525923, B = 10094931730, arrivals 119/122. -/
theorem cell17_arrivals :
    iter 119 10094931730 = 1 ∧ iter 122 90854385569 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10094931730 ↔ P 90854385569 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 10094931730 ≠ iter k 90854385569 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 66: u = 93347 + 66*524288 = 34696355, B = 19985100562, arrivals 193/231. -/
theorem cell18_arrivals :
    iter 193 19985100562 = 1 ∧ iter 231 179865905057 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19985100562 ↔ P 179865905057 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 230, value 2. -/
theorem cell18_meet : iter 230 19985100562 = iter 230 179865905057 := by
  decide +kernel
/-- Cell 28 at j = 66: u = 409824419 + 66*452984832 = 30306823331, B = 17456730238738, arrivals 228/228. -/
theorem cell28_arrivals :
    iter 228 17456730238738 = 1 ∧ iter 228 157110572148641 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17456730238738 ↔ P 157110572148641 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 62, value 2338094531. -/
theorem cell28_meet : iter 62 17456730238738 = iter 62 157110572148641 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 66: [2, 3, 9, 11, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 308242 ≠ iter k 2774177 ∧
    iter k 614674 ≠ iter k 5532065 ∧
    iter k 39317266 ≠ iter k 353855393 ∧
    iter k 156397330 ≠ iter k 1407575969 ∧
    iter k 315649810 ≠ iter k 2840848289 ∧
    iter k 10094931730 ≠ iter k 90854385569 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ66
