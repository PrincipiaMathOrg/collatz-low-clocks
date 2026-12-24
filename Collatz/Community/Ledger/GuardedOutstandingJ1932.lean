set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1932.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1932, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1932 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1932.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1932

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










/-- Cell 0 at j = 1932: u = 0 + 1932*2 = 3864, B = 2225746, arrivals 126/110. -/
theorem cell0_arrivals :
    iter 126 2225746 = 1 ∧ iter 110 20031713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2225746 ↔ P 20031713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 125, value 2. -/
theorem cell0_meet : iter 125 2225746 = iter 125 20031713 := by
  decide +kernel
/-- Cell 1 at j = 1932: u = 1 + 1932*4 = 7729, B = 4451986, arrivals 81/127. -/
theorem cell1_arrivals :
    iter 81 4451986 = 1 ∧ iter 127 40067873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4451986 ↔ P 40067873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 126, value 2. -/
theorem cell1_meet : iter 126 4451986 = iter 126 40067873 := by
  decide +kernel
/-- Cell 2 at j = 1932: u = 7 + 1932*8 = 15463, B = 8906770, arrivals 66/112. -/
theorem cell2_arrivals :
    iter 66 8906770 = 1 ∧ iter 112 80160929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8906770 ↔ P 80160929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 111, value 2. -/
theorem cell2_meet : iter 111 8906770 = iter 111 80160929 := by
  decide +kernel
/-- Cell 3 at j = 1932: u = 11 + 1932*16 = 30923, B = 17811730, arrivals 121/113. -/
theorem cell3_arrivals :
    iter 121 17811730 = 1 ∧ iter 113 160305569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17811730 ↔ P 160305569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 120, value 2. -/
theorem cell3_meet : iter 120 17811730 = iter 120 160305569 := by
  decide +kernel
/-- Cell 4 at j = 1932: u = 19 + 1932*32 = 61843, B = 35621650, arrivals 122/130. -/
theorem cell4_arrivals :
    iter 122 35621650 = 1 ∧ iter 130 320594849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35621650 ↔ P 320594849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 129, value 2. -/
theorem cell4_meet : iter 129 35621650 = iter 129 320594849 := by
  decide +kernel
/-- Cell 5 at j = 1932: u = 3 + 1932*64 = 123651, B = 71223058, arrivals 115/115. -/
theorem cell5_arrivals :
    iter 115 71223058 = 1 ∧ iter 115 641007521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71223058 ↔ P 641007521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 1128044. -/
theorem cell5_meet : iter 25 71223058 = iter 25 641007521 := by
  decide +kernel
/-- Cell 6 at j = 1932: u = 99 + 1932*128 = 247395, B = 142499602, arrivals 227/227. -/
theorem cell6_arrivals :
    iter 227 142499602 = 1 ∧ iter 227 1282496417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142499602 ↔ P 1282496417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 20, value 8024654. -/
theorem cell6_meet : iter 20 142499602 = iter 20 1282496417 := by
  decide +kernel
/-- Cell 7 at j = 1932: u = 35 + 1932*256 = 494627, B = 284905234, arrivals 171/171. -/
theorem cell7_arrivals :
    iter 171 284905234 = 1 ∧ iter 171 2564147105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284905234 ↔ P 2564147105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 28522694. -/
theorem cell7_meet : iter 16 284905234 = iter 16 2564147105 := by
  decide +kernel
/-- Cell 8 at j = 1932: u = 419 + 1932*512 = 989603, B = 570011410, arrivals 145/88. -/
theorem cell8_arrivals :
    iter 145 570011410 = 1 ∧ iter 88 5130102689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 570011410 ↔ P 5130102689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 570011410 ≠ iter k 5130102689 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1932: u = 675 + 1932*1024 = 1979043, B = 1139928850, arrivals 135/135. -/
theorem cell9_arrivals :
    iter 135 1139928850 = 1 ∧ iter 135 10259359649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1139928850 ↔ P 10259359649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 113, value 173. -/
theorem cell9_meet : iter 113 1139928850 = iter 113 10259359649 := by
  decide +kernel
/-- Cell 10 at j = 1932: u = 163 + 1932*2048 = 3956899, B = 2279173906, arrivals 136/104. -/
theorem cell10_arrivals :
    iter 136 2279173906 = 1 ∧ iter 104 20512565153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2279173906 ↔ P 20512565153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 135, value 2. -/
theorem cell10_meet : iter 135 2279173906 = iter 135 20512565153 := by
  decide +kernel
/-- Cell 11 at j = 1932: u = 1187 + 1932*4096 = 7914659, B = 4558843666, arrivals 91/105. -/
theorem cell11_arrivals :
    iter 91 4558843666 = 1 ∧ iter 105 41029592993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4558843666 ↔ P 41029592993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 104, value 2. -/
theorem cell11_meet : iter 104 4558843666 = iter 104 41029592993 := by
  decide +kernel
/-- Cell 12 at j = 1932: u = 7331 + 1932*8192 = 15834275, B = 9120542482, arrivals 76/130. -/
theorem cell12_arrivals :
    iter 76 9120542482 = 1 ∧ iter 130 82084882337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9120542482 ↔ P 82084882337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 129, value 2. -/
theorem cell12_meet : iter 129 9120542482 = iter 129 82084882337 := by
  decide +kernel
/-- Cell 13 at j = 1932: u = 3235 + 1932*16384 = 31657123, B = 18234502930, arrivals 123/158. -/
theorem cell13_arrivals :
    iter 123 18234502930 = 1 ∧ iter 158 164110526369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18234502930 ↔ P 164110526369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18234502930 ≠ iter k 164110526369 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1932: u = 11427 + 1932*32768 = 63319203, B = 36471861010, arrivals 140/108. -/
theorem cell14_arrivals :
    iter 140 36471861010 = 1 ∧ iter 108 328246749089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36471861010 ↔ P 328246749089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 139, value 2. -/
theorem cell14_meet : iter 139 36471861010 = iter 139 328246749089 := by
  decide +kernel
/-- Cell 16 at j = 1932: u = 27811 + 1932*131072 = 253258915, B = 145877135122, arrivals 164/164. -/
theorem cell16_arrivals :
    iter 164 145877135122 = 1 ∧ iter 164 1312894216097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145877135122 ↔ P 1312894216097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 63, value 3256382. -/
theorem cell16_meet : iter 63 145877135122 = iter 63 1312894216097 := by
  decide +kernel
/-- Cell 17 at j = 1932: u = 224419 + 1932*262144 = 506686627, B = 291851497234, arrivals 81/181. -/
theorem cell17_arrivals :
    iter 81 291851497234 = 1 ∧ iter 181 2626663475105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291851497234 ↔ P 2626663475105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 180, value 2. -/
theorem cell17_meet : iter 180 291851497234 = iter 180 2626663475105 := by
  decide +kernel
/-- Cell 18 at j = 1932: u = 93347 + 1932*524288 = 1013017763, B = 583498231570, arrivals 128/266. -/
theorem cell18_arrivals :
    iter 128 583498231570 = 1 ∧ iter 266 5251484084129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 583498231570 ↔ P 5251484084129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 265, value 2. -/
theorem cell18_meet : iter 265 583498231570 = iter 265 5251484084129 := by
  decide +kernel
/-- Cell 28 at j = 1932: u = 409824419 + 1932*452984832 = 875576519843, B = 504332075429650, arrivals 290/225. -/
theorem cell28_arrivals :
    iter 290 504332075429650 = 1 ∧ iter 225 4538988678866849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504332075429650 ↔ P 4538988678866849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 504332075429650 ≠ iter k 4538988678866849 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 3 opposite-parity cells at j = 1932: [8, 13, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 570011410 ≠ iter k 5130102689 ∧
    iter k 18234502930 ≠ iter k 164110526369 ∧
    iter k 504332075429650 ≠ iter k 4538988678866849 :=
  ⟨cell8_never_meet k, cell13_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1932
