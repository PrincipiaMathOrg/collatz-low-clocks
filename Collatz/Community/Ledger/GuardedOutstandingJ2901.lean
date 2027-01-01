set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2901.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2901, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2901 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2901.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2901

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










/-- Cell 0 at j = 2901: u = 0 + 2901*2 = 5802, B = 3342034, arrivals 98/174. -/
theorem cell0_arrivals :
    iter 98 3342034 = 1 ∧ iter 174 30078305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3342034 ↔ P 30078305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 173, value 2. -/
theorem cell0_meet : iter 173 3342034 = iter 173 30078305 := by
  decide +kernel
/-- Cell 1 at j = 2901: u = 1 + 2901*4 = 11605, B = 6684562, arrivals 145/145. -/
theorem cell1_arrivals :
    iter 145 6684562 = 1 ∧ iter 145 60161057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6684562 ↔ P 60161057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 72, value 17210. -/
theorem cell1_meet : iter 72 6684562 = iter 72 60161057 := by
  decide +kernel
/-- Cell 2 at j = 2901: u = 7 + 2901*8 = 23215, B = 13371922, arrivals 81/127. -/
theorem cell2_arrivals :
    iter 81 13371922 = 1 ∧ iter 127 120347297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13371922 ↔ P 120347297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 13371922 = iter 126 120347297 := by
  decide +kernel
/-- Cell 3 at j = 2901: u = 11 + 2901*16 = 46427, B = 26742034, arrivals 82/82. -/
theorem cell3_arrivals :
    iter 82 26742034 = 1 ∧ iter 82 240678305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26742034 ↔ P 240678305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 25, value 3811907. -/
theorem cell3_meet : iter 25 26742034 = iter 25 240678305 := by
  decide +kernel
/-- Cell 4 at j = 2901: u = 19 + 2901*32 = 92851, B = 53482258, arrivals 102/194. -/
theorem cell4_arrivals :
    iter 102 53482258 = 1 ∧ iter 194 481340321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53482258 ↔ P 481340321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 193, value 2. -/
theorem cell4_meet : iter 193 53482258 = iter 193 481340321 := by
  decide +kernel
/-- Cell 5 at j = 2901: u = 3 + 2901*64 = 185667, B = 106944274, arrivals 179/103. -/
theorem cell5_arrivals :
    iter 179 106944274 = 1 ∧ iter 103 962498465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106944274 ↔ P 962498465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 178, value 2. -/
theorem cell5_meet : iter 178 106944274 = iter 178 962498465 := by
  decide +kernel
/-- Cell 6 at j = 2901: u = 99 + 2901*128 = 371427, B = 213942034, arrivals 115/85. -/
theorem cell6_arrivals :
    iter 115 213942034 = 1 ∧ iter 85 1925478305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 213942034 ↔ P 1925478305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 114, value 2. -/
theorem cell6_meet : iter 114 213942034 = iter 114 1925478305 := by
  decide +kernel
/-- Cell 7 at j = 2901: u = 35 + 2901*256 = 742691, B = 427790098, arrivals 70/132. -/
theorem cell7_arrivals :
    iter 70 427790098 = 1 ∧ iter 132 3850110881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 427790098 ↔ P 3850110881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 131, value 2. -/
theorem cell7_meet : iter 131 427790098 = iter 131 3850110881 := by
  decide +kernel
/-- Cell 8 at j = 2901: u = 419 + 2901*512 = 1485731, B = 855781138, arrivals 171/87. -/
theorem cell8_arrivals :
    iter 171 855781138 = 1 ∧ iter 87 7702030241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 855781138 ↔ P 7702030241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 170, value 2. -/
theorem cell8_meet : iter 170 855781138 = iter 170 7702030241 := by
  decide +kernel
/-- Cell 9 at j = 2901: u = 675 + 2901*1024 = 2971299, B = 1711468306, arrivals 153/153. -/
theorem cell9_arrivals :
    iter 153 1711468306 = 1 ∧ iter 153 15403214753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1711468306 ↔ P 15403214753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 36142049. -/
theorem cell9_meet : iter 23 1711468306 = iter 23 15403214753 := by
  decide +kernel
/-- Cell 10 at j = 2901: u = 163 + 2901*2048 = 5941411, B = 3422252818, arrivals 192/192. -/
theorem cell10_arrivals :
    iter 192 3422252818 = 1 ∧ iter 192 30800275361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3422252818 ↔ P 30800275361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 91, value 110261. -/
theorem cell10_meet : iter 91 3422252818 = iter 91 30800275361 := by
  decide +kernel
/-- Cell 11 at j = 2901: u = 1187 + 2901*4096 = 11883683, B = 6845001490, arrivals 128/155. -/
theorem cell11_arrivals :
    iter 128 6845001490 = 1 ∧ iter 155 61605013409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6845001490 ↔ P 61605013409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6845001490 ≠ iter k 61605013409 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2901: u = 7331 + 2901*8192 = 23772323, B = 13692858130, arrivals 137/137. -/
theorem cell12_arrivals :
    iter 137 13692858130 = 1 ∧ iter 137 123235723169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13692858130 ↔ P 123235723169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 93, value 110288. -/
theorem cell12_meet : iter 93 13692858130 = iter 93 123235723169 := by
  decide +kernel
/-- Cell 13 at j = 2901: u = 3235 + 2901*16384 = 47533219, B = 27379134226, arrivals 187/111. -/
theorem cell13_arrivals :
    iter 187 27379134226 = 1 ∧ iter 111 246412208033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27379134226 ↔ P 246412208033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 186, value 2. -/
theorem cell13_meet : iter 186 27379134226 = iter 186 246412208033 := by
  decide +kernel
/-- Cell 14 at j = 2901: u = 11427 + 2901*32768 = 95071395, B = 54761123602, arrivals 158/196. -/
theorem cell14_arrivals :
    iter 158 54761123602 = 1 ∧ iter 196 492850112417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54761123602 ↔ P 492850112417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 195, value 2. -/
theorem cell14_meet : iter 195 54761123602 = iter 195 492850112417 := by
  decide +kernel
/-- Cell 16 at j = 2901: u = 27811 + 2901*131072 = 380267683, B = 219034185490, arrivals 114/206. -/
theorem cell16_arrivals :
    iter 114 219034185490 = 1 ∧ iter 206 1971307669409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 219034185490 ↔ P 1971307669409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 205, value 2. -/
theorem cell16_meet : iter 205 219034185490 = iter 205 1971307669409 := by
  decide +kernel
/-- Cell 17 at j = 2901: u = 224419 + 2901*262144 = 760704163, B = 438165597970, arrivals 142/218. -/
theorem cell17_arrivals :
    iter 142 438165597970 = 1 ∧ iter 218 3943490381729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 438165597970 ↔ P 3943490381729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 217, value 2. -/
theorem cell17_meet : iter 217 438165597970 = iter 217 3943490381729 := by
  decide +kernel
/-- Cell 18 at j = 2901: u = 93347 + 2901*524288 = 1521052835, B = 876126433042, arrivals 97/143. -/
theorem cell18_arrivals :
    iter 97 876126433042 = 1 ∧ iter 143 7885137897377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 876126433042 ↔ P 7885137897377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 142, value 2. -/
theorem cell18_meet : iter 142 876126433042 = iter 142 7885137897377 := by
  decide +kernel
/-- Cell 28 at j = 2901: u = 409824419 + 2901*452984832 = 1314518822051, B = 757162841501458, arrivals 289/224. -/
theorem cell28_arrivals :
    iter 289 757162841501458 = 1 ∧ iter 224 6814465573513121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 757162841501458 ↔ P 6814465573513121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 757162841501458 ≠ iter k 6814465573513121 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 2 opposite-parity cells at j = 2901: [11, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6845001490 ≠ iter k 61605013409 ∧
    iter k 757162841501458 ≠ iter k 6814465573513121 :=
  ⟨cell11_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2901
