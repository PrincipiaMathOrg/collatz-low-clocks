set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 845.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 845, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 845 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 845.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ845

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










/-- Cell 0 at j = 845: u = 0 + 845*2 = 1690, B = 973522, arrivals 120/131. -/
theorem cell0_arrivals :
    iter 120 973522 = 1 ∧ iter 131 8761697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 973522 ↔ P 8761697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 973522 ≠ iter k 8761697 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 845: u = 1 + 845*4 = 3381, B = 1947538, arrivals 75/102. -/
theorem cell1_arrivals :
    iter 75 1947538 = 1 ∧ iter 102 17527841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1947538 ↔ P 17527841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1947538 ≠ iter k 17527841 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 845: u = 7 + 845*8 = 6767, B = 3897874, arrivals 68/103. -/
theorem cell2_arrivals :
    iter 68 3897874 = 1 ∧ iter 103 35080865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3897874 ↔ P 35080865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 3897874 ≠ iter k 35080865 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 845: u = 11 + 845*16 = 13531, B = 7793938, arrivals 118/142. -/
theorem cell3_arrivals :
    iter 118 7793938 = 1 ∧ iter 142 70145441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7793938 ↔ P 70145441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 141, value 2. -/
theorem cell3_meet : iter 141 7793938 = iter 141 70145441 := by
  decide +kernel
/-- Cell 4 at j = 845: u = 19 + 845*32 = 27059, B = 15586066, arrivals 86/105. -/
theorem cell4_arrivals :
    iter 86 15586066 = 1 ∧ iter 105 140274593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15586066 ↔ P 140274593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 15586066 ≠ iter k 140274593 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 845: u = 3 + 845*64 = 54083, B = 31151890, arrivals 136/136. -/
theorem cell5_arrivals :
    iter 136 31151890 = 1 ∧ iter 136 280367009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31151890 ↔ P 280367009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 107, value 911. -/
theorem cell5_meet : iter 107 31151890 = iter 107 280367009 := by
  decide +kernel
/-- Cell 6 at j = 845: u = 99 + 845*128 = 108259, B = 62357266, arrivals 248/137. -/
theorem cell6_arrivals :
    iter 248 62357266 = 1 ∧ iter 137 561215393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62357266 ↔ P 561215393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 62357266 ≠ iter k 561215393 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 845: u = 35 + 845*256 = 216355, B = 124620562, arrivals 184/127. -/
theorem cell7_arrivals :
    iter 184 124620562 = 1 ∧ iter 127 1121585057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124620562 ↔ P 1121585057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 124620562 ≠ iter k 1121585057 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 845: u = 419 + 845*512 = 433059, B = 249442066, arrivals 90/139. -/
theorem cell8_arrivals :
    iter 90 249442066 = 1 ∧ iter 139 2244978593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249442066 ↔ P 2244978593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 249442066 ≠ iter k 2244978593 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 845: u = 675 + 845*1024 = 865955, B = 498790162, arrivals 213/213. -/
theorem cell9_arrivals :
    iter 213 498790162 = 1 ∧ iter 213 4489111457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498790162 ↔ P 4489111457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 42, value 1186328. -/
theorem cell9_meet : iter 42 498790162 = iter 42 4489111457 := by
  decide +kernel
/-- Cell 10 at j = 845: u = 163 + 845*2048 = 1730723, B = 996896530, arrivals 187/111. -/
theorem cell10_arrivals :
    iter 187 996896530 = 1 ∧ iter 111 8972068769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 996896530 ↔ P 8972068769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 186, value 2. -/
theorem cell10_meet : iter 186 996896530 = iter 186 8972068769 := by
  decide +kernel
/-- Cell 11 at j = 845: u = 1187 + 845*4096 = 3462307, B = 1994288914, arrivals 142/177. -/
theorem cell11_arrivals :
    iter 142 1994288914 = 1 ∧ iter 177 17948600225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1994288914 ↔ P 17948600225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1994288914 ≠ iter k 17948600225 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 845: u = 7331 + 845*8192 = 6929571, B = 3991432978, arrivals 113/243. -/
theorem cell12_arrivals :
    iter 113 3991432978 = 1 ∧ iter 243 35922896801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3991432978 ↔ P 35922896801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 242, value 2. -/
theorem cell12_meet : iter 242 3991432978 = iter 242 35922896801 := by
  decide +kernel
/-- Cell 13 at j = 845: u = 3235 + 845*16384 = 13847715, B = 7976283922, arrivals 114/144. -/
theorem cell13_arrivals :
    iter 114 7976283922 = 1 ∧ iter 144 71786555297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7976283922 ↔ P 71786555297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 143, value 2. -/
theorem cell13_meet : iter 143 7976283922 = iter 143 71786555297 := by
  decide +kernel
/-- Cell 14 at j = 845: u = 11427 + 845*32768 = 27700387, B = 15955422994, arrivals 118/145. -/
theorem cell14_arrivals :
    iter 118 15955422994 = 1 ∧ iter 145 143598806945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15955422994 ↔ P 143598806945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 15955422994 ≠ iter k 143598806945 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 845: u = 27811 + 845*131072 = 110783651, B = 63811383058, arrivals 147/117. -/
theorem cell16_arrivals :
    iter 147 63811383058 = 1 ∧ iter 117 574302447521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63811383058 ↔ P 574302447521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 146, value 2. -/
theorem cell16_meet : iter 146 63811383058 = iter 146 574302447521 := by
  decide +kernel
/-- Cell 17 at j = 845: u = 224419 + 845*262144 = 221736099, B = 127719993106, arrivals 156/156. -/
theorem cell17_arrivals :
    iter 156 127719993106 = 1 ∧ iter 156 1149479937953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127719993106 ↔ P 1149479937953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 64, value 158393. -/
theorem cell17_meet : iter 64 127719993106 = iter 64 1149479937953 := by
  decide +kernel
/-- Cell 18 at j = 845: u = 93347 + 845*524288 = 443116707, B = 255235223314, arrivals 119/260. -/
theorem cell18_arrivals :
    iter 119 255235223314 = 1 ∧ iter 260 2297117009825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255235223314 ↔ P 2297117009825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 255235223314 ≠ iter k 2297117009825 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 845: u = 409824419 + 845*452984832 = 383182007459, B = 220712836296466, arrivals 138/265. -/
theorem cell28_arrivals :
    iter 138 220712836296466 = 1 ∧ iter 265 1986415526668193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220712836296466 ↔ P 1986415526668193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 220712836296466 ≠ iter k 1986415526668193 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 845: [0, 1, 2, 4, 6, 7, 8, 11, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 973522 ≠ iter k 8761697 ∧
    iter k 1947538 ≠ iter k 17527841 ∧
    iter k 3897874 ≠ iter k 35080865 ∧
    iter k 15586066 ≠ iter k 140274593 ∧
    iter k 62357266 ≠ iter k 561215393 ∧
    iter k 124620562 ≠ iter k 1121585057 ∧
    iter k 249442066 ≠ iter k 2244978593 ∧
    iter k 1994288914 ≠ iter k 17948600225 ∧
    iter k 15955422994 ≠ iter k 143598806945 ∧
    iter k 255235223314 ≠ iter k 2297117009825 ∧
    iter k 220712836296466 ≠ iter k 1986415526668193 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ845
