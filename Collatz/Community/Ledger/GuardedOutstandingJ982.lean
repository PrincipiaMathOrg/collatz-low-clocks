set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 982.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 982, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 982 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 982.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ982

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










/-- Cell 0 at j = 982: u = 0 + 982*2 = 1964, B = 1131346, arrivals 163/163. -/
theorem cell0_arrivals :
    iter 163 1131346 = 1 ∧ iter 163 10182113 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1131346 ↔ P 10182113 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 53, value 8621. -/
theorem cell0_meet : iter 53 1131346 = iter 53 10182113 := by
  decide +kernel
/-- Cell 1 at j = 982: u = 1 + 982*4 = 3929, B = 2263186, arrivals 91/61. -/
theorem cell1_arrivals :
    iter 91 2263186 = 1 ∧ iter 61 20368673 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2263186 ↔ P 20368673 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 90, value 2. -/
theorem cell1_meet : iter 90 2263186 = iter 90 20368673 := by
  decide +kernel
/-- Cell 2 at j = 982: u = 7 + 982*8 = 7863, B = 4529170, arrivals 62/111. -/
theorem cell2_arrivals :
    iter 62 4529170 = 1 ∧ iter 111 40762529 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4529170 ↔ P 40762529 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4529170 ≠ iter k 40762529 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 982: u = 11 + 982*16 = 15723, B = 9056530, arrivals 166/166. -/
theorem cell3_arrivals :
    iter 166 9056530 = 1 ∧ iter 166 81508769 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9056530 ↔ P 81508769 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 120, value 5690. -/
theorem cell3_meet : iter 120 9056530 = iter 120 81508769 := by
  decide +kernel
/-- Cell 4 at j = 982: u = 19 + 982*32 = 31443, B = 18111250, arrivals 91/94. -/
theorem cell4_arrivals :
    iter 91 18111250 = 1 ∧ iter 94 163001249 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18111250 ↔ P 163001249 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 18111250 ≠ iter k 163001249 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 982: u = 3 + 982*64 = 62851, B = 36202258, arrivals 114/114. -/
theorem cell5_arrivals :
    iter 114 36202258 = 1 ∧ iter 114 325820321 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36202258 ↔ P 325820321 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 48, value 36326. -/
theorem cell5_meet : iter 48 36202258 = iter 48 325820321 := by
  decide +kernel
/-- Cell 6 at j = 982: u = 99 + 982*128 = 125795, B = 72458002, arrivals 142/115. -/
theorem cell6_arrivals :
    iter 142 72458002 = 1 ∧ iter 115 652122017 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72458002 ↔ P 652122017 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 72458002 ≠ iter k 652122017 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 982: u = 35 + 982*256 = 251427, B = 144822034, arrivals 151/51. -/
theorem cell7_arrivals :
    iter 151 144822034 = 1 ∧ iter 51 1303398305 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144822034 ↔ P 1303398305 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 150, value 2. -/
theorem cell7_meet : iter 150 144822034 = iter 150 1303398305 := by
  decide +kernel
/-- Cell 8 at j = 982: u = 419 + 982*512 = 503203, B = 289845010, arrivals 114/209. -/
theorem cell8_arrivals :
    iter 114 289845010 = 1 ∧ iter 209 2608605089 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289845010 ↔ P 2608605089 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 289845010 ≠ iter k 2608605089 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 982: u = 675 + 982*1024 = 1006243, B = 579596050, arrivals 153/126. -/
theorem cell9_arrivals :
    iter 153 579596050 = 1 ∧ iter 126 5216364449 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 579596050 ↔ P 5216364449 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 579596050 ≠ iter k 5216364449 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 982: u = 163 + 982*2048 = 2011299, B = 1158508306, arrivals 154/219. -/
theorem cell10_arrivals :
    iter 154 1158508306 = 1 ∧ iter 219 10426574753 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1158508306 ↔ P 10426574753 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1158508306 ≠ iter k 10426574753 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 982: u = 1187 + 982*4096 = 4023459, B = 2317512466, arrivals 120/120. -/
theorem cell11_arrivals :
    iter 120 2317512466 = 1 ∧ iter 120 20857612193 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2317512466 ↔ P 20857612193 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 89, value 11063. -/
theorem cell11_meet : iter 89 2317512466 = iter 89 20857612193 := by
  decide +kernel
/-- Cell 12 at j = 982: u = 7331 + 982*8192 = 8051875, B = 4637880082, arrivals 148/121. -/
theorem cell12_arrivals :
    iter 148 4637880082 = 1 ∧ iter 121 41740920737 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4637880082 ↔ P 41740920737 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4637880082 ≠ iter k 41740920737 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 982: u = 3235 + 982*16384 = 16092323, B = 9269178130, arrivals 157/157. -/
theorem cell13_arrivals :
    iter 157 9269178130 = 1 ∧ iter 157 83422603169 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9269178130 ↔ P 83422603169 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 98, value 20999. -/
theorem cell13_meet : iter 98 9269178130 = iter 98 83422603169 := by
  decide +kernel
/-- Cell 14 at j = 982: u = 11427 + 982*32768 = 32189603, B = 18541211410, arrivals 120/185. -/
theorem cell14_arrivals :
    iter 120 18541211410 = 1 ∧ iter 185 166870902689 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18541211410 ↔ P 166870902689 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 18541211410 ≠ iter k 166870902689 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 982: u = 27811 + 982*131072 = 128740515, B = 74154536722, arrivals 125/125. -/
theorem cell16_arrivals :
    iter 125 74154536722 = 1 ∧ iter 125 667390830497 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74154536722 ↔ P 667390830497 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 56, value 871946. -/
theorem cell16_meet : iter 56 74154536722 = iter 56 667390830497 := by
  decide +kernel
/-- Cell 17 at j = 982: u = 224419 + 982*262144 = 257649827, B = 148406300434, arrivals 161/329. -/
theorem cell17_arrivals :
    iter 161 148406300434 = 1 ∧ iter 329 1335656703905 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148406300434 ↔ P 1335656703905 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 328, value 2. -/
theorem cell17_meet : iter 328 148406300434 = iter 328 1335656703905 := by
  decide +kernel
/-- Cell 18 at j = 982: u = 93347 + 982*524288 = 514944163, B = 296607837970, arrivals 162/200. -/
theorem cell18_arrivals :
    iter 162 296607837970 = 1 ∧ iter 200 2669470541729 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296607837970 ↔ P 2669470541729 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 296607837970 = iter 199 2669470541729 := by
  decide +kernel
/-- Cell 28 at j = 982: u = 409824419 + 982*452984832 = 445240929443, B = 256458775359250, arrivals 194/186. -/
theorem cell28_arrivals :
    iter 194 256458775359250 = 1 ∧ iter 186 2308128978233249 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256458775359250 ↔ P 2308128978233249 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 193, value 2. -/
theorem cell28_meet : iter 193 256458775359250 = iter 193 2308128978233249 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 982: [2, 4, 6, 8, 9, 10, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4529170 ≠ iter k 40762529 ∧
    iter k 18111250 ≠ iter k 163001249 ∧
    iter k 72458002 ≠ iter k 652122017 ∧
    iter k 289845010 ≠ iter k 2608605089 ∧
    iter k 579596050 ≠ iter k 5216364449 ∧
    iter k 1158508306 ≠ iter k 10426574753 ∧
    iter k 4637880082 ≠ iter k 41740920737 ∧
    iter k 18541211410 ≠ iter k 166870902689 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ982
