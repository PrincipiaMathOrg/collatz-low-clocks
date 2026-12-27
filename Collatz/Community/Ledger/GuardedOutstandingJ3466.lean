set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3466.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3466, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3466 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3466.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3466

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










/-- Cell 0 at j = 3466: u = 0 + 3466*2 = 6932, B = 3992914, arrivals 179/168. -/
theorem cell0_arrivals :
    iter 179 3992914 = 1 ∧ iter 168 35936225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3992914 ↔ P 35936225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3992914 ≠ iter k 35936225 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3466: u = 1 + 3466*4 = 13865, B = 7986322, arrivals 150/188. -/
theorem cell1_arrivals :
    iter 150 7986322 = 1 ∧ iter 188 71876897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7986322 ↔ P 71876897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 187, value 2. -/
theorem cell1_meet : iter 187 7986322 = iter 187 71876897 := by
  decide +kernel
/-- Cell 2 at j = 3466: u = 7 + 3466*8 = 27735, B = 15975442, arrivals 113/281. -/
theorem cell2_arrivals :
    iter 113 15975442 = 1 ∧ iter 281 143778977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15975442 ↔ P 143778977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 280, value 2. -/
theorem cell2_meet : iter 280 15975442 = iter 280 143778977 := by
  decide +kernel
/-- Cell 3 at j = 3466: u = 11 + 3466*16 = 55467, B = 31949074, arrivals 106/182. -/
theorem cell3_arrivals :
    iter 106 31949074 = 1 ∧ iter 182 287541665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31949074 ↔ P 287541665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 181, value 2. -/
theorem cell3_meet : iter 181 31949074 = iter 181 287541665 := by
  decide +kernel
/-- Cell 4 at j = 3466: u = 19 + 3466*32 = 110931, B = 63896338, arrivals 134/115. -/
theorem cell4_arrivals :
    iter 134 63896338 = 1 ∧ iter 115 575067041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63896338 ↔ P 575067041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 63896338 ≠ iter k 575067041 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3466: u = 3 + 3466*64 = 221827, B = 127772434, arrivals 84/173. -/
theorem cell5_arrivals :
    iter 84 127772434 = 1 ∧ iter 173 1149951905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127772434 ↔ P 1149951905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 127772434 ≠ iter k 1149951905 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3466: u = 99 + 3466*128 = 443747, B = 255598354, arrivals 90/231. -/
theorem cell6_arrivals :
    iter 90 255598354 = 1 ∧ iter 231 2300385185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255598354 ↔ P 2300385185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 255598354 ≠ iter k 2300385185 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3466: u = 35 + 3466*256 = 887331, B = 511102738, arrivals 148/175. -/
theorem cell7_arrivals :
    iter 148 511102738 = 1 ∧ iter 175 4599924641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 511102738 ↔ P 4599924641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 511102738 ≠ iter k 4599924641 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3466: u = 419 + 3466*512 = 1775011, B = 1022406418, arrivals 287/157. -/
theorem cell8_arrivals :
    iter 287 1022406418 = 1 ∧ iter 157 9201657761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1022406418 ↔ P 9201657761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 286, value 2. -/
theorem cell8_meet : iter 286 1022406418 = iter 286 9201657761 := by
  decide +kernel
/-- Cell 9 at j = 3466: u = 675 + 3466*1024 = 3549859, B = 2044718866, arrivals 112/112. -/
theorem cell9_arrivals :
    iter 112 2044718866 = 1 ∧ iter 112 18402469793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2044718866 ↔ P 18402469793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 41, value 9726356. -/
theorem cell9_meet : iter 41 2044718866 = iter 41 18402469793 := by
  decide +kernel
/-- Cell 10 at j = 3466: u = 163 + 3466*2048 = 7098531, B = 4088753938, arrivals 300/189. -/
theorem cell10_arrivals :
    iter 300 4088753938 = 1 ∧ iter 189 36798785441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4088753938 ↔ P 36798785441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4088753938 ≠ iter k 36798785441 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3466: u = 1187 + 3466*4096 = 14197923, B = 8178003730, arrivals 90/90. -/
theorem cell11_arrivals :
    iter 90 8178003730 = 1 ∧ iter 90 73602033569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8178003730 ↔ P 73602033569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 61473620. -/
theorem cell11_meet : iter 34 8178003730 = iter 34 73602033569 := by
  decide +kernel
/-- Cell 12 at j = 3466: u = 7331 + 3466*8192 = 28400803, B = 16358862610, arrivals 142/142. -/
theorem cell12_arrivals :
    iter 142 16358862610 = 1 ∧ iter 142 147229763489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16358862610 ↔ P 147229763489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 75, value 21665. -/
theorem cell12_meet : iter 75 16358862610 = iter 75 147229763489 := by
  decide +kernel
/-- Cell 13 at j = 3466: u = 3235 + 3466*16384 = 56790179, B = 32711143186, arrivals 124/162. -/
theorem cell13_arrivals :
    iter 124 32711143186 = 1 ∧ iter 162 294400288673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32711143186 ↔ P 294400288673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 161, value 2. -/
theorem cell13_meet : iter 161 32711143186 = iter 161 294400288673 := by
  decide +kernel
/-- Cell 14 at j = 3466: u = 11427 + 3466*32768 = 113585315, B = 65425141522, arrivals 163/125. -/
theorem cell14_arrivals :
    iter 163 65425141522 = 1 ∧ iter 125 588826273697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65425141522 ↔ P 588826273697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 162, value 2. -/
theorem cell14_meet : iter 162 65425141522 = iter 162 588826273697 := by
  decide +kernel
/-- Cell 16 at j = 3466: u = 27811 + 3466*131072 = 454323363, B = 261690257170, arrivals 127/127. -/
theorem cell16_arrivals :
    iter 127 261690257170 = 1 ∧ iter 127 2355212314529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261690257170 ↔ P 2355212314529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 61472243. -/
theorem cell16_meet : iter 39 261690257170 = iter 39 2355212314529 := by
  decide +kernel
/-- Cell 17 at j = 3466: u = 224419 + 3466*262144 = 908815523, B = 523477741330, arrivals 128/296. -/
theorem cell17_arrivals :
    iter 128 523477741330 = 1 ∧ iter 296 4711299671969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523477741330 ↔ P 4711299671969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 295, value 2. -/
theorem cell17_meet : iter 295 523477741330 = iter 295 4711299671969 := by
  decide +kernel
/-- Cell 18 at j = 3466: u = 93347 + 3466*524288 = 1817275555, B = 1046750719762, arrivals 197/197. -/
theorem cell18_arrivals :
    iter 197 1046750719762 = 1 ∧ iter 197 9420756477857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1046750719762 ↔ P 9420756477857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 168, value 911. -/
theorem cell18_meet : iter 168 1046750719762 = iter 168 9420756477857 := by
  decide +kernel
/-- Cell 28 at j = 3466: u = 409824419 + 3466*452984832 = 1570455252131, B = 904582225227538, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 904582225227538 = 1 ∧ iter 202 8141240027047841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 904582225227538 ↔ P 8141240027047841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 57, value 5318261219. -/
theorem cell28_meet : iter 57 904582225227538 = iter 57 8141240027047841 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3466: [0, 4, 5, 6, 7, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3992914 ≠ iter k 35936225 ∧
    iter k 63896338 ≠ iter k 575067041 ∧
    iter k 127772434 ≠ iter k 1149951905 ∧
    iter k 255598354 ≠ iter k 2300385185 ∧
    iter k 511102738 ≠ iter k 4599924641 ∧
    iter k 4088753938 ≠ iter k 36798785441 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ3466
