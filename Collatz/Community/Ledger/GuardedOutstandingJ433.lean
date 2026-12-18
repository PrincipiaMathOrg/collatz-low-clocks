set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 433.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 433, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 433 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 433.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ433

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










/-- Cell 0 at j = 433: u = 0 + 433*2 = 866, B = 498898, arrivals 76/108. -/
theorem cell0_arrivals :
    iter 76 498898 = 1 ∧ iter 108 4490081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498898 ↔ P 4490081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 107, value 2. -/
theorem cell0_meet : iter 107 498898 = iter 107 4490081 := by
  decide +kernel
/-- Cell 1 at j = 433: u = 1 + 433*4 = 1733, B = 998290, arrivals 63/147. -/
theorem cell1_arrivals :
    iter 63 998290 = 1 ∧ iter 147 8984609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 998290 ↔ P 8984609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 146, value 2. -/
theorem cell1_meet : iter 146 998290 = iter 146 8984609 := by
  decide +kernel
/-- Cell 2 at j = 433: u = 7 + 433*8 = 3471, B = 1999378, arrivals 78/148. -/
theorem cell2_arrivals :
    iter 78 1999378 = 1 ∧ iter 148 17994401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1999378 ↔ P 17994401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 147, value 2. -/
theorem cell2_meet : iter 147 1999378 = iter 147 17994401 := by
  decide +kernel
/-- Cell 3 at j = 433: u = 11 + 433*16 = 6939, B = 3996946, arrivals 149/149. -/
theorem cell3_arrivals :
    iter 149 3996946 = 1 ∧ iter 149 35972513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3996946 ↔ P 35972513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 67, value 12197. -/
theorem cell3_meet : iter 67 3996946 = iter 67 35972513 := by
  decide +kernel
/-- Cell 4 at j = 433: u = 19 + 433*32 = 13875, B = 7992082, arrivals 142/123. -/
theorem cell4_arrivals :
    iter 142 7992082 = 1 ∧ iter 123 71928737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7992082 ↔ P 71928737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 7992082 ≠ iter k 71928737 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 433: u = 3 + 433*64 = 27715, B = 15963922, arrivals 81/81. -/
theorem cell5_arrivals :
    iter 81 15963922 = 1 ∧ iter 81 143675297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15963922 ↔ P 143675297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 22, value 2022716. -/
theorem cell5_meet : iter 22 15963922 = iter 22 143675297 := by
  decide +kernel
/-- Cell 6 at j = 433: u = 99 + 433*128 = 55523, B = 31981330, arrivals 171/68. -/
theorem cell6_arrivals :
    iter 171 31981330 = 1 ∧ iter 68 287831969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31981330 ↔ P 287831969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 31981330 ≠ iter k 287831969 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 433: u = 35 + 433*256 = 110883, B = 63868690, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 63868690 = 1 ∧ iter 88 574818209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63868690 ↔ P 574818209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 9591122. -/
theorem cell7_meet : iter 17 63868690 = iter 17 574818209 := by
  decide +kernel
/-- Cell 8 at j = 433: u = 419 + 433*512 = 222115, B = 127938322, arrivals 84/84. -/
theorem cell8_arrivals :
    iter 84 127938322 = 1 ∧ iter 84 1151444897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127938322 ↔ P 1151444897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 10806986. -/
theorem cell8_meet : iter 21 127938322 = iter 21 1151444897 := by
  decide +kernel
/-- Cell 9 at j = 433: u = 675 + 433*1024 = 444067, B = 255782674, arrivals 155/155. -/
theorem cell9_arrivals :
    iter 155 255782674 = 1 ∧ iter 155 2302044065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255782674 ↔ P 2302044065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 10803017. -/
theorem cell9_meet : iter 22 255782674 = iter 22 2302044065 := by
  decide +kernel
/-- Cell 10 at j = 433: u = 163 + 433*2048 = 886947, B = 510881554, arrivals 148/102. -/
theorem cell10_arrivals :
    iter 148 510881554 = 1 ∧ iter 102 4597933985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510881554 ↔ P 4597933985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 147, value 2. -/
theorem cell10_meet : iter 147 510881554 = iter 147 4597933985 := by
  decide +kernel
/-- Cell 11 at j = 433: u = 1187 + 433*4096 = 1774755, B = 1022258962, arrivals 298/168. -/
theorem cell11_arrivals :
    iter 298 1022258962 = 1 ∧ iter 168 9200330657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1022258962 ↔ P 9200330657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 297, value 2. -/
theorem cell11_meet : iter 297 1022258962 = iter 297 9200330657 := by
  decide +kernel
/-- Cell 12 at j = 433: u = 7331 + 433*8192 = 3554467, B = 2047373074, arrivals 104/158. -/
theorem cell12_arrivals :
    iter 104 2047373074 = 1 ∧ iter 158 18426357665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2047373074 ↔ P 18426357665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 157, value 2. -/
theorem cell12_meet : iter 157 2047373074 = iter 157 18426357665 := by
  decide +kernel
/-- Cell 13 at j = 433: u = 3235 + 433*16384 = 7097507, B = 4088164114, arrivals 105/170. -/
theorem cell13_arrivals :
    iter 105 4088164114 = 1 ∧ iter 170 36793477025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4088164114 ↔ P 36793477025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4088164114 ≠ iter k 36793477025 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 433: u = 11427 + 433*32768 = 14199971, B = 8179183378, arrivals 190/190. -/
theorem cell14_arrivals :
    iter 190 8179183378 = 1 ∧ iter 190 73612650401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8179183378 ↔ P 73612650401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 65, value 136937. -/
theorem cell14_meet : iter 65 8179183378 = iter 65 73612650401 := by
  decide +kernel
/-- Cell 16 at j = 433: u = 27811 + 433*131072 = 56781987, B = 32706424594, arrivals 116/192. -/
theorem cell16_arrivals :
    iter 116 32706424594 = 1 ∧ iter 192 294357821345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32706424594 ↔ P 294357821345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 191, value 2. -/
theorem cell16_meet : iter 191 32706424594 = iter 191 294357821345 := by
  decide +kernel
/-- Cell 17 at j = 433: u = 224419 + 433*262144 = 113732771, B = 65510076178, arrivals 163/201. -/
theorem cell17_arrivals :
    iter 163 65510076178 = 1 ∧ iter 201 589590685601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65510076178 ↔ P 589590685601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 200, value 2. -/
theorem cell17_meet : iter 200 65510076178 = iter 200 589590685601 := by
  decide +kernel
/-- Cell 18 at j = 433: u = 93347 + 433*524288 = 227110051, B = 130815389458, arrivals 164/164. -/
theorem cell18_arrivals :
    iter 164 130815389458 = 1 ∧ iter 164 1177338505121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130815389458 ↔ P 1177338505121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 45, value 116674688. -/
theorem cell18_meet : iter 45 130815389458 = iter 45 1177338505121 := by
  decide +kernel
/-- Cell 28 at j = 433: u = 409824419 + 433*452984832 = 196552256675, B = 113214099844882, arrivals 291/291. -/
theorem cell28_arrivals :
    iter 291 113214099844882 = 1 ∧ iter 291 1018926898603937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 113214099844882 ↔ P 1018926898603937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 59837650850. -/
theorem cell28_meet : iter 41 113214099844882 = iter 41 1018926898603937 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 433: [4, 6, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7992082 ≠ iter k 71928737 ∧
    iter k 31981330 ≠ iter k 287831969 ∧
    iter k 4088164114 ≠ iter k 36793477025 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ433
