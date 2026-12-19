set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 345.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 345, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 345 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 345.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ345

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










/-- Cell 0 at j = 345: u = 0 + 345*2 = 690, B = 397522, arrivals 68/68. -/
theorem cell0_arrivals :
    iter 68 397522 = 1 ∧ iter 68 3577697 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 397522 ↔ P 3577697 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 39, value 2522. -/
theorem cell0_meet : iter 39 397522 = iter 39 3577697 := by
  decide +kernel
/-- Cell 1 at j = 345: u = 1 + 345*4 = 1381, B = 795538, arrivals 69/72. -/
theorem cell1_arrivals :
    iter 69 795538 = 1 ∧ iter 72 7159841 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 795538 ↔ P 7159841 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 795538 ≠ iter k 7159841 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 345: u = 7 + 345*8 = 2767, B = 1593874, arrivals 97/97. -/
theorem cell2_arrivals :
    iter 97 1593874 = 1 ∧ iter 97 14344865 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1593874 ↔ P 14344865 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 74, value 344. -/
theorem cell2_meet : iter 74 1593874 = iter 74 14344865 := by
  decide +kernel
/-- Cell 3 at j = 345: u = 11 + 345*16 = 5531, B = 3185938, arrivals 212/98. -/
theorem cell3_arrivals :
    iter 212 3185938 = 1 ∧ iter 98 28673441 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3185938 ↔ P 28673441 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 211, value 2. -/
theorem cell3_meet : iter 211 3185938 = iter 211 28673441 := by
  decide +kernel
/-- Cell 4 at j = 345: u = 19 + 345*32 = 11059, B = 6370066, arrivals 99/137. -/
theorem cell4_arrivals :
    iter 99 6370066 = 1 ∧ iter 137 57330593 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6370066 ↔ P 57330593 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 136, value 2. -/
theorem cell4_meet : iter 136 6370066 = iter 136 57330593 := by
  decide +kernel
/-- Cell 5 at j = 345: u = 3 + 345*64 = 22083, B = 12719890, arrivals 241/103. -/
theorem cell5_arrivals :
    iter 241 12719890 = 1 ∧ iter 103 114479009 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12719890 ↔ P 114479009 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 240, value 2. -/
theorem cell5_meet : iter 240 12719890 = iter 240 114479009 := by
  decide +kernel
/-- Cell 6 at j = 345: u = 99 + 345*128 = 44259, B = 25493266, arrivals 158/158. -/
theorem cell6_arrivals :
    iter 158 25493266 = 1 ∧ iter 158 229439393 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25493266 ↔ P 229439393 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 71, value 1622. -/
theorem cell6_meet : iter 71 25493266 = iter 71 229439393 := by
  decide +kernel
/-- Cell 7 at j = 345: u = 35 + 345*256 = 88355, B = 50892562, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 50892562 = 1 ∧ iter 105 458033057 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50892562 ↔ P 458033057 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 7642505. -/
theorem cell7_meet : iter 17 50892562 = iter 17 458033057 := by
  decide +kernel
/-- Cell 8 at j = 345: u = 419 + 345*512 = 177059, B = 101986066, arrivals 76/76. -/
theorem cell8_arrivals :
    iter 76 101986066 = 1 ∧ iter 76 917874593 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101986066 ↔ P 917874593 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 27, value 1211456. -/
theorem cell8_meet : iter 27 101986066 = iter 27 917874593 := by
  decide +kernel
/-- Cell 9 at j = 345: u = 675 + 345*1024 = 353955, B = 203878162, arrivals 153/77. -/
theorem cell9_arrivals :
    iter 153 203878162 = 1 ∧ iter 77 1834903457 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 203878162 ↔ P 1834903457 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 152, value 2. -/
theorem cell9_meet : iter 152 203878162 = iter 152 1834903457 := by
  decide +kernel
/-- Cell 10 at j = 345: u = 163 + 345*2048 = 706723, B = 407072530, arrivals 78/189. -/
theorem cell10_arrivals :
    iter 78 407072530 = 1 ∧ iter 189 3663652769 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407072530 ↔ P 3663652769 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 407072530 ≠ iter k 3663652769 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 345: u = 1187 + 345*4096 = 1414307, B = 814640914, arrivals 117/155. -/
theorem cell11_arrivals :
    iter 117 814640914 = 1 ∧ iter 155 7331768225 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 814640914 ↔ P 7331768225 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 154, value 2. -/
theorem cell11_meet : iter 154 814640914 = iter 154 7331768225 := by
  decide +kernel
/-- Cell 12 at j = 345: u = 7331 + 345*8192 = 2833571, B = 1632136978, arrivals 145/164. -/
theorem cell12_arrivals :
    iter 145 1632136978 = 1 ∧ iter 164 14689232801 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1632136978 ↔ P 14689232801 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1632136978 ≠ iter k 14689232801 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 345: u = 3235 + 345*16384 = 5655715, B = 3257691922, arrivals 157/157. -/
theorem cell13_arrivals :
    iter 157 3257691922 = 1 ∧ iter 157 29319227297 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3257691922 ↔ P 29319227297 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 94, value 1460. -/
theorem cell13_meet : iter 94 3257691922 = iter 94 29319227297 := by
  decide +kernel
/-- Cell 14 at j = 345: u = 11427 + 345*32768 = 11316387, B = 6518238994, arrivals 139/120. -/
theorem cell14_arrivals :
    iter 139 6518238994 = 1 ∧ iter 120 58664150945 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6518238994 ↔ P 58664150945 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 6518238994 ≠ iter k 58664150945 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 345: u = 27811 + 345*131072 = 45247651, B = 26062647058, arrivals 160/187. -/
theorem cell16_arrivals :
    iter 160 26062647058 = 1 ∧ iter 187 234563823521 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26062647058 ↔ P 234563823521 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 26062647058 ≠ iter k 234563823521 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 345: u = 224419 + 345*262144 = 90664099, B = 52222521106, arrivals 142/142. -/
theorem cell17_arrivals :
    iter 142 52222521106 = 1 ∧ iter 142 470002689953 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52222521106 ↔ P 470002689953 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 54, value 7368698. -/
theorem cell17_meet : iter 54 52222521106 = iter 54 470002689953 := by
  decide +kernel
/-- Cell 18 at j = 345: u = 93347 + 345*524288 = 180972707, B = 104240279314, arrivals 254/273. -/
theorem cell18_arrivals :
    iter 254 104240279314 = 1 ∧ iter 273 938162513825 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104240279314 ↔ P 938162513825 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 104240279314 ≠ iter k 938162513825 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 345: u = 409824419 + 345*452984832 = 156689591459, B = 90253204680466, arrivals 251/251. -/
theorem cell28_arrivals :
    iter 251 90253204680466 = 1 ∧ iter 251 812278842124193 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90253204680466 ↔ P 812278842124193 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 18845237216. -/
theorem cell28_meet : iter 36 90253204680466 = iter 36 812278842124193 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 345: [1, 10, 12, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 795538 ≠ iter k 7159841 ∧
    iter k 407072530 ≠ iter k 3663652769 ∧
    iter k 1632136978 ≠ iter k 14689232801 ∧
    iter k 6518238994 ≠ iter k 58664150945 ∧
    iter k 26062647058 ≠ iter k 234563823521 ∧
    iter k 104240279314 ≠ iter k 938162513825 :=
  ⟨cell1_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ345
