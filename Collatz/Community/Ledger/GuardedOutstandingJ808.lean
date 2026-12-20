set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 808.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 808, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 808 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 808.  For the 3 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ808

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










/-- Cell 0 at j = 808: u = 0 + 808*2 = 1616, B = 930898, arrivals 112/93. -/
theorem cell0_arrivals :
    iter 112 930898 = 1 ∧ iter 93 8378081 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 930898 ↔ P 8378081 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 930898 ≠ iter k 8378081 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 808: u = 1 + 808*4 = 3233, B = 1862290, arrivals 132/94. -/
theorem cell1_arrivals :
    iter 132 1862290 = 1 ∧ iter 94 16760609 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1862290 ↔ P 16760609 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 131, value 2. -/
theorem cell1_meet : iter 131 1862290 = iter 131 16760609 := by
  decide +kernel
/-- Cell 2 at j = 808: u = 7 + 808*8 = 6471, B = 3727378, arrivals 49/133. -/
theorem cell2_arrivals :
    iter 49 3727378 = 1 ∧ iter 133 33546401 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3727378 ↔ P 33546401 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 132, value 2. -/
theorem cell2_meet : iter 132 3727378 = iter 132 33546401 := by
  decide +kernel
/-- Cell 3 at j = 808: u = 11 + 808*16 = 12939, B = 7452946, arrivals 134/134. -/
theorem cell3_arrivals :
    iter 134 7452946 = 1 ∧ iter 134 67076513 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7452946 ↔ P 67076513 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 29, value 597584. -/
theorem cell3_meet : iter 29 7452946 = iter 29 67076513 := by
  decide +kernel
/-- Cell 4 at j = 808: u = 19 + 808*32 = 25875, B = 14904082, arrivals 154/124. -/
theorem cell4_arrivals :
    iter 154 14904082 = 1 ∧ iter 124 134136737 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14904082 ↔ P 134136737 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 153, value 2. -/
theorem cell4_meet : iter 153 14904082 = iter 153 134136737 := by
  decide +kernel
/-- Cell 5 at j = 808: u = 3 + 808*64 = 51715, B = 29787922, arrivals 125/125. -/
theorem cell5_arrivals :
    iter 125 29787922 = 1 ∧ iter 125 268091297 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29787922 ↔ P 268091297 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 4534265. -/
theorem cell5_meet : iter 36 29787922 = iter 36 268091297 := by
  decide +kernel
/-- Cell 6 at j = 808: u = 99 + 808*128 = 103523, B = 59629330, arrivals 99/137. -/
theorem cell6_arrivals :
    iter 99 59629330 = 1 ∧ iter 137 536663969 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59629330 ↔ P 536663969 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 136, value 2. -/
theorem cell6_meet : iter 136 59629330 = iter 136 536663969 := by
  decide +kernel
/-- Cell 7 at j = 808: u = 35 + 808*256 = 206883, B = 119164690, arrivals 165/165. -/
theorem cell7_arrivals :
    iter 165 119164690 = 1 ∧ iter 165 1072482209 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119164690 ↔ P 1072482209 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 11929925. -/
theorem cell7_meet : iter 16 119164690 = iter 16 1072482209 := by
  decide +kernel
/-- Cell 8 at j = 808: u = 419 + 808*512 = 414115, B = 238530322, arrivals 185/185. -/
theorem cell8_arrivals :
    iter 185 238530322 = 1 ∧ iter 185 2146772897 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 238530322 ↔ P 2146772897 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 17909975. -/
theorem cell8_meet : iter 18 238530322 = iter 18 2146772897 := by
  decide +kernel
/-- Cell 9 at j = 808: u = 675 + 808*1024 = 828067, B = 476966674, arrivals 67/67. -/
theorem cell9_arrivals :
    iter 67 476966674 = 1 ∧ iter 67 4292700065 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 476966674 ↔ P 4292700065 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 22662848. -/
theorem cell9_meet : iter 25 476966674 = iter 25 4292700065 := by
  decide +kernel
/-- Cell 10 at j = 808: u = 163 + 808*2048 = 1654947, B = 953249554, arrivals 122/130. -/
theorem cell10_arrivals :
    iter 122 953249554 = 1 ∧ iter 130 8579245985 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 953249554 ↔ P 8579245985 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 129, value 2. -/
theorem cell10_meet : iter 129 953249554 = iter 129 8579245985 := by
  decide +kernel
/-- Cell 11 at j = 808: u = 1187 + 808*4096 = 3310755, B = 1906994962, arrivals 272/272. -/
theorem cell11_arrivals :
    iter 272 1906994962 = 1 ∧ iter 272 17162954657 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1906994962 ↔ P 17162954657 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 7550831. -/
theorem cell11_meet : iter 27 1906994962 = iter 27 17162954657 := by
  decide +kernel
/-- Cell 12 at j = 808: u = 7331 + 808*8192 = 6626467, B = 3816845074, arrivals 143/124. -/
theorem cell12_arrivals :
    iter 143 3816845074 = 1 ∧ iter 124 34351605665 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3816845074 ↔ P 34351605665 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3816845074 ≠ iter k 34351605665 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 808: u = 3235 + 808*16384 = 13241507, B = 7627108114, arrivals 209/201. -/
theorem cell13_arrivals :
    iter 209 7627108114 = 1 ∧ iter 201 68643973025 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7627108114 ↔ P 68643973025 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 208, value 2. -/
theorem cell13_meet : iter 208 7627108114 = iter 208 68643973025 := by
  decide +kernel
/-- Cell 14 at j = 808: u = 11427 + 808*32768 = 26487971, B = 15257071378, arrivals 137/137. -/
theorem cell14_arrivals :
    iter 137 15257071378 = 1 ∧ iter 137 137313642401 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15257071378 ↔ P 137313642401 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 38, value 21503738. -/
theorem cell14_meet : iter 38 15257071378 = iter 38 137313642401 := by
  decide +kernel
/-- Cell 16 at j = 808: u = 27811 + 808*131072 = 105933987, B = 61017976594, arrivals 128/174. -/
theorem cell16_arrivals :
    iter 128 61017976594 = 1 ∧ iter 174 549161789345 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61017976594 ↔ P 549161789345 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 61017976594 = iter 173 549161789345 := by
  decide +kernel
/-- Cell 17 at j = 808: u = 224419 + 808*262144 = 212036771, B = 122133180178, arrivals 148/213. -/
theorem cell17_arrivals :
    iter 148 122133180178 = 1 ∧ iter 213 1099198621601 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122133180178 ↔ P 1099198621601 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 122133180178 ≠ iter k 1099198621601 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 808: u = 93347 + 808*524288 = 423718051, B = 244061597458, arrivals 187/187. -/
theorem cell18_arrivals :
    iter 187 244061597458 = 1 ∧ iter 187 2196554377121 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 244061597458 ↔ P 2196554377121 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 40, value 28665596. -/
theorem cell18_meet : iter 40 244061597458 = iter 40 2196554377121 := by
  decide +kernel
/-- Cell 28 at j = 808: u = 409824419 + 808*452984832 = 366421568675, B = 211058823556882, arrivals 276/276. -/
theorem cell28_arrivals :
    iter 276 211058823556882 = 1 ∧ iter 276 1899529412011937 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211058823556882 ↔ P 1899529412011937 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 99157372013. -/
theorem cell28_meet : iter 38 211058823556882 = iter 38 1899529412011937 := by
  decide +kernel
/-- The 3 opposite-parity cells at j = 808: [0, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 930898 ≠ iter k 8378081 ∧
    iter k 3816845074 ≠ iter k 34351605665 ∧
    iter k 122133180178 ≠ iter k 1099198621601 :=
  ⟨cell0_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ808
