set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 425.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 425, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 425 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 425.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ425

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










/-- Cell 0 at j = 425: u = 0 + 425*2 = 850, B = 489682, arrivals 54/100. -/
theorem cell0_arrivals :
    iter 54 489682 = 1 ∧ iter 100 4407137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 489682 ↔ P 4407137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 99, value 2. -/
theorem cell0_meet : iter 99 489682 = iter 99 4407137 := by
  decide +kernel
/-- Cell 1 at j = 425: u = 1 + 425*4 = 1701, B = 979858, arrivals 93/82. -/
theorem cell1_arrivals :
    iter 93 979858 = 1 ∧ iter 82 8818721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 979858 ↔ P 8818721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 979858 ≠ iter k 8818721 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 425: u = 7 + 425*8 = 3407, B = 1962514, arrivals 140/56. -/
theorem cell2_arrivals :
    iter 140 1962514 = 1 ∧ iter 56 17662625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1962514 ↔ P 17662625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 139, value 2. -/
theorem cell2_meet : iter 139 1962514 = iter 139 17662625 := by
  decide +kernel
/-- Cell 3 at j = 425: u = 11 + 425*16 = 6811, B = 3923218, arrivals 122/141. -/
theorem cell3_arrivals :
    iter 122 3923218 = 1 ∧ iter 141 35308961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3923218 ↔ P 35308961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3923218 ≠ iter k 35308961 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 425: u = 19 + 425*32 = 13619, B = 7844626, arrivals 131/131. -/
theorem cell4_arrivals :
    iter 131 7844626 = 1 ∧ iter 131 70601633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7844626 ↔ P 70601633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 27, value 279551. -/
theorem cell4_meet : iter 27 7844626 = iter 27 70601633 := by
  decide +kernel
/-- Cell 5 at j = 425: u = 3 + 425*64 = 27203, B = 15669010, arrivals 208/105. -/
theorem cell5_arrivals :
    iter 208 15669010 = 1 ∧ iter 105 141021089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15669010 ↔ P 141021089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 15669010 ≠ iter k 141021089 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 425: u = 99 + 425*128 = 54499, B = 31391506, arrivals 106/106. -/
theorem cell6_arrivals :
    iter 106 31391506 = 1 ∧ iter 106 282523553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31391506 ↔ P 282523553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 7954949. -/
theorem cell6_meet : iter 21 31391506 = iter 21 282523553 := by
  decide +kernel
/-- Cell 7 at j = 425: u = 35 + 425*256 = 108835, B = 62689042, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 62689042 = 1 ∧ iter 107 564201377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62689042 ↔ P 564201377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 9413975. -/
theorem cell7_meet : iter 17 62689042 = iter 17 564201377 := by
  decide +kernel
/-- Cell 8 at j = 425: u = 419 + 425*512 = 218019, B = 125579026, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 125579026 = 1 ∧ iter 108 1130211233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125579026 ↔ P 1130211233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 7071797. -/
theorem cell8_meet : iter 20 125579026 = iter 20 1130211233 := by
  decide +kernel
/-- Cell 9 at j = 425: u = 675 + 425*1024 = 435875, B = 251064082, arrivals 128/128. -/
theorem cell9_arrivals :
    iter 128 251064082 = 1 ∧ iter 128 2259576737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251064082 ↔ P 2259576737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 7069151. -/
theorem cell9_meet : iter 21 251064082 = iter 21 2259576737 := by
  decide +kernel
/-- Cell 10 at j = 425: u = 163 + 425*2048 = 870563, B = 501444370, arrivals 159/159. -/
theorem cell10_arrivals :
    iter 159 501444370 = 1 ∧ iter 159 4512999329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 501444370 ↔ P 4512999329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 52, value 2547173. -/
theorem cell10_meet : iter 52 501444370 = iter 52 4512999329 := by
  decide +kernel
/-- Cell 11 at j = 425: u = 1187 + 425*4096 = 1741987, B = 1003384594, arrivals 122/122. -/
theorem cell11_arrivals :
    iter 122 1003384594 = 1 ∧ iter 122 9030461345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1003384594 ↔ P 9030461345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 11918837. -/
theorem cell11_meet : iter 27 1003384594 = iter 27 9030461345 := by
  decide +kernel
/-- Cell 12 at j = 425: u = 7331 + 425*8192 = 3488931, B = 2009624338, arrivals 123/169. -/
theorem cell12_arrivals :
    iter 123 2009624338 = 1 ∧ iter 169 18086619041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2009624338 ↔ P 18086619041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 2009624338 = iter 168 18086619041 := by
  decide +kernel
/-- Cell 13 at j = 425: u = 3235 + 425*16384 = 6966435, B = 4012666642, arrivals 151/189. -/
theorem cell13_arrivals :
    iter 151 4012666642 = 1 ∧ iter 189 36113999777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4012666642 ↔ P 36113999777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 188, value 2. -/
theorem cell13_meet : iter 188 4012666642 = iter 188 36113999777 := by
  decide +kernel
/-- Cell 14 at j = 425: u = 11427 + 425*32768 = 13937827, B = 8028188434, arrivals 152/190. -/
theorem cell14_arrivals :
    iter 152 8028188434 = 1 ∧ iter 190 72253695905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8028188434 ↔ P 72253695905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 189, value 2. -/
theorem cell14_meet : iter 189 8028188434 = iter 189 72253695905 := by
  decide +kernel
/-- Cell 16 at j = 425: u = 27811 + 425*131072 = 55733411, B = 32102444818, arrivals 116/97. -/
theorem cell16_arrivals :
    iter 116 32102444818 = 1 ∧ iter 97 288922003361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32102444818 ↔ P 288922003361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 32102444818 ≠ iter k 288922003361 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 425: u = 224419 + 425*262144 = 111635619, B = 64302116626, arrivals 117/136. -/
theorem cell17_arrivals :
    iter 117 64302116626 = 1 ∧ iter 136 578719049633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64302116626 ↔ P 578719049633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 64302116626 ≠ iter k 578719049633 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 425: u = 93347 + 425*524288 = 222915747, B = 128399470354, arrivals 175/221. -/
theorem cell18_arrivals :
    iter 175 128399470354 = 1 ∧ iter 221 1155595233185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128399470354 ↔ P 1155595233185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 220, value 2. -/
theorem cell18_meet : iter 220 128399470354 = iter 220 1155595233185 := by
  decide +kernel
/-- Cell 28 at j = 425: u = 409824419 + 425*452984832 = 192928378019, B = 111126745739026, arrivals 202/202. -/
theorem cell28_arrivals :
    iter 202 111126745739026 = 1 ∧ iter 202 1000140711651233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111126745739026 ↔ P 1000140711651233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 34805576576. -/
theorem cell28_meet : iter 37 111126745739026 = iter 37 1000140711651233 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 425: [1, 3, 5, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 979858 ≠ iter k 8818721 ∧
    iter k 3923218 ≠ iter k 35308961 ∧
    iter k 15669010 ≠ iter k 141021089 ∧
    iter k 32102444818 ≠ iter k 288922003361 ∧
    iter k 64302116626 ≠ iter k 578719049633 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ425
