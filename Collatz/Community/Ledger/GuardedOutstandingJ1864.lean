set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1864.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1864, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1864 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1864.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1864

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










/-- Cell 0 at j = 1864: u = 0 + 1864*2 = 3728, B = 2147410, arrivals 99/99. -/
theorem cell0_arrivals :
    iter 99 2147410 = 1 ∧ iter 99 19326689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2147410 ↔ P 19326689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 51, value 65450. -/
theorem cell0_meet : iter 51 2147410 = iter 51 19326689 := by
  decide +kernel
/-- Cell 1 at j = 1864: u = 1 + 1864*4 = 7457, B = 4295314, arrivals 68/103. -/
theorem cell1_arrivals :
    iter 68 4295314 = 1 ∧ iter 103 38657825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4295314 ↔ P 38657825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4295314 ≠ iter k 38657825 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1864: u = 7 + 1864*8 = 14919, B = 8593426, arrivals 82/288. -/
theorem cell2_arrivals :
    iter 82 8593426 = 1 ∧ iter 288 77340833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8593426 ↔ P 77340833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 287, value 2. -/
theorem cell2_meet : iter 287 8593426 = iter 287 77340833 := by
  decide +kernel
/-- Cell 3 at j = 1864: u = 11 + 1864*16 = 29835, B = 17185042, arrivals 140/140. -/
theorem cell3_arrivals :
    iter 140 17185042 = 1 ∧ iter 140 154665377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17185042 ↔ P 154665377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 435980. -/
theorem cell3_meet : iter 37 17185042 = iter 37 154665377 := by
  decide +kernel
/-- Cell 4 at j = 1864: u = 19 + 1864*32 = 59667, B = 34368274, arrivals 141/179. -/
theorem cell4_arrivals :
    iter 141 34368274 = 1 ∧ iter 179 309314465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34368274 ↔ P 309314465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 178, value 2. -/
theorem cell4_meet : iter 178 34368274 = iter 178 309314465 := by
  decide +kernel
/-- Cell 5 at j = 1864: u = 3 + 1864*64 = 119299, B = 68716306, arrivals 88/88. -/
theorem cell5_arrivals :
    iter 88 68716306 = 1 ∧ iter 88 618446753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68716306 ↔ P 618446753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 1632512. -/
theorem cell5_meet : iter 26 68716306 = iter 26 618446753 := by
  decide +kernel
/-- Cell 6 at j = 1864: u = 99 + 1864*128 = 238691, B = 137486098, arrivals 143/181. -/
theorem cell6_arrivals :
    iter 143 137486098 = 1 ∧ iter 181 1237374881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137486098 ↔ P 1237374881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 180, value 2. -/
theorem cell6_meet : iter 180 137486098 = iter 180 1237374881 := by
  decide +kernel
/-- Cell 7 at j = 1864: u = 35 + 1864*256 = 477219, B = 274878226, arrivals 90/90. -/
theorem cell7_arrivals :
    iter 90 274878226 = 1 ∧ iter 90 2473904033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274878226 ↔ P 2473904033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 27518861. -/
theorem cell7_meet : iter 16 274878226 = iter 16 2473904033 := by
  decide +kernel
/-- Cell 8 at j = 1864: u = 419 + 1864*512 = 954787, B = 549957394, arrivals 107/107. -/
theorem cell8_arrivals :
    iter 107 549957394 = 1 ∧ iter 107 4949616545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549957394 ↔ P 4949616545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 41293379. -/
theorem cell8_meet : iter 18 549957394 = iter 18 4949616545 := by
  decide +kernel
/-- Cell 9 at j = 1864: u = 675 + 1864*1024 = 1909411, B = 1099820818, arrivals 146/146. -/
theorem cell9_arrivals :
    iter 146 1099820818 = 1 ∧ iter 146 9898387361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1099820818 ↔ P 9898387361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 128, value 101. -/
theorem cell9_meet : iter 128 1099820818 = iter 128 9898387361 := by
  decide +kernel
/-- Cell 10 at j = 1864: u = 163 + 1864*2048 = 3817635, B = 2198957842, arrivals 112/212. -/
theorem cell10_arrivals :
    iter 112 2198957842 = 1 ∧ iter 212 19790620577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2198957842 ↔ P 19790620577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 211, value 2. -/
theorem cell10_meet : iter 211 2198957842 = iter 211 19790620577 := by
  decide +kernel
/-- Cell 11 at j = 1864: u = 1187 + 1864*4096 = 7636131, B = 4398411538, arrivals 102/102. -/
theorem cell11_arrivals :
    iter 102 4398411538 = 1 ∧ iter 102 39585703841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4398411538 ↔ P 39585703841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 61, value 130916. -/
theorem cell11_meet : iter 61 4398411538 = iter 61 39585703841 := by
  decide +kernel
/-- Cell 12 at j = 1864: u = 7331 + 1864*8192 = 15277219, B = 8799678226, arrivals 176/114. -/
theorem cell12_arrivals :
    iter 176 8799678226 = 1 ∧ iter 114 79197104033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8799678226 ↔ P 79197104033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 175, value 2. -/
theorem cell12_meet : iter 175 8799678226 = iter 175 79197104033 := by
  decide +kernel
/-- Cell 13 at j = 1864: u = 3235 + 1864*16384 = 30543011, B = 17592774418, arrivals 169/169. -/
theorem cell13_arrivals :
    iter 169 17592774418 = 1 ∧ iter 169 158334969761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17592774418 ↔ P 158334969761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 163, value 20. -/
theorem cell13_meet : iter 163 17592774418 = iter 163 158334969761 := by
  decide +kernel
/-- Cell 14 at j = 1864: u = 11427 + 1864*32768 = 61090979, B = 35188403986, arrivals 151/151. -/
theorem cell14_arrivals :
    iter 151 35188403986 = 1 ∧ iter 151 316695635873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35188403986 ↔ P 316695635873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 29, value 104497526. -/
theorem cell14_meet : iter 29 35188403986 = iter 29 316695635873 := by
  decide +kernel
/-- Cell 16 at j = 1864: u = 27811 + 1864*131072 = 244346019, B = 140743307026, arrivals 172/156. -/
theorem cell16_arrivals :
    iter 172 140743307026 = 1 ∧ iter 156 1266689763233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140743307026 ↔ P 1266689763233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 171, value 2. -/
theorem cell16_meet : iter 171 140743307026 = iter 171 1266689763233 := by
  decide +kernel
/-- Cell 17 at j = 1864: u = 224419 + 1864*262144 = 488860835, B = 281583841042, arrivals 154/181. -/
theorem cell17_arrivals :
    iter 154 281583841042 = 1 ∧ iter 181 2534254569377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281583841042 ↔ P 2534254569377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 281583841042 ≠ iter k 2534254569377 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1864: u = 93347 + 1864*524288 = 977366179, B = 562962919186, arrivals 120/120. -/
theorem cell18_arrivals :
    iter 120 562962919186 = 1 ∧ iter 120 5066666272673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562962919186 ↔ P 5066666272673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 38, value 88161716. -/
theorem cell18_meet : iter 38 562962919186 = iter 38 5066666272673 := by
  decide +kernel
/-- Cell 28 at j = 1864: u = 409824419 + 1864*452984832 = 844773551267, B = 486589565529874, arrivals 263/263. -/
theorem cell28_arrivals :
    iter 263 486589565529874 = 1 ∧ iter 263 4379306089768865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486589565529874 ↔ P 4379306089768865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 152402828600. -/
theorem cell28_meet : iter 37 486589565529874 = iter 37 4379306089768865 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 1864: [1, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4295314 ≠ iter k 38657825 ∧
    iter k 281583841042 ≠ iter k 2534254569377 :=
  ⟨cell1_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1864
