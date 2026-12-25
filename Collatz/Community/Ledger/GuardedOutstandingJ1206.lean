set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1206.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1206, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1206 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1206.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1206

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










/-- Cell 0 at j = 1206: u = 0 + 1206*2 = 2412, B = 1389394, arrivals 76/106. -/
theorem cell0_arrivals :
    iter 76 1389394 = 1 ∧ iter 106 12504545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1389394 ↔ P 12504545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 105, value 2. -/
theorem cell0_meet : iter 105 1389394 = iter 105 12504545 := by
  decide +kernel
/-- Cell 1 at j = 1206: u = 1 + 1206*4 = 4825, B = 2779282, arrivals 139/77. -/
theorem cell1_arrivals :
    iter 139 2779282 = 1 ∧ iter 77 25013537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2779282 ↔ P 25013537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 2779282 = iter 138 25013537 := by
  decide +kernel
/-- Cell 2 at j = 1206: u = 7 + 1206*8 = 9655, B = 5561362, arrivals 94/78. -/
theorem cell2_arrivals :
    iter 94 5561362 = 1 ∧ iter 78 50052257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5561362 ↔ P 50052257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 93, value 2. -/
theorem cell2_meet : iter 93 5561362 = iter 93 50052257 := by
  decide +kernel
/-- Cell 3 at j = 1206: u = 11 + 1206*16 = 19307, B = 11120914, arrivals 141/95. -/
theorem cell3_arrivals :
    iter 141 11120914 = 1 ∧ iter 95 100088225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11120914 ↔ P 100088225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 140, value 2. -/
theorem cell3_meet : iter 140 11120914 = iter 140 100088225 := by
  decide +kernel
/-- Cell 4 at j = 1206: u = 19 + 1206*32 = 38611, B = 22240018, arrivals 77/218. -/
theorem cell4_arrivals :
    iter 77 22240018 = 1 ∧ iter 218 200160161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22240018 ↔ P 200160161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 22240018 ≠ iter k 200160161 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1206: u = 3 + 1206*64 = 77187, B = 44459794, arrivals 97/81. -/
theorem cell5_arrivals :
    iter 97 44459794 = 1 ∧ iter 81 400138145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44459794 ↔ P 400138145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 96, value 2. -/
theorem cell5_meet : iter 96 44459794 = iter 96 400138145 := by
  decide +kernel
/-- Cell 6 at j = 1206: u = 99 + 1206*128 = 154467, B = 88973074, arrivals 98/128. -/
theorem cell6_arrivals :
    iter 98 88973074 = 1 ∧ iter 128 800757665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88973074 ↔ P 800757665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 127, value 2. -/
theorem cell6_meet : iter 127 88973074 = iter 127 800757665 := by
  decide +kernel
/-- Cell 7 at j = 1206: u = 35 + 1206*256 = 308771, B = 177852178, arrivals 156/156. -/
theorem cell7_arrivals :
    iter 156 177852178 = 1 ∧ iter 156 1600669601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177852178 ↔ P 1600669601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 48, value 535367. -/
theorem cell7_meet : iter 48 177852178 = iter 48 1600669601 := by
  decide +kernel
/-- Cell 8 at j = 1206: u = 419 + 1206*512 = 617891, B = 355905298, arrivals 130/241. -/
theorem cell8_arrivals :
    iter 130 355905298 = 1 ∧ iter 241 3203147681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 355905298 ↔ P 3203147681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 355905298 ≠ iter k 3203147681 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1206: u = 675 + 1206*1024 = 1235619, B = 711716626, arrivals 139/139. -/
theorem cell9_arrivals :
    iter 139 711716626 = 1 ∧ iter 139 6405449633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 711716626 ↔ P 6405449633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 95, value 12899. -/
theorem cell9_meet : iter 95 711716626 = iter 95 6405449633 := by
  decide +kernel
/-- Cell 10 at j = 1206: u = 163 + 1206*2048 = 2470051, B = 1422749458, arrivals 140/116. -/
theorem cell10_arrivals :
    iter 140 1422749458 = 1 ∧ iter 116 12804745121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1422749458 ↔ P 12804745121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 139, value 2. -/
theorem cell10_meet : iter 139 1422749458 = iter 139 12804745121 := by
  decide +kernel
/-- Cell 11 at j = 1206: u = 1187 + 1206*4096 = 4940963, B = 2845994770, arrivals 206/171. -/
theorem cell11_arrivals :
    iter 206 2845994770 = 1 ∧ iter 171 25613952929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2845994770 ↔ P 25613952929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 2845994770 ≠ iter k 25613952929 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1206: u = 7331 + 1206*8192 = 9886883, B = 5694844690, arrivals 118/118. -/
theorem cell12_arrivals :
    iter 118 5694844690 = 1 ∧ iter 118 51253602209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5694844690 ↔ P 51253602209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 81, value 85907. -/
theorem cell12_meet : iter 81 5694844690 = iter 81 51253602209 := by
  decide +kernel
/-- Cell 13 at j = 1206: u = 3235 + 1206*16384 = 19762339, B = 11383107346, arrivals 105/189. -/
theorem cell13_arrivals :
    iter 105 11383107346 = 1 ∧ iter 189 102447966113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11383107346 ↔ P 102447966113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 188, value 2. -/
theorem cell13_meet : iter 188 11383107346 = iter 188 102447966113 := by
  decide +kernel
/-- Cell 14 at j = 1206: u = 11427 + 1206*32768 = 39529635, B = 22769069842, arrivals 217/152. -/
theorem cell14_arrivals :
    iter 217 22769069842 = 1 ∧ iter 152 204921628577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22769069842 ↔ P 204921628577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 22769069842 ≠ iter k 204921628577 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1206: u = 27811 + 1206*131072 = 158100643, B = 91065970450, arrivals 249/249. -/
theorem cell16_arrivals :
    iter 249 91065970450 = 1 ∧ iter 249 819593734049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91065970450 ↔ P 819593734049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 101413046. -/
theorem cell16_meet : iter 32 91065970450 = iter 32 819593734049 := by
  decide +kernel
/-- Cell 17 at j = 1206: u = 224419 + 1206*262144 = 316370083, B = 182229167890, arrivals 136/136. -/
theorem cell17_arrivals :
    iter 136 182229167890 = 1 ∧ iter 136 1640062511009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182229167890 ↔ P 1640062511009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 55, value 476165. -/
theorem cell17_meet : iter 55 182229167890 = iter 55 1640062511009 := by
  decide +kernel
/-- Cell 18 at j = 1206: u = 93347 + 1206*524288 = 632384675, B = 364253572882, arrivals 140/156. -/
theorem cell18_arrivals :
    iter 140 364253572882 = 1 ∧ iter 156 3278282155937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364253572882 ↔ P 3278282155937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 155, value 2. -/
theorem cell18_meet : iter 155 364253572882 = iter 155 3278282155937 := by
  decide +kernel
/-- Cell 28 at j = 1206: u = 409824419 + 1206*452984832 = 546709531811, B = 314904690323218, arrivals 161/283. -/
theorem cell28_arrivals :
    iter 161 314904690323218 = 1 ∧ iter 283 2834142212908961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314904690323218 ↔ P 2834142212908961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 282, value 2. -/
theorem cell28_meet : iter 282 314904690323218 = iter 282 2834142212908961 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1206: [4, 8, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 22240018 ≠ iter k 200160161 ∧
    iter k 355905298 ≠ iter k 3203147681 ∧
    iter k 2845994770 ≠ iter k 25613952929 ∧
    iter k 22769069842 ≠ iter k 204921628577 :=
  ⟨cell4_never_meet k, cell8_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ1206
