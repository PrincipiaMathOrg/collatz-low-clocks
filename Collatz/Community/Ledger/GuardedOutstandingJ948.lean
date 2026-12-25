set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 948.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 948, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 948 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 948.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ948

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










/-- Cell 0 at j = 948: u = 0 + 948*2 = 1896, B = 1092178, arrivals 98/109. -/
theorem cell0_arrivals :
    iter 98 1092178 = 1 ∧ iter 109 9829601 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1092178 ↔ P 9829601 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1092178 ≠ iter k 9829601 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 948: u = 1 + 948*4 = 3793, B = 2184850, arrivals 137/64. -/
theorem cell1_arrivals :
    iter 137 2184850 = 1 ∧ iter 64 19663649 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2184850 ↔ P 19663649 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2184850 ≠ iter k 19663649 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 948: u = 7 + 948*8 = 7591, B = 4372498, arrivals 184/184. -/
theorem cell2_arrivals :
    iter 184 4372498 = 1 ∧ iter 184 39352481 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4372498 ↔ P 39352481 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 49, value 533063. -/
theorem cell2_meet : iter 49 4372498 = iter 49 39352481 := by
  decide +kernel
/-- Cell 3 at j = 948: u = 11 + 948*16 = 15179, B = 8743186, arrivals 101/139. -/
theorem cell3_arrivals :
    iter 101 8743186 = 1 ∧ iter 139 78688673 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8743186 ↔ P 78688673 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 138, value 2. -/
theorem cell3_meet : iter 138 8743186 = iter 138 78688673 := by
  decide +kernel
/-- Cell 4 at j = 948: u = 19 + 948*32 = 30355, B = 17484562, arrivals 140/102. -/
theorem cell4_arrivals :
    iter 140 17484562 = 1 ∧ iter 102 157361057 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17484562 ↔ P 157361057 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 139, value 2. -/
theorem cell4_meet : iter 139 17484562 = iter 139 157361057 := by
  decide +kernel
/-- Cell 5 at j = 948: u = 3 + 948*64 = 60675, B = 34948882, arrivals 187/187. -/
theorem cell5_arrivals :
    iter 187 34948882 = 1 ∧ iter 187 314539937 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34948882 ↔ P 314539937 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 3736307. -/
theorem cell5_meet : iter 27 34948882 = iter 27 314539937 := by
  decide +kernel
/-- Cell 6 at j = 948: u = 99 + 948*128 = 121443, B = 69951250, arrivals 104/104. -/
theorem cell6_arrivals :
    iter 104 69951250 = 1 ∧ iter 104 629561249 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69951250 ↔ P 629561249 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 77, value 209. -/
theorem cell6_meet : iter 77 69951250 = iter 77 629561249 := by
  decide +kernel
/-- Cell 7 at j = 948: u = 35 + 948*256 = 242723, B = 139808530, arrivals 97/97. -/
theorem cell7_arrivals :
    iter 97 139808530 = 1 ∧ iter 97 1258276769 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139808530 ↔ P 1258276769 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 13996640. -/
theorem cell7_meet : iter 16 139808530 = iter 16 1258276769 := by
  decide +kernel
/-- Cell 8 at j = 948: u = 419 + 948*512 = 485795, B = 279818002, arrivals 152/68. -/
theorem cell8_arrivals :
    iter 152 279818002 = 1 ∧ iter 68 2518362017 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279818002 ↔ P 2518362017 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 151, value 2. -/
theorem cell8_meet : iter 151 279818002 = iter 151 2518362017 := by
  decide +kernel
/-- Cell 9 at j = 948: u = 675 + 948*1024 = 971427, B = 559542034, arrivals 72/145. -/
theorem cell9_arrivals :
    iter 72 559542034 = 1 ∧ iter 145 5035878305 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559542034 ↔ P 5035878305 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 559542034 ≠ iter k 5035878305 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 948: u = 163 + 948*2048 = 1941667, B = 1118400274, arrivals 108/127. -/
theorem cell10_arrivals :
    iter 108 1118400274 = 1 ∧ iter 127 10065602465 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1118400274 ↔ P 10065602465 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1118400274 ≠ iter k 10065602465 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 948: u = 1187 + 948*4096 = 3884195, B = 2237296402, arrivals 139/139. -/
theorem cell11_arrivals :
    iter 139 2237296402 = 1 ∧ iter 139 20135667617 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2237296402 ↔ P 20135667617 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 24, value 23623130. -/
theorem cell11_meet : iter 24 2237296402 = iter 24 20135667617 := by
  decide +kernel
/-- Cell 12 at j = 948: u = 7331 + 948*8192 = 7773347, B = 4477447954, arrivals 129/224. -/
theorem cell12_arrivals :
    iter 129 4477447954 = 1 ∧ iter 224 40297031585 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4477447954 ↔ P 40297031585 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 4477447954 ≠ iter k 40297031585 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 948: u = 3235 + 948*16384 = 15535267, B = 8948313874, arrivals 111/241. -/
theorem cell13_arrivals :
    iter 111 8948313874 = 1 ∧ iter 241 80534824865 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8948313874 ↔ P 80534824865 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 240, value 2. -/
theorem cell13_meet : iter 240 8948313874 = iter 240 80534824865 := by
  decide +kernel
/-- Cell 14 at j = 948: u = 11427 + 948*32768 = 31075491, B = 17899482898, arrivals 161/161. -/
theorem cell14_arrivals :
    iter 161 17899482898 = 1 ∧ iter 161 161095346081 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17899482898 ↔ P 161095346081 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 67274732. -/
theorem cell14_meet : iter 35 17899482898 = iter 35 161095346081 := by
  decide +kernel
/-- Cell 16 at j = 948: u = 27811 + 948*131072 = 124284067, B = 71587622674, arrivals 209/114. -/
theorem cell16_arrivals :
    iter 209 71587622674 = 1 ∧ iter 114 644288604065 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71587622674 ↔ P 644288604065 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 71587622674 ≠ iter k 644288604065 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 948: u = 224419 + 948*262144 = 248736931, B = 143272472338, arrivals 191/145. -/
theorem cell17_arrivals :
    iter 191 143272472338 = 1 ∧ iter 145 1289452251041 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143272472338 ↔ P 1289452251041 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 143272472338 = iter 190 1289452251041 := by
  decide +kernel
/-- Cell 18 at j = 948: u = 93347 + 948*524288 = 497118371, B = 286340181778, arrivals 116/108. -/
theorem cell18_arrivals :
    iter 116 286340181778 = 1 ∧ iter 108 2577061636001 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286340181778 ↔ P 2577061636001 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 115, value 2. -/
theorem cell18_meet : iter 115 286340181778 = iter 115 2577061636001 := by
  decide +kernel
/-- Cell 28 at j = 948: u = 409824419 + 948*452984832 = 429839445155, B = 247587520409362, arrivals 273/235. -/
theorem cell28_arrivals :
    iter 273 247587520409362 = 1 ∧ iter 235 2228287683684257 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 247587520409362 ↔ P 2228287683684257 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 272, value 2. -/
theorem cell28_meet : iter 272 247587520409362 = iter 272 2228287683684257 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 948: [0, 1, 9, 10, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1092178 ≠ iter k 9829601 ∧
    iter k 2184850 ≠ iter k 19663649 ∧
    iter k 559542034 ≠ iter k 5035878305 ∧
    iter k 1118400274 ≠ iter k 10065602465 ∧
    iter k 4477447954 ≠ iter k 40297031585 ∧
    iter k 71587622674 ≠ iter k 644288604065 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ948
