set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 336.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 336, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 336 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 336.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ336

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










/-- Cell 0 at j = 336: u = 0 + 336*2 = 672, B = 387154, arrivals 87/106. -/
theorem cell0_arrivals :
    iter 87 387154 = 1 ∧ iter 106 3484385 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387154 ↔ P 3484385 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 387154 ≠ iter k 3484385 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 336: u = 1 + 336*4 = 1345, B = 774802, arrivals 72/248. -/
theorem cell1_arrivals :
    iter 72 774802 = 1 ∧ iter 248 6973217 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 774802 ↔ P 6973217 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 247, value 2. -/
theorem cell1_meet : iter 247 774802 = iter 247 6973217 := by
  decide +kernel
/-- Cell 2 at j = 336: u = 7 + 336*8 = 2695, B = 1552402, arrivals 165/138. -/
theorem cell2_arrivals :
    iter 165 1552402 = 1 ∧ iter 138 13971617 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1552402 ↔ P 13971617 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1552402 ≠ iter k 13971617 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 336: u = 11 + 336*16 = 5387, B = 3102994, arrivals 147/128. -/
theorem cell3_arrivals :
    iter 147 3102994 = 1 ∧ iter 128 27926945 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3102994 ↔ P 27926945 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3102994 ≠ iter k 27926945 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 336: u = 19 + 336*32 = 10771, B = 6204178, arrivals 148/75. -/
theorem cell4_arrivals :
    iter 148 6204178 = 1 ∧ iter 75 55837601 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6204178 ↔ P 55837601 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 6204178 ≠ iter k 55837601 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 336: u = 3 + 336*64 = 21507, B = 12388114, arrivals 92/130. -/
theorem cell5_arrivals :
    iter 92 12388114 = 1 ∧ iter 130 111493025 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12388114 ↔ P 111493025 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 129, value 2. -/
theorem cell5_meet : iter 129 12388114 = iter 129 111493025 := by
  decide +kernel
/-- Cell 6 at j = 336: u = 99 + 336*128 = 43107, B = 24829714, arrivals 93/169. -/
theorem cell6_arrivals :
    iter 93 24829714 = 1 ∧ iter 169 223467425 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24829714 ↔ P 223467425 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 168, value 2. -/
theorem cell6_meet : iter 168 24829714 = iter 168 223467425 := by
  decide +kernel
/-- Cell 7 at j = 336: u = 35 + 336*256 = 86051, B = 49565458, arrivals 78/78. -/
theorem cell7_arrivals :
    iter 78 49565458 = 1 ∧ iter 78 446089121 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49565458 ↔ P 446089121 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 4962143. -/
theorem cell7_meet : iter 16 49565458 = iter 16 446089121 := by
  decide +kernel
/-- Cell 8 at j = 336: u = 419 + 336*512 = 172451, B = 99331858, arrivals 114/114. -/
theorem cell8_arrivals :
    iter 114 99331858 = 1 ∧ iter 114 893986721 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99331858 ↔ P 893986721 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 7458302. -/
theorem cell8_meet : iter 18 99331858 = iter 18 893986721 := by
  decide +kernel
/-- Cell 9 at j = 336: u = 675 + 336*1024 = 344739, B = 198569746, arrivals 180/115. -/
theorem cell9_arrivals :
    iter 180 198569746 = 1 ∧ iter 115 1787127713 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198569746 ↔ P 1787127713 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 198569746 ≠ iter k 1787127713 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 336: u = 163 + 336*2048 = 688291, B = 396455698, arrivals 78/116. -/
theorem cell10_arrivals :
    iter 78 396455698 = 1 ∧ iter 116 3568101281 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396455698 ↔ P 3568101281 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 115, value 2. -/
theorem cell10_meet : iter 115 396455698 = iter 115 3568101281 := by
  decide +kernel
/-- Cell 11 at j = 336: u = 1187 + 336*4096 = 1377443, B = 793407250, arrivals 82/117. -/
theorem cell11_arrivals :
    iter 82 793407250 = 1 ∧ iter 117 7140665249 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 793407250 ↔ P 7140665249 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 793407250 ≠ iter k 7140665249 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 336: u = 7331 + 336*8192 = 2759843, B = 1589669650, arrivals 175/183. -/
theorem cell12_arrivals :
    iter 175 1589669650 = 1 ∧ iter 183 14307026849 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1589669650 ↔ P 14307026849 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 182, value 2. -/
theorem cell12_meet : iter 182 1589669650 = iter 182 14307026849 := by
  decide +kernel
/-- Cell 13 at j = 336: u = 3235 + 336*16384 = 5508259, B = 3172757266, arrivals 184/119. -/
theorem cell13_arrivals :
    iter 184 3172757266 = 1 ∧ iter 119 28554815393 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3172757266 ↔ P 28554815393 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3172757266 ≠ iter k 28554815393 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 336: u = 11427 + 336*32768 = 11021475, B = 6348369682, arrivals 147/147. -/
theorem cell14_arrivals :
    iter 147 6348369682 = 1 ∧ iter 147 57135327137 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6348369682 ↔ P 57135327137 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 124, value 344. -/
theorem cell14_meet : iter 124 6348369682 = iter 124 57135327137 := by
  decide +kernel
/-- Cell 16 at j = 336: u = 27811 + 336*131072 = 44068003, B = 25383169810, arrivals 263/225. -/
theorem cell16_arrivals :
    iter 263 25383169810 = 1 ∧ iter 225 228448528289 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25383169810 ↔ P 228448528289 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 262, value 2. -/
theorem cell16_meet : iter 262 25383169810 = iter 262 228448528289 := by
  decide +kernel
/-- Cell 17 at j = 336: u = 224419 + 336*262144 = 88304803, B = 50863566610, arrivals 180/88. -/
theorem cell17_arrivals :
    iter 180 50863566610 = 1 ∧ iter 88 457772099489 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50863566610 ↔ P 457772099489 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 179, value 2. -/
theorem cell17_meet : iter 179 50863566610 = iter 179 457772099489 := by
  decide +kernel
/-- Cell 18 at j = 336: u = 93347 + 336*524288 = 176254115, B = 101522370322, arrivals 124/189. -/
theorem cell18_arrivals :
    iter 124 101522370322 = 1 ∧ iter 189 913701332897 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 101522370322 ↔ P 913701332897 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 101522370322 ≠ iter k 913701332897 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 336: u = 409824419 + 336*452984832 = 152612727971, B = 87904931311378, arrivals 292/270. -/
theorem cell28_arrivals :
    iter 292 87904931311378 = 1 ∧ iter 270 791144381802401 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87904931311378 ↔ P 791144381802401 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 291, value 2. -/
theorem cell28_meet : iter 291 87904931311378 = iter 291 791144381802401 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 336: [0, 2, 3, 4, 9, 11, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 387154 ≠ iter k 3484385 ∧
    iter k 1552402 ≠ iter k 13971617 ∧
    iter k 3102994 ≠ iter k 27926945 ∧
    iter k 6204178 ≠ iter k 55837601 ∧
    iter k 198569746 ≠ iter k 1787127713 ∧
    iter k 793407250 ≠ iter k 7140665249 ∧
    iter k 3172757266 ≠ iter k 28554815393 ∧
    iter k 101522370322 ≠ iter k 913701332897 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ336
