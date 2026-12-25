set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1702.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1702, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1702 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1702.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1702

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










/-- Cell 0 at j = 1702: u = 0 + 1702*2 = 3404, B = 1960786, arrivals 167/102. -/
theorem cell0_arrivals :
    iter 167 1960786 = 1 ∧ iter 102 17647073 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1960786 ↔ P 17647073 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1960786 ≠ iter k 17647073 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1702: u = 1 + 1702*4 = 6809, B = 3922066, arrivals 95/122. -/
theorem cell1_arrivals :
    iter 95 3922066 = 1 ∧ iter 122 35298593 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3922066 ↔ P 35298593 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3922066 ≠ iter k 35298593 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1702: u = 7 + 1702*8 = 13623, B = 7846930, arrivals 58/104. -/
theorem cell2_arrivals :
    iter 58 7846930 = 1 ∧ iter 104 70622369 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7846930 ↔ P 70622369 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 103, value 2. -/
theorem cell2_meet : iter 103 7846930 = iter 103 70622369 := by
  decide +kernel
/-- Cell 3 at j = 1702: u = 11 + 1702*16 = 27243, B = 15692050, arrivals 124/132. -/
theorem cell3_arrivals :
    iter 124 15692050 = 1 ∧ iter 132 141228449 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15692050 ↔ P 141228449 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 131, value 2. -/
theorem cell3_meet : iter 131 15692050 = iter 131 141228449 := by
  decide +kernel
/-- Cell 4 at j = 1702: u = 19 + 1702*32 = 54483, B = 31382290, arrivals 133/125. -/
theorem cell4_arrivals :
    iter 133 31382290 = 1 ∧ iter 125 282440609 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31382290 ↔ P 282440609 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 132, value 2. -/
theorem cell4_meet : iter 132 31382290 = iter 132 282440609 := by
  decide +kernel
/-- Cell 5 at j = 1702: u = 3 + 1702*64 = 108931, B = 62744338, arrivals 107/107. -/
theorem cell5_arrivals :
    iter 107 62744338 = 1 ∧ iter 107 564699041 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62744338 ↔ P 564699041 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 85, value 533. -/
theorem cell5_meet : iter 85 62744338 = iter 85 564699041 := by
  decide +kernel
/-- Cell 6 at j = 1702: u = 99 + 1702*128 = 217955, B = 125542162, arrivals 127/184. -/
theorem cell6_arrivals :
    iter 127 125542162 = 1 ∧ iter 184 1129879457 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125542162 ↔ P 1129879457 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 125542162 ≠ iter k 1129879457 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1702: u = 35 + 1702*256 = 435747, B = 250990354, arrivals 109/128. -/
theorem cell7_arrivals :
    iter 109 250990354 = 1 ∧ iter 128 2258913185 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 250990354 ↔ P 2258913185 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 250990354 ≠ iter k 2258913185 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1702: u = 419 + 1702*512 = 871843, B = 502181650, arrivals 110/72. -/
theorem cell8_arrivals :
    iter 110 502181650 = 1 ∧ iter 72 4519634849 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502181650 ↔ P 4519634849 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 109, value 2. -/
theorem cell8_meet : iter 109 502181650 = iter 109 4519634849 := by
  decide +kernel
/-- Cell 9 at j = 1702: u = 675 + 1702*1024 = 1743523, B = 1004269330, arrivals 130/214. -/
theorem cell9_arrivals :
    iter 130 1004269330 = 1 ∧ iter 214 9038423969 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1004269330 ↔ P 9038423969 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 213, value 2. -/
theorem cell9_meet : iter 213 1004269330 = iter 213 9038423969 := by
  decide +kernel
/-- Cell 10 at j = 1702: u = 163 + 1702*2048 = 3485859, B = 2007854866, arrivals 112/188. -/
theorem cell10_arrivals :
    iter 112 2007854866 = 1 ∧ iter 188 18070693793 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2007854866 ↔ P 18070693793 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 187, value 2. -/
theorem cell10_meet : iter 187 2007854866 = iter 187 18070693793 := by
  decide +kernel
/-- Cell 11 at j = 1702: u = 1187 + 1702*4096 = 6972579, B = 4016205586, arrivals 254/170. -/
theorem cell11_arrivals :
    iter 254 4016205586 = 1 ∧ iter 170 36145850273 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4016205586 ↔ P 36145850273 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 253, value 2. -/
theorem cell11_meet : iter 253 4016205586 = iter 253 36145850273 := by
  decide +kernel
/-- Cell 12 at j = 1702: u = 7331 + 1702*8192 = 13950115, B = 8035266322, arrivals 114/217. -/
theorem cell12_arrivals :
    iter 114 8035266322 = 1 ∧ iter 217 72317396897 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8035266322 ↔ P 72317396897 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8035266322 ≠ iter k 72317396897 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1702: u = 3235 + 1702*16384 = 27888803, B = 16063950610, arrivals 199/264. -/
theorem cell13_arrivals :
    iter 199 16063950610 = 1 ∧ iter 264 144575555489 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16063950610 ↔ P 144575555489 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16063950610 ≠ iter k 144575555489 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1702: u = 11427 + 1702*32768 = 55782563, B = 32130756370, arrivals 165/181. -/
theorem cell14_arrivals :
    iter 165 32130756370 = 1 ∧ iter 181 289176807329 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32130756370 ↔ P 289176807329 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 180, value 2. -/
theorem cell14_meet : iter 180 32130756370 = iter 180 289176807329 := by
  decide +kernel
/-- Cell 16 at j = 1702: u = 27811 + 1702*131072 = 223112355, B = 128512716562, arrivals 118/202. -/
theorem cell16_arrivals :
    iter 118 128512716562 = 1 ∧ iter 202 1156614449057 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128512716562 ↔ P 1156614449057 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 201, value 2. -/
theorem cell16_meet : iter 201 128512716562 = iter 201 1156614449057 := by
  decide +kernel
/-- Cell 17 at j = 1702: u = 224419 + 1702*262144 = 446393507, B = 257122660114, arrivals 138/268. -/
theorem cell17_arrivals :
    iter 138 257122660114 = 1 ∧ iter 268 2314103941025 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257122660114 ↔ P 2314103941025 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 267, value 2. -/
theorem cell17_meet : iter 267 257122660114 = iter 267 2314103941025 := by
  decide +kernel
/-- Cell 18 at j = 1702: u = 93347 + 1702*524288 = 892431523, B = 514040557330, arrivals 158/177. -/
theorem cell18_arrivals :
    iter 158 514040557330 = 1 ∧ iter 177 4626365015969 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514040557330 ↔ P 4626365015969 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 514040557330 ≠ iter k 4626365015969 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1702: u = 409824419 + 1702*452984832 = 771390008483, B = 444320644886290, arrivals 220/236. -/
theorem cell28_arrivals :
    iter 220 444320644886290 = 1 ∧ iter 236 3998885803976609 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 444320644886290 ↔ P 3998885803976609 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 235, value 2. -/
theorem cell28_meet : iter 235 444320644886290 = iter 235 3998885803976609 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1702: [0, 1, 6, 7, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1960786 ≠ iter k 17647073 ∧
    iter k 3922066 ≠ iter k 35298593 ∧
    iter k 125542162 ≠ iter k 1129879457 ∧
    iter k 250990354 ≠ iter k 2258913185 ∧
    iter k 8035266322 ≠ iter k 72317396897 ∧
    iter k 16063950610 ≠ iter k 144575555489 ∧
    iter k 514040557330 ≠ iter k 4626365015969 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell6_never_meet k, cell7_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1702
