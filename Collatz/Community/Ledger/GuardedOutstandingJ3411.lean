set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3411.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3411, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3411 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3411.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3411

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










/-- Cell 0 at j = 3411: u = 0 + 3411*2 = 6822, B = 3929554, arrivals 84/84. -/
theorem cell0_arrivals :
    iter 84 3929554 = 1 ∧ iter 84 35365985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3929554 ↔ P 35365985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 42, value 3116. -/
theorem cell0_meet : iter 42 3929554 = iter 42 35365985 := by
  decide +kernel
/-- Cell 1 at j = 3411: u = 1 + 3411*4 = 13645, B = 7859602, arrivals 85/188. -/
theorem cell1_arrivals :
    iter 85 7859602 = 1 ∧ iter 188 70736417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7859602 ↔ P 70736417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7859602 ≠ iter k 70736417 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3411: u = 7 + 3411*8 = 27295, B = 15722002, arrivals 86/124. -/
theorem cell2_arrivals :
    iter 86 15722002 = 1 ∧ iter 124 141498017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15722002 ↔ P 141498017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 123, value 2. -/
theorem cell2_meet : iter 123 15722002 = iter 123 141498017 := by
  decide +kernel
/-- Cell 3 at j = 3411: u = 11 + 3411*16 = 54587, B = 31442194, arrivals 163/106. -/
theorem cell3_arrivals :
    iter 163 31442194 = 1 ∧ iter 106 282979745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31442194 ↔ P 282979745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 31442194 ≠ iter k 282979745 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3411: u = 19 + 3411*32 = 109171, B = 62882578, arrivals 191/210. -/
theorem cell4_arrivals :
    iter 191 62882578 = 1 ∧ iter 210 565943201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62882578 ↔ P 565943201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 62882578 ≠ iter k 565943201 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3411: u = 3 + 3411*64 = 218307, B = 125744914, arrivals 108/127. -/
theorem cell5_arrivals :
    iter 108 125744914 = 1 ∧ iter 127 1131704225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125744914 ↔ P 1131704225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 125744914 ≠ iter k 1131704225 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3411: u = 99 + 3411*128 = 436707, B = 251543314, arrivals 109/109. -/
theorem cell6_arrivals :
    iter 109 251543314 = 1 ∧ iter 109 2263889825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251543314 ↔ P 2263889825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 84, value 1424. -/
theorem cell6_meet : iter 84 251543314 = iter 84 2263889825 := by
  decide +kernel
/-- Cell 7 at j = 3411: u = 35 + 3411*256 = 873251, B = 502992658, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 502992658 = 1 ∧ iter 148 4526933921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502992658 ↔ P 4526933921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 169951709. -/
theorem cell7_meet : iter 19 502992658 = iter 19 4526933921 := by
  decide +kernel
/-- Cell 8 at j = 3411: u = 419 + 3411*512 = 1746851, B = 1006186258, arrivals 92/111. -/
theorem cell8_arrivals :
    iter 92 1006186258 = 1 ∧ iter 111 9055676321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1006186258 ↔ P 9055676321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1006186258 ≠ iter k 9055676321 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3411: u = 675 + 3411*1024 = 3493539, B = 2012278546, arrivals 169/131. -/
theorem cell9_arrivals :
    iter 169 2012278546 = 1 ∧ iter 131 18110506913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2012278546 ↔ P 18110506913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 168, value 2. -/
theorem cell9_meet : iter 168 2012278546 = iter 168 18110506913 := by
  decide +kernel
/-- Cell 10 at j = 3411: u = 163 + 3411*2048 = 6985891, B = 4023873298, arrivals 170/197. -/
theorem cell10_arrivals :
    iter 170 4023873298 = 1 ∧ iter 197 36214859681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4023873298 ↔ P 36214859681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4023873298 ≠ iter k 36214859681 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3411: u = 1187 + 3411*4096 = 13972643, B = 8048242450, arrivals 171/179. -/
theorem cell11_arrivals :
    iter 171 8048242450 = 1 ∧ iter 179 72434182049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8048242450 ↔ P 72434182049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 178, value 2. -/
theorem cell11_meet : iter 178 8048242450 = iter 178 72434182049 := by
  decide +kernel
/-- Cell 12 at j = 3411: u = 7331 + 3411*8192 = 27950243, B = 16099340050, arrivals 142/142. -/
theorem cell12_arrivals :
    iter 142 16099340050 = 1 ∧ iter 142 144894060449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16099340050 ↔ P 144894060449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 87, value 922097. -/
theorem cell12_meet : iter 87 16099340050 = iter 87 144894060449 := by
  decide +kernel
/-- Cell 13 at j = 3411: u = 3235 + 3411*16384 = 55889059, B = 32192098066, arrivals 219/181. -/
theorem cell13_arrivals :
    iter 219 32192098066 = 1 ∧ iter 181 289728882593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32192098066 ↔ P 289728882593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 218, value 2. -/
theorem cell13_meet : iter 218 32192098066 = iter 218 289728882593 := by
  decide +kernel
/-- Cell 14 at j = 3411: u = 11427 + 3411*32768 = 111783075, B = 64387051282, arrivals 117/182. -/
theorem cell14_arrivals :
    iter 117 64387051282 = 1 ∧ iter 182 579483461537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64387051282 ↔ P 579483461537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 64387051282 ≠ iter k 579483461537 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3411: u = 27811 + 3411*131072 = 447114403, B = 257537896210, arrivals 119/119. -/
theorem cell16_arrivals :
    iter 119 257537896210 = 1 ∧ iter 119 2317841065889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257537896210 ↔ P 2317841065889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 1147199213. -/
theorem cell16_meet : iter 30 257537896210 = iter 30 2317841065889 := by
  decide +kernel
/-- Cell 17 at j = 3411: u = 224419 + 3411*262144 = 894397603, B = 515173019410, arrivals 215/204. -/
theorem cell17_arrivals :
    iter 215 515173019410 = 1 ∧ iter 204 4636557174689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515173019410 ↔ P 4636557174689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 515173019410 ≠ iter k 4636557174689 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3411: u = 93347 + 3411*524288 = 1788439715, B = 1030141275922, arrivals 121/243. -/
theorem cell18_arrivals :
    iter 121 1030141275922 = 1 ∧ iter 243 9271271483297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1030141275922 ↔ P 9271271483297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 242, value 2. -/
theorem cell18_meet : iter 242 1030141275922 = iter 242 9271271483297 := by
  decide +kernel
/-- Cell 28 at j = 3411: u = 409824419 + 3411*452984832 = 1545541086371, B = 890231665749778, arrivals 275/275. -/
theorem cell28_arrivals :
    iter 275 890231665749778 = 1 ∧ iter 275 8012084991748001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 890231665749778 ↔ P 8012084991748001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 249, value 314. -/
theorem cell28_meet : iter 249 890231665749778 = iter 249 8012084991748001 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3411: [1, 3, 4, 5, 8, 10, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7859602 ≠ iter k 70736417 ∧
    iter k 31442194 ≠ iter k 282979745 ∧
    iter k 62882578 ≠ iter k 565943201 ∧
    iter k 125744914 ≠ iter k 1131704225 ∧
    iter k 1006186258 ≠ iter k 9055676321 ∧
    iter k 4023873298 ≠ iter k 36214859681 ∧
    iter k 64387051282 ≠ iter k 579483461537 ∧
    iter k 515173019410 ≠ iter k 4636557174689 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3411
