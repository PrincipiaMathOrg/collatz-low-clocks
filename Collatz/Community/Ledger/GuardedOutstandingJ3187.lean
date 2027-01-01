set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3187.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3187, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3187 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3187.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3187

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










/-- Cell 0 at j = 3187: u = 0 + 3187*2 = 6374, B = 3671506, arrivals 79/114. -/
theorem cell0_arrivals :
    iter 79 3671506 = 1 ∧ iter 114 33043553 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3671506 ↔ P 33043553 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3671506 ≠ iter k 33043553 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3187: u = 1 + 3187*4 = 12749, B = 7343506, arrivals 80/115. -/
theorem cell1_arrivals :
    iter 80 7343506 = 1 ∧ iter 115 66091553 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7343506 ↔ P 66091553 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7343506 ≠ iter k 66091553 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3187: u = 7 + 3187*8 = 25503, B = 14689810, arrivals 78/173. -/
theorem cell2_arrivals :
    iter 78 14689810 = 1 ∧ iter 173 132208289 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14689810 ↔ P 132208289 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14689810 ≠ iter k 132208289 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3187: u = 11 + 3187*16 = 51003, B = 29377810, arrivals 136/220. -/
theorem cell3_arrivals :
    iter 136 29377810 = 1 ∧ iter 220 264400289 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29377810 ↔ P 264400289 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 219, value 2. -/
theorem cell3_meet : iter 219 29377810 = iter 219 264400289 := by
  decide +kernel
/-- Cell 4 at j = 3187: u = 19 + 3187*32 = 102003, B = 58753810, arrivals 118/183. -/
theorem cell4_arrivals :
    iter 118 58753810 = 1 ∧ iter 183 528784289 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58753810 ↔ P 528784289 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 58753810 ≠ iter k 528784289 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3187: u = 3 + 3187*64 = 203971, B = 117487378, arrivals 195/195. -/
theorem cell5_arrivals :
    iter 195 117487378 = 1 ∧ iter 195 1057386401 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 117487378 ↔ P 1057386401 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 132, value 1460. -/
theorem cell5_meet : iter 132 117487378 = iter 132 1057386401 := by
  decide +kernel
/-- Cell 6 at j = 3187: u = 99 + 3187*128 = 408035, B = 235028242, arrivals 185/185. -/
theorem cell6_arrivals :
    iter 185 235028242 = 1 ∧ iter 185 2115254177 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 235028242 ↔ P 2115254177 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 7444838. -/
theorem cell6_meet : iter 24 235028242 = iter 24 2115254177 := by
  decide +kernel
/-- Cell 7 at j = 3187: u = 35 + 3187*256 = 815907, B = 469962514, arrivals 132/132. -/
theorem cell7_arrivals :
    iter 132 469962514 = 1 ∧ iter 132 4229662625 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469962514 ↔ P 4229662625 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 158791448. -/
theorem cell7_meet : iter 19 469962514 = iter 19 4229662625 := by
  decide +kernel
/-- Cell 8 at j = 3187: u = 419 + 3187*512 = 1632163, B = 940125970, arrivals 179/179. -/
theorem cell8_arrivals :
    iter 179 940125970 = 1 ∧ iter 179 8461133729 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 940125970 ↔ P 8461133729 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 52, value 530615. -/
theorem cell8_meet : iter 52 940125970 = iter 52 8461133729 := by
  decide +kernel
/-- Cell 9 at j = 3187: u = 675 + 3187*1024 = 3264163, B = 1880157970, arrivals 85/123. -/
theorem cell9_arrivals :
    iter 85 1880157970 = 1 ∧ iter 123 16921421729 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1880157970 ↔ P 16921421729 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 122, value 2. -/
theorem cell9_meet : iter 122 1880157970 = iter 122 16921421729 := by
  decide +kernel
/-- Cell 10 at j = 3187: u = 163 + 3187*2048 = 6527139, B = 3759632146, arrivals 124/181. -/
theorem cell10_arrivals :
    iter 124 3759632146 = 1 ∧ iter 181 33836689313 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3759632146 ↔ P 33836689313 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3759632146 ≠ iter k 33836689313 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3187: u = 1187 + 3187*4096 = 13055139, B = 7519760146, arrivals 125/236. -/
theorem cell11_arrivals :
    iter 125 7519760146 = 1 ∧ iter 236 67677841313 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7519760146 ↔ P 67677841313 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7519760146 ≠ iter k 67677841313 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3187: u = 7331 + 3187*8192 = 26115235, B = 15042375442, arrivals 183/183. -/
theorem cell12_arrivals :
    iter 183 15042375442 = 1 ∧ iter 183 135381378977 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15042375442 ↔ P 135381378977 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 82, value 37820. -/
theorem cell12_meet : iter 82 15042375442 = iter 82 135381378977 := by
  decide +kernel
/-- Cell 13 at j = 3187: u = 3235 + 3187*16384 = 52219043, B = 30078168850, arrivals 165/127. -/
theorem cell13_arrivals :
    iter 165 30078168850 = 1 ∧ iter 127 270703519649 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30078168850 ↔ P 270703519649 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 164, value 2. -/
theorem cell13_meet : iter 164 30078168850 = iter 164 270703519649 := by
  decide +kernel
/-- Cell 14 at j = 3187: u = 11427 + 3187*32768 = 104443043, B = 60159192850, arrivals 128/166. -/
theorem cell14_arrivals :
    iter 128 60159192850 = 1 ∧ iter 166 541432735649 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60159192850 ↔ P 541432735649 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 165, value 2. -/
theorem cell14_meet : iter 165 60159192850 = iter 165 541432735649 := by
  decide +kernel
/-- Cell 16 at j = 3187: u = 27811 + 3187*131072 = 417754275, B = 240626462482, arrivals 141/141. -/
theorem cell16_arrivals :
    iter 141 240626462482 = 1 ∧ iter 141 2165638162337 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 240626462482 ↔ P 2165638162337 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 1607801177. -/
theorem cell16_meet : iter 31 240626462482 = iter 31 2165638162337 := by
  decide +kernel
/-- Cell 17 at j = 3187: u = 224419 + 3187*262144 = 835677347, B = 481350151954, arrivals 207/234. -/
theorem cell17_arrivals :
    iter 207 481350151954 = 1 ∧ iter 234 4332151367585 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 481350151954 ↔ P 4332151367585 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 481350151954 ≠ iter k 4332151367585 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3187: u = 93347 + 3187*524288 = 1670999203, B = 962495541010, arrivals 170/181. -/
theorem cell18_arrivals :
    iter 170 962495541010 = 1 ∧ iter 181 8662459869089 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 962495541010 ↔ P 8662459869089 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 962495541010 ≠ iter k 8662459869089 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3187: u = 409824419 + 3187*452984832 = 1444072484003, B = 831785750785810, arrivals 278/278. -/
theorem cell28_arrivals :
    iter 278 831785750785810 = 1 ∧ iter 278 7486071757072289 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 831785750785810 ↔ P 7486071757072289 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 75, value 29741952863. -/
theorem cell28_meet : iter 75 831785750785810 = iter 75 7486071757072289 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3187: [0, 1, 2, 4, 10, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3671506 ≠ iter k 33043553 ∧
    iter k 7343506 ≠ iter k 66091553 ∧
    iter k 14689810 ≠ iter k 132208289 ∧
    iter k 58753810 ≠ iter k 528784289 ∧
    iter k 3759632146 ≠ iter k 33836689313 ∧
    iter k 7519760146 ≠ iter k 67677841313 ∧
    iter k 481350151954 ≠ iter k 4332151367585 ∧
    iter k 962495541010 ≠ iter k 8662459869089 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3187
