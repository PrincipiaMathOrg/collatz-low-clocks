set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 569.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 569, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 569 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 569.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ569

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










/-- Cell 0 at j = 569: u = 0 + 569*2 = 1138, B = 655570, arrivals 48/113. -/
theorem cell0_arrivals :
    iter 48 655570 = 1 ∧ iter 113 5900129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 655570 ↔ P 5900129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 655570 ≠ iter k 5900129 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 569: u = 1 + 569*4 = 2277, B = 1311634, arrivals 98/65. -/
theorem cell1_arrivals :
    iter 98 1311634 = 1 ∧ iter 65 11804705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1311634 ↔ P 11804705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1311634 ≠ iter k 11804705 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 569: u = 7 + 569*8 = 4559, B = 2626066, arrivals 161/169. -/
theorem cell2_arrivals :
    iter 161 2626066 = 1 ∧ iter 169 23634593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2626066 ↔ P 23634593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 168, value 2. -/
theorem cell2_meet : iter 168 2626066 = iter 168 23634593 := by
  decide +kernel
/-- Cell 3 at j = 569: u = 11 + 569*16 = 9115, B = 5250322, arrivals 124/143. -/
theorem cell3_arrivals :
    iter 124 5250322 = 1 ∧ iter 143 47252897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5250322 ↔ P 47252897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5250322 ≠ iter k 47252897 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 569: u = 19 + 569*32 = 18227, B = 10498834, arrivals 117/101. -/
theorem cell4_arrivals :
    iter 117 10498834 = 1 ∧ iter 101 94489505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10498834 ↔ P 94489505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 116, value 2. -/
theorem cell4_meet : iter 116 10498834 = iter 116 94489505 := by
  decide +kernel
/-- Cell 5 at j = 569: u = 3 + 569*64 = 36419, B = 20977426, arrivals 191/164. -/
theorem cell5_arrivals :
    iter 191 20977426 = 1 ∧ iter 164 188796833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20977426 ↔ P 188796833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 20977426 ≠ iter k 188796833 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 569: u = 99 + 569*128 = 72931, B = 42008338, arrivals 119/119. -/
theorem cell6_arrivals :
    iter 119 42008338 = 1 ∧ iter 119 378075041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42008338 ↔ P 378075041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 4731275. -/
theorem cell6_meet : iter 19 42008338 = iter 19 378075041 := by
  decide +kernel
/-- Cell 7 at j = 569: u = 35 + 569*256 = 145699, B = 83922706, arrivals 128/128. -/
theorem cell7_arrivals :
    iter 128 83922706 = 1 ∧ iter 128 755304353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83922706 ↔ P 755304353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 12602621. -/
theorem cell7_meet : iter 17 83922706 = iter 17 755304353 := by
  decide +kernel
/-- Cell 8 at j = 569: u = 419 + 569*512 = 291747, B = 168046354, arrivals 91/83. -/
theorem cell8_arrivals :
    iter 91 168046354 = 1 ∧ iter 83 1512417185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168046354 ↔ P 1512417185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 90, value 2. -/
theorem cell8_meet : iter 90 168046354 = iter 90 1512417185 := by
  decide +kernel
/-- Cell 9 at j = 569: u = 675 + 569*1024 = 583331, B = 335998738, arrivals 168/92. -/
theorem cell9_arrivals :
    iter 168 335998738 = 1 ∧ iter 92 3023988641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335998738 ↔ P 3023988641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 167, value 2. -/
theorem cell9_meet : iter 167 335998738 = iter 167 3023988641 := by
  decide +kernel
/-- Cell 10 at j = 569: u = 163 + 569*2048 = 1165475, B = 671313682, arrivals 169/112. -/
theorem cell10_arrivals :
    iter 169 671313682 = 1 ∧ iter 112 6041823137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 671313682 ↔ P 6041823137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 671313682 ≠ iter k 6041823137 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 569: u = 1187 + 569*4096 = 2331811, B = 1343123218, arrivals 86/108. -/
theorem cell11_arrivals :
    iter 86 1343123218 = 1 ∧ iter 108 12088108961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1343123218 ↔ P 12088108961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 107, value 2. -/
theorem cell11_meet : iter 107 1343123218 = iter 107 12088108961 := by
  decide +kernel
/-- Cell 12 at j = 569: u = 7331 + 569*8192 = 4668579, B = 2689101586, arrivals 133/125. -/
theorem cell12_arrivals :
    iter 133 2689101586 = 1 ∧ iter 125 24201914273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2689101586 ↔ P 24201914273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 132, value 2. -/
theorem cell12_meet : iter 132 2689101586 = iter 132 24201914273 := by
  decide +kernel
/-- Cell 13 at j = 569: u = 3235 + 569*16384 = 9325731, B = 5371621138, arrivals 134/191. -/
theorem cell13_arrivals :
    iter 134 5371621138 = 1 ∧ iter 191 48344590241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5371621138 ↔ P 48344590241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5371621138 ≠ iter k 48344590241 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 569: u = 11427 + 569*32768 = 18656419, B = 10746097426, arrivals 238/200. -/
theorem cell14_arrivals :
    iter 238 10746097426 = 1 ∧ iter 200 96714876833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10746097426 ↔ P 96714876833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 237, value 2. -/
theorem cell14_meet : iter 237 10746097426 = iter 237 96714876833 := by
  decide +kernel
/-- Cell 16 at j = 569: u = 27811 + 569*131072 = 74607779, B = 42974080786, arrivals 194/194. -/
theorem cell16_arrivals :
    iter 194 42974080786 = 1 ∧ iter 194 386766727073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42974080786 ↔ P 386766727073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 32, value 47856872. -/
theorem cell16_meet : iter 32 42974080786 = iter 32 386766727073 := by
  decide +kernel
/-- Cell 17 at j = 569: u = 224419 + 569*262144 = 149384355, B = 86045388562, arrivals 146/184. -/
theorem cell17_arrivals :
    iter 146 86045388562 = 1 ∧ iter 184 774408497057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86045388562 ↔ P 774408497057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 183, value 2. -/
theorem cell17_meet : iter 183 86045388562 = iter 183 774408497057 := by
  decide +kernel
/-- Cell 18 at j = 569: u = 93347 + 569*524288 = 298413219, B = 171886014226, arrivals 139/223. -/
theorem cell18_arrivals :
    iter 139 171886014226 = 1 ∧ iter 223 1546974128033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171886014226 ↔ P 1546974128033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 222, value 2. -/
theorem cell18_meet : iter 222 171886014226 = iter 222 1546974128033 := by
  decide +kernel
/-- Cell 28 at j = 569: u = 409824419 + 569*452984832 = 258158193827, B = 148699119644434, arrivals 220/136. -/
theorem cell28_arrivals :
    iter 220 148699119644434 = 1 ∧ iter 136 1338292076799905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148699119644434 ↔ P 1338292076799905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 219, value 2. -/
theorem cell28_meet : iter 219 148699119644434 = iter 219 1338292076799905 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 569: [0, 1, 3, 5, 10, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 655570 ≠ iter k 5900129 ∧
    iter k 1311634 ≠ iter k 11804705 ∧
    iter k 5250322 ≠ iter k 47252897 ∧
    iter k 20977426 ≠ iter k 188796833 ∧
    iter k 671313682 ≠ iter k 6041823137 ∧
    iter k 5371621138 ≠ iter k 48344590241 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell10_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ569
