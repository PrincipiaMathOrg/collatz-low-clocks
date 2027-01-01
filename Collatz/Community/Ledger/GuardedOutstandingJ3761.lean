set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3761.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3761, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3761 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3761.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3761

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










/-- Cell 0 at j = 3761: u = 0 + 3761*2 = 7522, B = 4332754, arrivals 165/165. -/
theorem cell0_arrivals :
    iter 165 4332754 = 1 ∧ iter 165 38994785 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4332754 ↔ P 38994785 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 38, value 164882. -/
theorem cell0_meet : iter 38 4332754 = iter 38 38994785 := by
  decide +kernel
/-- Cell 1 at j = 3761: u = 1 + 3761*4 = 15045, B = 8666002, arrivals 139/134. -/
theorem cell1_arrivals :
    iter 139 8666002 = 1 ∧ iter 134 77994017 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8666002 ↔ P 77994017 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8666002 ≠ iter k 77994017 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3761: u = 7 + 3761*8 = 30095, B = 17334802, arrivals 140/224. -/
theorem cell2_arrivals :
    iter 140 17334802 = 1 ∧ iter 224 156013217 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17334802 ↔ P 156013217 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 223, value 2. -/
theorem cell2_meet : iter 223 17334802 = iter 223 156013217 := by
  decide +kernel
/-- Cell 3 at j = 3761: u = 11 + 3761*16 = 60187, B = 34667794, arrivals 141/106. -/
theorem cell3_arrivals :
    iter 141 34667794 = 1 ∧ iter 106 312010145 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34667794 ↔ P 312010145 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34667794 ≠ iter k 312010145 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3761: u = 19 + 3761*32 = 120371, B = 69333778, arrivals 107/169. -/
theorem cell4_arrivals :
    iter 107 69333778 = 1 ∧ iter 169 624004001 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69333778 ↔ P 624004001 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 168, value 2. -/
theorem cell4_meet : iter 168 69333778 = iter 168 624004001 := by
  decide +kernel
/-- Cell 5 at j = 3761: u = 3 + 3761*64 = 240707, B = 138647314, arrivals 108/108. -/
theorem cell5_arrivals :
    iter 108 138647314 = 1 ∧ iter 108 1247825825 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138647314 ↔ P 1247825825 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 26351048. -/
theorem cell5_meet : iter 23 138647314 = iter 23 1247825825 := by
  decide +kernel
/-- Cell 6 at j = 3761: u = 99 + 3761*128 = 481507, B = 277348114, arrivals 228/144. -/
theorem cell6_arrivals :
    iter 228 277348114 = 1 ∧ iter 144 2496133025 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277348114 ↔ P 2496133025 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 227, value 2. -/
theorem cell6_meet : iter 227 277348114 = iter 227 2496133025 := by
  decide +kernel
/-- Cell 7 at j = 3761: u = 35 + 3761*256 = 962851, B = 554602258, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 554602258 = 1 ∧ iter 110 4991420321 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 554602258 ↔ P 4991420321 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 83284274. -/
theorem cell7_meet : iter 17 554602258 = iter 17 4991420321 := by
  decide +kernel
/-- Cell 8 at j = 3761: u = 419 + 3761*512 = 1926051, B = 1109405458, arrivals 111/111. -/
theorem cell8_arrivals :
    iter 111 1109405458 = 1 ∧ iter 111 9984649121 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1109405458 ↔ P 9984649121 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 93711782. -/
theorem cell8_meet : iter 21 1109405458 = iter 21 9984649121 := by
  decide +kernel
/-- Cell 9 at j = 3761: u = 675 + 3761*1024 = 3851939, B = 2218716946, arrivals 174/174. -/
theorem cell9_arrivals :
    iter 174 2218716946 = 1 ∧ iter 174 19968452513 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2218716946 ↔ P 19968452513 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 93707813. -/
theorem cell9_meet : iter 22 2218716946 = iter 22 19968452513 := by
  decide +kernel
/-- Cell 10 at j = 3761: u = 163 + 3761*2048 = 7702691, B = 4436750098, arrivals 175/113. -/
theorem cell10_arrivals :
    iter 175 4436750098 = 1 ∧ iter 113 39930750881 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4436750098 ↔ P 39930750881 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 4436750098 = iter 174 39930750881 := by
  decide +kernel
/-- Cell 11 at j = 3761: u = 1187 + 3761*4096 = 15406243, B = 8873996050, arrivals 144/144. -/
theorem cell11_arrivals :
    iter 144 8873996050 = 1 ∧ iter 144 79865964449 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8873996050 ↔ P 79865964449 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 36, value 150087053. -/
theorem cell11_meet : iter 36 8873996050 = iter 36 79865964449 := by
  decide +kernel
/-- Cell 12 at j = 3761: u = 7331 + 3761*8192 = 30817443, B = 17750847250, arrivals 150/177. -/
theorem cell12_arrivals :
    iter 150 17750847250 = 1 ∧ iter 177 159757625249 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17750847250 ↔ P 159757625249 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17750847250 ≠ iter k 159757625249 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3761: u = 3235 + 3761*16384 = 61623459, B = 35495112466, arrivals 116/243. -/
theorem cell13_arrivals :
    iter 116 35495112466 = 1 ∧ iter 243 319456012193 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35495112466 ↔ P 319456012193 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35495112466 ≠ iter k 319456012193 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3761: u = 11427 + 3761*32768 = 123251875, B = 70993080082, arrivals 117/217. -/
theorem cell14_arrivals :
    iter 117 70993080082 = 1 ∧ iter 217 638937720737 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70993080082 ↔ P 638937720737 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 216, value 2. -/
theorem cell14_meet : iter 216 70993080082 = iter 216 638937720737 := by
  decide +kernel
/-- Cell 16 at j = 3761: u = 27811 + 3761*131072 = 492989603, B = 283962011410, arrivals 192/181. -/
theorem cell16_arrivals :
    iter 192 283962011410 = 1 ∧ iter 181 2555658102689 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 283962011410 ↔ P 2555658102689 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 283962011410 ≠ iter k 2555658102689 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3761: u = 224419 + 3761*262144 = 986148003, B = 568021249810, arrivals 120/120. -/
theorem cell17_arrivals :
    iter 120 568021249810 = 1 ∧ iter 120 5112191248289 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568021249810 ↔ P 5112191248289 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 61, value 1878491. -/
theorem cell17_meet : iter 61 568021249810 = iter 61 5112191248289 := by
  decide +kernel
/-- Cell 18 at j = 3761: u = 93347 + 3761*524288 = 1971940515, B = 1135837736722, arrivals 151/183. -/
theorem cell18_arrivals :
    iter 151 1135837736722 = 1 ∧ iter 183 10222539630497 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1135837736722 ↔ P 10222539630497 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 182, value 2. -/
theorem cell18_meet : iter 182 1135837736722 = iter 182 10222539630497 := by
  decide +kernel
/-- Cell 28 at j = 3761: u = 409824419 + 3761*452984832 = 1704085777571, B = 981553407880978, arrivals 256/256. -/
theorem cell28_arrivals :
    iter 256 981553407880978 = 1 ∧ iter 256 8833980670928801 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 981553407880978 ↔ P 8833980670928801 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 345857098421. -/
theorem cell28_meet : iter 40 981553407880978 = iter 40 8833980670928801 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3761: [1, 3, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8666002 ≠ iter k 77994017 ∧
    iter k 34667794 ≠ iter k 312010145 ∧
    iter k 17750847250 ≠ iter k 159757625249 ∧
    iter k 35495112466 ≠ iter k 319456012193 ∧
    iter k 283962011410 ≠ iter k 2555658102689 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3761
