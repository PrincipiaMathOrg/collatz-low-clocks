set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3343.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3343, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3343 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3343.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3343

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










/-- Cell 0 at j = 3343: u = 0 + 3343*2 = 6686, B = 3851218, arrivals 84/76. -/
theorem cell0_arrivals :
    iter 84 3851218 = 1 ∧ iter 76 34660961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3851218 ↔ P 34660961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 83, value 2. -/
theorem cell0_meet : iter 83 3851218 = iter 83 34660961 := by
  decide +kernel
/-- Cell 1 at j = 3343: u = 1 + 3343*4 = 13373, B = 7702930, arrivals 85/77. -/
theorem cell1_arrivals :
    iter 85 7702930 = 1 ∧ iter 77 69326369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7702930 ↔ P 69326369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 84, value 2. -/
theorem cell1_meet : iter 84 7702930 = iter 84 69326369 := by
  decide +kernel
/-- Cell 2 at j = 3343: u = 7 + 3343*8 = 26751, B = 15408658, arrivals 105/143. -/
theorem cell2_arrivals :
    iter 105 15408658 = 1 ∧ iter 143 138677921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15408658 ↔ P 138677921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 142, value 2. -/
theorem cell2_meet : iter 142 15408658 = iter 142 138677921 := by
  decide +kernel
/-- Cell 3 at j = 3343: u = 11 + 3343*16 = 53499, B = 30815506, arrivals 155/109. -/
theorem cell3_arrivals :
    iter 155 30815506 = 1 ∧ iter 109 277339553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30815506 ↔ P 277339553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 154, value 2. -/
theorem cell3_meet : iter 154 30815506 = iter 154 277339553 := by
  decide +kernel
/-- Cell 4 at j = 3343: u = 19 + 3343*32 = 106995, B = 61629202, arrivals 145/110. -/
theorem cell4_arrivals :
    iter 145 61629202 = 1 ∧ iter 110 554662817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61629202 ↔ P 554662817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 61629202 ≠ iter k 554662817 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3343: u = 3 + 3343*64 = 213955, B = 123238162, arrivals 111/111. -/
theorem cell5_arrivals :
    iter 111 123238162 = 1 ∧ iter 111 1109143457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123238162 ↔ P 1109143457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 77, value 29747. -/
theorem cell5_meet : iter 77 123238162 = iter 77 1109143457 := by
  decide +kernel
/-- Cell 6 at j = 3343: u = 99 + 3343*128 = 428003, B = 246529810, arrivals 147/174. -/
theorem cell6_arrivals :
    iter 147 246529810 = 1 ∧ iter 174 2218768289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246529810 ↔ P 2218768289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 246529810 ≠ iter k 2218768289 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3343: u = 35 + 3343*256 = 855843, B = 492965650, arrivals 94/94. -/
theorem cell7_arrivals :
    iter 94 492965650 = 1 ∧ iter 94 4436690849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492965650 ↔ P 4436690849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 111042515. -/
theorem cell7_meet : iter 18 492965650 = iter 18 4436690849 := by
  decide +kernel
/-- Cell 8 at j = 3343: u = 419 + 3343*512 = 1712035, B = 986132242, arrivals 149/114. -/
theorem cell8_arrivals :
    iter 149 986132242 = 1 ∧ iter 114 8875190177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 986132242 ↔ P 8875190177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 986132242 ≠ iter k 8875190177 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3343: u = 675 + 3343*1024 = 3423907, B = 1972170514, arrivals 188/215. -/
theorem cell9_arrivals :
    iter 188 1972170514 = 1 ∧ iter 215 17749534625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1972170514 ↔ P 17749534625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1972170514 ≠ iter k 17749534625 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3343: u = 163 + 3343*2048 = 6846627, B = 3943657234, arrivals 97/162. -/
theorem cell10_arrivals :
    iter 97 3943657234 = 1 ∧ iter 162 35492915105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3943657234 ↔ P 35492915105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3943657234 ≠ iter k 35492915105 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3343: u = 1187 + 3343*4096 = 13694115, B = 7887810322, arrivals 152/133. -/
theorem cell11_arrivals :
    iter 152 7887810322 = 1 ∧ iter 133 70990292897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7887810322 ↔ P 70990292897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7887810322 ≠ iter k 70990292897 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3343: u = 7331 + 3343*8192 = 27393187, B = 15778475794, arrivals 153/180. -/
theorem cell12_arrivals :
    iter 153 15778475794 = 1 ∧ iter 180 142006282145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15778475794 ↔ P 142006282145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15778475794 ≠ iter k 142006282145 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3343: u = 3235 + 3343*16384 = 54774947, B = 31550369554, arrivals 154/135. -/
theorem cell13_arrivals :
    iter 154 31550369554 = 1 ∧ iter 135 283953325985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31550369554 ↔ P 283953325985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31550369554 ≠ iter k 283953325985 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3343: u = 11427 + 3343*32768 = 109554851, B = 63103594258, arrivals 250/182. -/
theorem cell14_arrivals :
    iter 250 63103594258 = 1 ∧ iter 182 567932348321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63103594258 ↔ P 567932348321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 249, value 2. -/
theorem cell14_meet : iter 249 63103594258 = iter 249 567932348321 := by
  decide +kernel
/-- Cell 16 at j = 3343: u = 27811 + 3343*131072 = 438201507, B = 252404068114, arrivals 122/206. -/
theorem cell16_arrivals :
    iter 122 252404068114 = 1 ∧ iter 206 2271636613025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252404068114 ↔ P 2271636613025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 205, value 2. -/
theorem cell16_meet : iter 205 252404068114 = iter 205 2271636613025 := by
  decide +kernel
/-- Cell 17 at j = 3343: u = 224419 + 3343*262144 = 876571811, B = 504905363218, arrivals 253/123. -/
theorem cell17_arrivals :
    iter 253 504905363218 = 1 ∧ iter 123 4544148268961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504905363218 ↔ P 4544148268961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 252, value 2. -/
theorem cell17_meet : iter 252 504905363218 = iter 252 4544148268961 := by
  decide +kernel
/-- Cell 18 at j = 3343: u = 93347 + 3343*524288 = 1752788131, B = 1009605963538, arrivals 124/124. -/
theorem cell18_arrivals :
    iter 124 1009605963538 = 1 ∧ iter 124 9086453671841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1009605963538 ↔ P 9086453671841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 89, value 59492. -/
theorem cell18_meet : iter 89 1009605963538 = iter 89 9086453671841 := by
  decide +kernel
/-- Cell 28 at j = 3343: u = 409824419 + 3343*452984832 = 1514738117795, B = 872489155850002, arrivals 191/191. -/
theorem cell28_arrivals :
    iter 191 872489155850002 = 1 ∧ iter 191 7852402402650017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 872489155850002 ↔ P 7852402402650017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 80, value 974917946. -/
theorem cell28_meet : iter 80 872489155850002 = iter 80 7852402402650017 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3343: [4, 6, 8, 9, 10, 11, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 61629202 ≠ iter k 554662817 ∧
    iter k 246529810 ≠ iter k 2218768289 ∧
    iter k 986132242 ≠ iter k 8875190177 ∧
    iter k 1972170514 ≠ iter k 17749534625 ∧
    iter k 3943657234 ≠ iter k 35492915105 ∧
    iter k 7887810322 ≠ iter k 70990292897 ∧
    iter k 15778475794 ≠ iter k 142006282145 ∧
    iter k 31550369554 ≠ iter k 283953325985 :=
  ⟨cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3343
