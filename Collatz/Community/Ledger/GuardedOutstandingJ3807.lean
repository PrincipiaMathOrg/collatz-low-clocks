set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3807.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3807, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3807 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3807.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3807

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










/-- Cell 0 at j = 3807: u = 0 + 3807*2 = 7614, B = 4385746, arrivals 65/114. -/
theorem cell0_arrivals :
    iter 65 4385746 = 1 ∧ iter 114 39471713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4385746 ↔ P 39471713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4385746 ≠ iter k 39471713 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3807: u = 1 + 3807*4 = 15229, B = 8771986, arrivals 101/101. -/
theorem cell1_arrivals :
    iter 101 8771986 = 1 ∧ iter 101 78947873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8771986 ↔ P 78947873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 57, value 4178. -/
theorem cell1_meet : iter 57 8771986 = iter 57 78947873 := by
  decide +kernel
/-- Cell 2 at j = 3807: u = 7 + 3807*8 = 30463, B = 17546770, arrivals 64/102. -/
theorem cell2_arrivals :
    iter 64 17546770 = 1 ∧ iter 102 157920929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17546770 ↔ P 157920929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 101, value 2. -/
theorem cell2_meet : iter 101 17546770 = iter 101 157920929 := by
  decide +kernel
/-- Cell 3 at j = 3807: u = 11 + 3807*16 = 60923, B = 35091730, arrivals 65/206. -/
theorem cell3_arrivals :
    iter 65 35091730 = 1 ∧ iter 206 315825569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35091730 ↔ P 315825569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 35091730 ≠ iter k 315825569 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3807: u = 19 + 3807*32 = 121843, B = 70181650, arrivals 207/150. -/
theorem cell4_arrivals :
    iter 207 70181650 = 1 ∧ iter 150 631634849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70181650 ↔ P 631634849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 70181650 ≠ iter k 631634849 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3807: u = 3 + 3807*64 = 243651, B = 140343058, arrivals 105/151. -/
theorem cell5_arrivals :
    iter 105 140343058 = 1 ∧ iter 151 1263087521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140343058 ↔ P 1263087521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 150, value 2. -/
theorem cell5_meet : iter 150 140343058 = iter 150 1263087521 := by
  decide +kernel
/-- Cell 6 at j = 3807: u = 99 + 3807*128 = 487395, B = 280739602, arrivals 144/106. -/
theorem cell6_arrivals :
    iter 144 280739602 = 1 ∧ iter 106 2526656417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280739602 ↔ P 2526656417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 280739602 = iter 143 2526656417 := by
  decide +kernel
/-- Cell 7 at j = 3807: u = 35 + 3807*256 = 974627, B = 561385234, arrivals 153/153. -/
theorem cell7_arrivals :
    iter 153 561385234 = 1 ∧ iter 153 5052467105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561385234 ↔ P 5052467105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 126454304. -/
theorem cell7_meet : iter 18 561385234 = iter 18 5052467105 := by
  decide +kernel
/-- Cell 8 at j = 3807: u = 419 + 3807*512 = 1949603, B = 1122971410, arrivals 146/122. -/
theorem cell8_arrivals :
    iter 146 1122971410 = 1 ∧ iter 122 10106742689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1122971410 ↔ P 10106742689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 145, value 2. -/
theorem cell8_meet : iter 145 1122971410 = iter 145 10106742689 := by
  decide +kernel
/-- Cell 9 at j = 3807: u = 675 + 3807*1024 = 3899043, B = 2245848850, arrivals 123/123. -/
theorem cell9_arrivals :
    iter 123 2245848850 = 1 ∧ iter 123 20212639649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2245848850 ↔ P 20212639649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 26677613. -/
theorem cell9_meet : iter 27 2245848850 = iter 27 20212639649 := by
  decide +kernel
/-- Cell 10 at j = 3807: u = 163 + 3807*2048 = 7796899, B = 4491013906, arrivals 75/213. -/
theorem cell10_arrivals :
    iter 75 4491013906 = 1 ∧ iter 213 40419125153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4491013906 ↔ P 40419125153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 212, value 2. -/
theorem cell10_meet : iter 212 4491013906 = iter 212 40419125153 := by
  decide +kernel
/-- Cell 11 at j = 3807: u = 1187 + 3807*4096 = 15594659, B = 8982523666, arrivals 157/157. -/
theorem cell11_arrivals :
    iter 157 8982523666 = 1 ∧ iter 157 80842712993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8982523666 ↔ P 80842712993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 106, value 19316. -/
theorem cell11_meet : iter 106 8982523666 = iter 106 80842712993 := by
  decide +kernel
/-- Cell 12 at j = 3807: u = 7331 + 3807*8192 = 31194275, B = 17967902482, arrivals 158/180. -/
theorem cell12_arrivals :
    iter 158 17967902482 = 1 ∧ iter 180 161711122337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17967902482 ↔ P 161711122337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 179, value 2. -/
theorem cell12_meet : iter 179 17967902482 = iter 179 161711122337 := by
  decide +kernel
/-- Cell 13 at j = 3807: u = 3235 + 3807*16384 = 62377123, B = 35929222930, arrivals 216/159. -/
theorem cell13_arrivals :
    iter 216 35929222930 = 1 ∧ iter 159 323363006369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35929222930 ↔ P 323363006369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35929222930 ≠ iter k 323363006369 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3807: u = 11427 + 3807*32768 = 124759203, B = 71861301010, arrivals 217/217. -/
theorem cell14_arrivals :
    iter 217 71861301010 = 1 ∧ iter 217 646751709089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71861301010 ↔ P 646751709089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 58, value 153997697. -/
theorem cell14_meet : iter 58 71861301010 = iter 58 646751709089 := by
  decide +kernel
/-- Cell 16 at j = 3807: u = 27811 + 3807*131072 = 499018915, B = 287434895122, arrivals 130/181. -/
theorem cell16_arrivals :
    iter 130 287434895122 = 1 ∧ iter 181 2586914056097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287434895122 ↔ P 2586914056097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 287434895122 ≠ iter k 2586914056097 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3807: u = 224419 + 3807*262144 = 998206627, B = 574967017234, arrivals 131/131. -/
theorem cell17_arrivals :
    iter 131 574967017234 = 1 ∧ iter 131 5174703155105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 574967017234 ↔ P 5174703155105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 61, value 5704379. -/
theorem cell17_meet : iter 61 574967017234 = iter 61 5174703155105 := by
  decide +kernel
/-- Cell 18 at j = 3807: u = 93347 + 3807*524288 = 1996057763, B = 1149729271570, arrivals 118/183. -/
theorem cell18_arrivals :
    iter 118 1149729271570 = 1 ∧ iter 183 10347563444129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1149729271570 ↔ P 10347563444129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1149729271570 ≠ iter k 10347563444129 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3807: u = 409824419 + 3807*452984832 = 1724923079843, B = 993555693989650, arrivals 191/264. -/
theorem cell28_arrivals :
    iter 191 993555693989650 = 1 ∧ iter 264 8942001245906849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 993555693989650 ↔ P 8942001245906849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 993555693989650 ≠ iter k 8942001245906849 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 3807: [0, 3, 4, 13, 16, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4385746 ≠ iter k 39471713 ∧
    iter k 35091730 ≠ iter k 315825569 ∧
    iter k 70181650 ≠ iter k 631634849 ∧
    iter k 35929222930 ≠ iter k 323363006369 ∧
    iter k 287434895122 ≠ iter k 2586914056097 ∧
    iter k 1149729271570 ≠ iter k 10347563444129 ∧
    iter k 993555693989650 ≠ iter k 8942001245906849 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3807
