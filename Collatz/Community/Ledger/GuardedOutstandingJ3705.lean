set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3705.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3705, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3705 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3705.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3705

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










/-- Cell 0 at j = 3705: u = 0 + 3705*2 = 7410, B = 4268242, arrivals 68/138. -/
theorem cell0_arrivals :
    iter 68 4268242 = 1 ∧ iter 138 38414177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4268242 ↔ P 38414177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 137, value 2. -/
theorem cell0_meet : iter 137 4268242 = iter 137 38414177 := by
  decide +kernel
/-- Cell 1 at j = 3705: u = 1 + 3705*4 = 14821, B = 8536978, arrivals 131/139. -/
theorem cell1_arrivals :
    iter 131 8536978 = 1 ∧ iter 139 76832801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8536978 ↔ P 76832801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 8536978 = iter 138 76832801 := by
  decide +kernel
/-- Cell 2 at j = 3705: u = 7 + 3705*8 = 29647, B = 17076754, arrivals 86/121. -/
theorem cell2_arrivals :
    iter 86 17076754 = 1 ∧ iter 121 153690785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17076754 ↔ P 153690785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17076754 ≠ iter k 153690785 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3705: u = 11 + 3705*16 = 59291, B = 34151698, arrivals 133/76. -/
theorem cell3_arrivals :
    iter 133 34151698 = 1 ∧ iter 76 307365281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34151698 ↔ P 307365281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34151698 ≠ iter k 307365281 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3705: u = 19 + 3705*32 = 118579, B = 68301586, arrivals 142/134. -/
theorem cell4_arrivals :
    iter 142 68301586 = 1 ∧ iter 134 614714273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68301586 ↔ P 614714273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 141, value 2. -/
theorem cell4_meet : iter 141 68301586 = iter 141 614714273 := by
  decide +kernel
/-- Cell 5 at j = 3705: u = 3 + 3705*64 = 237123, B = 136582930, arrivals 181/116. -/
theorem cell5_arrivals :
    iter 181 136582930 = 1 ∧ iter 116 1229246369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136582930 ↔ P 1229246369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 136582930 ≠ iter k 1229246369 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3705: u = 99 + 3705*128 = 474339, B = 273219346, arrivals 163/163. -/
theorem cell6_arrivals :
    iter 163 273219346 = 1 ∧ iter 163 2458974113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 273219346 ↔ P 2458974113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 30771884. -/
theorem cell6_meet : iter 19 273219346 = iter 19 2458974113 := by
  decide +kernel
/-- Cell 7 at j = 3705: u = 35 + 3705*256 = 948515, B = 546344722, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 546344722 = 1 ∧ iter 91 4917102497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546344722 ↔ P 4917102497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 82044245. -/
theorem cell7_meet : iter 17 546344722 = iter 17 4917102497 := by
  decide +kernel
/-- Cell 8 at j = 3705: u = 419 + 3705*512 = 1897379, B = 1092890386, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 1092890386 = 1 ∧ iter 165 9836013473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1092890386 ↔ P 9836013473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 62, value 16265. -/
theorem cell8_meet : iter 62 1092890386 = iter 62 9836013473 := by
  decide +kernel
/-- Cell 9 at j = 3705: u = 675 + 3705*1024 = 3794595, B = 2185686802, arrivals 82/139. -/
theorem cell9_arrivals :
    iter 82 2185686802 = 1 ∧ iter 139 19671181217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2185686802 ↔ P 19671181217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2185686802 ≠ iter k 19671181217 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3705: u = 163 + 3705*2048 = 7588003, B = 4370689810, arrivals 148/148. -/
theorem cell10_arrivals :
    iter 148 4370689810 = 1 ∧ iter 148 39336208289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4370689810 ↔ P 39336208289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 114, value 8930. -/
theorem cell10_meet : iter 114 4370689810 = iter 114 39336208289 := by
  decide +kernel
/-- Cell 11 at j = 3705: u = 1187 + 3705*4096 = 15176867, B = 8741875474, arrivals 149/149. -/
theorem cell11_arrivals :
    iter 149 8741875474 = 1 ∧ iter 149 78676879265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8741875474 ↔ P 78676879265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 25, value 138455363. -/
theorem cell11_meet : iter 25 8741875474 = iter 25 78676879265 := by
  decide +kernel
/-- Cell 12 at j = 3705: u = 7331 + 3705*8192 = 30358691, B = 17486606098, arrivals 150/131. -/
theorem cell12_arrivals :
    iter 150 17486606098 = 1 ∧ iter 131 157379454881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17486606098 ↔ P 157379454881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17486606098 ≠ iter k 157379454881 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3705: u = 3235 + 3705*16384 = 60705955, B = 34966630162, arrivals 219/189. -/
theorem cell13_arrivals :
    iter 219 34966630162 = 1 ∧ iter 189 314699671457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34966630162 ↔ P 314699671457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 218, value 2. -/
theorem cell13_meet : iter 218 34966630162 = iter 218 314699671457 := by
  decide +kernel
/-- Cell 14 at j = 3705: u = 11427 + 3705*32768 = 121416867, B = 69936115474, arrivals 220/220. -/
theorem cell14_arrivals :
    iter 220 69936115474 = 1 ∧ iter 220 629425039265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69936115474 ↔ P 629425039265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 108, value 3045215. -/
theorem cell14_meet : iter 108 69936115474 = iter 108 629425039265 := by
  decide +kernel
/-- Cell 16 at j = 3705: u = 27811 + 3705*131072 = 485649571, B = 279734152978, arrivals 154/154. -/
theorem cell16_arrivals :
    iter 154 279734152978 = 1 ∧ iter 154 2517607376801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279734152978 ↔ P 2517607376801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 207678692. -/
theorem cell16_meet : iter 31 279734152978 = iter 31 2517607376801 := by
  decide +kernel
/-- Cell 17 at j = 3705: u = 224419 + 3705*262144 = 971467939, B = 559565532946, arrivals 117/258. -/
theorem cell17_arrivals :
    iter 117 559565532946 = 1 ∧ iter 258 5036089796513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 559565532946 ↔ P 5036089796513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 559565532946 ≠ iter k 5036089796513 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3705: u = 93347 + 3705*524288 = 1942580387, B = 1118926302994, arrivals 121/186. -/
theorem cell18_arrivals :
    iter 121 1118926302994 = 1 ∧ iter 186 10070336726945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1118926302994 ↔ P 10070336726945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1118926302994 ≠ iter k 10070336726945 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3705: u = 409824419 + 3705*452984832 = 1678718626979, B = 966941929139986, arrivals 302/161. -/
theorem cell28_arrivals :
    iter 302 966941929139986 = 1 ∧ iter 161 8702477362259873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 966941929139986 ↔ P 8702477362259873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 966941929139986 ≠ iter k 8702477362259873 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3705: [2, 3, 5, 9, 12, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 17076754 ≠ iter k 153690785 ∧
    iter k 34151698 ≠ iter k 307365281 ∧
    iter k 136582930 ≠ iter k 1229246369 ∧
    iter k 2185686802 ≠ iter k 19671181217 ∧
    iter k 17486606098 ≠ iter k 157379454881 ∧
    iter k 559565532946 ≠ iter k 5036089796513 ∧
    iter k 1118926302994 ≠ iter k 10070336726945 ∧
    iter k 966941929139986 ≠ iter k 8702477362259873 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3705
