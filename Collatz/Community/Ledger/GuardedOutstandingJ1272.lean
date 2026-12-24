set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1272.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1272, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1272 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1272.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1272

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










/-- Cell 0 at j = 1272: u = 0 + 1272*2 = 2544, B = 1465426, arrivals 100/100. -/
theorem cell0_arrivals :
    iter 100 1465426 = 1 ∧ iter 100 13188833 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1465426 ↔ P 13188833 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 24, value 139259. -/
theorem cell0_meet : iter 24 1465426 = iter 24 13188833 := by
  decide +kernel
/-- Cell 1 at j = 1272: u = 1 + 1272*4 = 5089, B = 2931346, arrivals 139/101. -/
theorem cell1_arrivals :
    iter 139 2931346 = 1 ∧ iter 101 26382113 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2931346 ↔ P 26382113 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 138, value 2. -/
theorem cell1_meet : iter 138 2931346 = iter 138 26382113 := by
  decide +kernel
/-- Cell 2 at j = 1272: u = 7 + 1272*8 = 10183, B = 5865490, arrivals 121/205. -/
theorem cell2_arrivals :
    iter 121 5865490 = 1 ∧ iter 205 52789409 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5865490 ↔ P 52789409 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 204, value 2. -/
theorem cell2_meet : iter 204 5865490 = iter 204 52789409 := by
  decide +kernel
/-- Cell 3 at j = 1272: u = 11 + 1272*16 = 20363, B = 11729170, arrivals 130/225. -/
theorem cell3_arrivals :
    iter 130 11729170 = 1 ∧ iter 225 105562529 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11729170 ↔ P 105562529 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11729170 ≠ iter k 105562529 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1272: u = 19 + 1272*32 = 40723, B = 23456530, arrivals 142/142. -/
theorem cell4_arrivals :
    iter 142 23456530 = 1 ∧ iter 142 211108769 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23456530 ↔ P 211108769 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 32, value 705287. -/
theorem cell4_meet : iter 32 23456530 = iter 32 211108769 := by
  decide +kernel
/-- Cell 5 at j = 1272: u = 3 + 1272*64 = 81411, B = 46892818, arrivals 208/89. -/
theorem cell5_arrivals :
    iter 208 46892818 = 1 ∧ iter 89 422035361 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46892818 ↔ P 422035361 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 46892818 ≠ iter k 422035361 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1272: u = 99 + 1272*128 = 162915, B = 93839122, arrivals 125/87. -/
theorem cell6_arrivals :
    iter 125 93839122 = 1 ∧ iter 87 844552097 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93839122 ↔ P 844552097 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 124, value 2. -/
theorem cell6_meet : iter 124 93839122 = iter 124 844552097 := by
  decide +kernel
/-- Cell 7 at j = 1272: u = 35 + 1272*256 = 325667, B = 187584274, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 187584274 = 1 ∧ iter 88 1688258465 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187584274 ↔ P 1688258465 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 18779609. -/
theorem cell7_meet : iter 16 187584274 = iter 16 1688258465 := by
  decide +kernel
/-- Cell 8 at j = 1272: u = 419 + 1272*512 = 651683, B = 375369490, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 375369490 = 1 ∧ iter 165 3378325409 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 375369490 ↔ P 3378325409 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 28184501. -/
theorem cell8_meet : iter 18 375369490 = iter 18 3378325409 := by
  decide +kernel
/-- Cell 9 at j = 1272: u = 675 + 1272*1024 = 1303203, B = 750645010, arrivals 136/147. -/
theorem cell9_arrivals :
    iter 136 750645010 = 1 ∧ iter 147 6755805089 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 750645010 ↔ P 6755805089 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 750645010 ≠ iter k 6755805089 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1272: u = 163 + 1272*2048 = 2605219, B = 1500606226, arrivals 110/129. -/
theorem cell10_arrivals :
    iter 110 1500606226 = 1 ∧ iter 129 13505456033 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1500606226 ↔ P 13505456033 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1500606226 ≠ iter k 13505456033 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1272: u = 1187 + 1272*4096 = 5211299, B = 3001708306, arrivals 111/149. -/
theorem cell11_arrivals :
    iter 111 3001708306 = 1 ∧ iter 149 27015374753 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3001708306 ↔ P 27015374753 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 148, value 2. -/
theorem cell11_meet : iter 148 3001708306 = iter 148 27015374753 := by
  decide +kernel
/-- Cell 12 at j = 1272: u = 7331 + 1272*8192 = 10427555, B = 6006271762, arrivals 131/215. -/
theorem cell12_arrivals :
    iter 131 6006271762 = 1 ∧ iter 215 54056445857 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6006271762 ↔ P 54056445857 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 214, value 2. -/
theorem cell12_meet : iter 214 6006271762 = iter 214 54056445857 := by
  decide +kernel
/-- Cell 13 at j = 1272: u = 3235 + 1272*16384 = 20843683, B = 12005961490, arrivals 113/235. -/
theorem cell13_arrivals :
    iter 113 12005961490 = 1 ∧ iter 235 108053653409 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12005961490 ↔ P 108053653409 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 234, value 2. -/
theorem cell13_meet : iter 234 12005961490 = iter 234 108053653409 := by
  decide +kernel
/-- Cell 14 at j = 1272: u = 11427 + 1272*32768 = 41692323, B = 24014778130, arrivals 160/114. -/
theorem cell14_arrivals :
    iter 160 24014778130 = 1 ∧ iter 114 216133003169 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24014778130 ↔ P 216133003169 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 159, value 2. -/
theorem cell14_meet : iter 159 24014778130 = iter 159 216133003169 := by
  decide +kernel
/-- Cell 16 at j = 1272: u = 27811 + 1272*131072 = 166751395, B = 96048803602, arrivals 97/135. -/
theorem cell16_arrivals :
    iter 97 96048803602 = 1 ∧ iter 135 864439232417 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96048803602 ↔ P 864439232417 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 134, value 2. -/
theorem cell16_meet : iter 134 96048803602 = iter 134 864439232417 := by
  decide +kernel
/-- Cell 17 at j = 1272: u = 224419 + 1272*262144 = 333671587, B = 192194834194, arrivals 174/174. -/
theorem cell17_arrivals :
    iter 174 192194834194 = 1 ∧ iter 174 1729753507745 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192194834194 ↔ P 1729753507745 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 70, value 301664. -/
theorem cell17_meet : iter 70 192194834194 = iter 70 1729753507745 := by
  decide +kernel
/-- Cell 18 at j = 1272: u = 93347 + 1272*524288 = 666987683, B = 384184905490, arrivals 156/229. -/
theorem cell18_arrivals :
    iter 156 384184905490 = 1 ∧ iter 229 3457664149409 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 384184905490 ↔ P 3457664149409 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 384184905490 ≠ iter k 3457664149409 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1272: u = 409824419 + 1272*452984832 = 576606530723, B = 332125361696530, arrivals 237/264. -/
theorem cell28_arrivals :
    iter 237 332125361696530 = 1 ∧ iter 264 2989128255268769 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 332125361696530 ↔ P 2989128255268769 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 332125361696530 ≠ iter k 2989128255268769 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 1272: [3, 5, 9, 10, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11729170 ≠ iter k 105562529 ∧
    iter k 46892818 ≠ iter k 422035361 ∧
    iter k 750645010 ≠ iter k 6755805089 ∧
    iter k 1500606226 ≠ iter k 13505456033 ∧
    iter k 384184905490 ≠ iter k 3457664149409 ∧
    iter k 332125361696530 ≠ iter k 2989128255268769 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1272
