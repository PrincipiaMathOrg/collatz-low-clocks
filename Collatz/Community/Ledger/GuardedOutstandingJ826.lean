set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 826.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 826, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 826 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 826.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ826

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










/-- Cell 0 at j = 826: u = 0 + 826*2 = 1652, B = 951634, arrivals 85/69. -/
theorem cell0_arrivals :
    iter 85 951634 = 1 ∧ iter 69 8564705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 951634 ↔ P 8564705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 84, value 2. -/
theorem cell0_meet : iter 84 951634 = iter 84 8564705 := by
  decide +kernel
/-- Cell 1 at j = 826: u = 1 + 826*4 = 3305, B = 1903762, arrivals 102/159. -/
theorem cell1_arrivals :
    iter 102 1903762 = 1 ∧ iter 159 17133857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1903762 ↔ P 17133857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1903762 ≠ iter k 17133857 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 826: u = 7 + 826*8 = 6615, B = 3810322, arrivals 57/141. -/
theorem cell2_arrivals :
    iter 57 3810322 = 1 ∧ iter 141 34292897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3810322 ↔ P 34292897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 140, value 2. -/
theorem cell2_meet : iter 140 3810322 = iter 140 34292897 := by
  decide +kernel
/-- Cell 3 at j = 826: u = 11 + 826*16 = 13227, B = 7618834, arrivals 199/104. -/
theorem cell3_arrivals :
    iter 199 7618834 = 1 ∧ iter 104 68569505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7618834 ↔ P 68569505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7618834 ≠ iter k 68569505 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 826: u = 19 + 826*32 = 26451, B = 15235858, arrivals 89/89. -/
theorem cell4_arrivals :
    iter 89 15235858 = 1 ∧ iter 89 137122721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15235858 ↔ P 137122721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 60, value 911. -/
theorem cell4_meet : iter 60 15235858 = iter 60 137122721 := by
  decide +kernel
/-- Cell 5 at j = 826: u = 3 + 826*64 = 52867, B = 30451474, arrivals 144/171. -/
theorem cell5_arrivals :
    iter 144 30451474 = 1 ∧ iter 171 274063265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30451474 ↔ P 274063265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 30451474 ≠ iter k 274063265 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 826: u = 99 + 826*128 = 105827, B = 60956434, arrivals 183/183. -/
theorem cell6_arrivals :
    iter 183 60956434 = 1 ∧ iter 183 548607905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60956434 ↔ P 548607905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 97, value 830. -/
theorem cell6_meet : iter 97 60956434 = iter 97 548607905 := by
  decide +kernel
/-- Cell 7 at j = 826: u = 35 + 826*256 = 211491, B = 121818898, arrivals 92/173. -/
theorem cell7_arrivals :
    iter 92 121818898 = 1 ∧ iter 173 1096370081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121818898 ↔ P 1096370081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 121818898 ≠ iter k 1096370081 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 826: u = 419 + 826*512 = 423331, B = 243838738, arrivals 101/109. -/
theorem cell8_arrivals :
    iter 101 243838738 = 1 ∧ iter 109 2194548641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243838738 ↔ P 2194548641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 108, value 2. -/
theorem cell8_meet : iter 108 243838738 = iter 108 2194548641 := by
  decide +kernel
/-- Cell 9 at j = 826: u = 675 + 826*1024 = 846499, B = 487583506, arrivals 205/175. -/
theorem cell9_arrivals :
    iter 205 487583506 = 1 ∧ iter 175 4388251553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 487583506 ↔ P 4388251553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 204, value 2. -/
theorem cell9_meet : iter 204 487583506 = iter 204 4388251553 := by
  decide +kernel
/-- Cell 10 at j = 826: u = 163 + 826*2048 = 1691811, B = 974483218, arrivals 141/176. -/
theorem cell10_arrivals :
    iter 141 974483218 = 1 ∧ iter 176 8770348961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 974483218 ↔ P 8770348961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 974483218 ≠ iter k 8770348961 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 826: u = 1187 + 826*4096 = 3384483, B = 1949462290, arrivals 207/177. -/
theorem cell11_arrivals :
    iter 207 1949462290 = 1 ∧ iter 177 17545160609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1949462290 ↔ P 17545160609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 206, value 2. -/
theorem cell11_meet : iter 206 1949462290 = iter 206 17545160609 := by
  decide +kernel
/-- Cell 12 at j = 826: u = 7331 + 826*8192 = 6773923, B = 3901779730, arrivals 162/178. -/
theorem cell12_arrivals :
    iter 162 3901779730 = 1 ∧ iter 178 35116017569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3901779730 ↔ P 35116017569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 177, value 2. -/
theorem cell12_meet : iter 177 3901779730 = iter 177 35116017569 := by
  decide +kernel
/-- Cell 13 at j = 826: u = 3235 + 826*16384 = 13536419, B = 7796977426, arrivals 152/217. -/
theorem cell13_arrivals :
    iter 152 7796977426 = 1 ∧ iter 217 70172796833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7796977426 ↔ P 70172796833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7796977426 ≠ iter k 70172796833 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 826: u = 11427 + 826*32768 = 27077795, B = 15596810002, arrivals 172/115. -/
theorem cell14_arrivals :
    iter 172 15596810002 = 1 ∧ iter 115 140371290017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15596810002 ↔ P 140371290017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 15596810002 ≠ iter k 140371290017 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 826: u = 27811 + 826*131072 = 108293283, B = 62376931090, arrivals 239/117. -/
theorem cell16_arrivals :
    iter 239 62376931090 = 1 ∧ iter 117 561392379809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62376931090 ↔ P 561392379809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 238, value 2. -/
theorem cell16_meet : iter 238 62376931090 = iter 238 561392379809 := by
  decide +kernel
/-- Cell 17 at j = 826: u = 224419 + 826*262144 = 216755363, B = 124851089170, arrivals 118/118. -/
theorem cell17_arrivals :
    iter 118 124851089170 = 1 ∧ iter 118 1123659802529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124851089170 ↔ P 1123659802529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 79, value 93008. -/
theorem cell17_meet : iter 79 124851089170 = iter 79 1123659802529 := by
  decide +kernel
/-- Cell 18 at j = 826: u = 93347 + 826*524288 = 433155235, B = 249497415442, arrivals 184/141. -/
theorem cell18_arrivals :
    iter 184 249497415442 = 1 ∧ iter 141 2245476738977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249497415442 ↔ P 2245476738977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 249497415442 ≠ iter k 2245476738977 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 826: u = 409824419 + 826*452984832 = 374575295651, B = 215755370295058, arrivals 173/273. -/
theorem cell28_arrivals :
    iter 173 215755370295058 = 1 ∧ iter 273 1941798332655521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215755370295058 ↔ P 1941798332655521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 272, value 2. -/
theorem cell28_meet : iter 272 215755370295058 = iter 272 1941798332655521 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 826: [1, 3, 5, 7, 10, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1903762 ≠ iter k 17133857 ∧
    iter k 7618834 ≠ iter k 68569505 ∧
    iter k 30451474 ≠ iter k 274063265 ∧
    iter k 121818898 ≠ iter k 1096370081 ∧
    iter k 974483218 ≠ iter k 8770348961 ∧
    iter k 7796977426 ≠ iter k 70172796833 ∧
    iter k 15596810002 ≠ iter k 140371290017 ∧
    iter k 249497415442 ≠ iter k 2245476738977 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ826
