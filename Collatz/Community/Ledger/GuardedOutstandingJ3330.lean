set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3330.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3330, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3330 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3330.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3330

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










/-- Cell 0 at j = 3330: u = 0 + 3330*2 = 6660, B = 3836242, arrivals 133/160. -/
theorem cell0_arrivals :
    iter 133 3836242 = 1 ∧ iter 160 34526177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3836242 ↔ P 34526177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3836242 ≠ iter k 34526177 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3330: u = 1 + 3330*4 = 13321, B = 7672978, arrivals 180/77. -/
theorem cell1_arrivals :
    iter 180 7672978 = 1 ∧ iter 77 69056801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7672978 ↔ P 69056801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7672978 ≠ iter k 69056801 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3330: u = 7 + 3330*8 = 26647, B = 15348754, arrivals 78/116. -/
theorem cell2_arrivals :
    iter 78 15348754 = 1 ∧ iter 116 138138785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15348754 ↔ P 138138785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 15348754 = iter 115 138138785 := by
  decide +kernel
/-- Cell 3 at j = 3330: u = 11 + 3330*16 = 53291, B = 30695698, arrivals 155/182. -/
theorem cell3_arrivals :
    iter 155 30695698 = 1 ∧ iter 182 276261281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30695698 ↔ P 276261281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 30695698 ≠ iter k 276261281 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3330: u = 19 + 3330*32 = 106579, B = 61389586, arrivals 80/88. -/
theorem cell4_arrivals :
    iter 80 61389586 = 1 ∧ iter 88 552506273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61389586 ↔ P 552506273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 87, value 2. -/
theorem cell4_meet : iter 87 61389586 = iter 87 552506273 := by
  decide +kernel
/-- Cell 5 at j = 3330: u = 3 + 3330*64 = 213123, B = 122758930, arrivals 184/184. -/
theorem cell5_arrivals :
    iter 184 122758930 = 1 ∧ iter 184 1104830369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122758930 ↔ P 1104830369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 2076239. -/
theorem cell5_meet : iter 36 122758930 = iter 36 1104830369 := by
  decide +kernel
/-- Cell 6 at j = 3330: u = 99 + 3330*128 = 426339, B = 245571346, arrivals 204/204. -/
theorem cell6_arrivals :
    iter 204 245571346 = 1 ∧ iter 204 2210142113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245571346 ↔ P 2210142113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 35, value 24920282. -/
theorem cell6_meet : iter 35 245571346 = iter 35 2210142113 := by
  decide +kernel
/-- Cell 7 at j = 3330: u = 35 + 3330*256 = 852515, B = 491048722, arrivals 121/83. -/
theorem cell7_arrivals :
    iter 121 491048722 = 1 ∧ iter 83 4419438497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491048722 ↔ P 4419438497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 120, value 2. -/
theorem cell7_meet : iter 120 491048722 = iter 120 4419438497 := by
  decide +kernel
/-- Cell 8 at j = 3330: u = 419 + 3330*512 = 1705379, B = 982298386, arrivals 160/187. -/
theorem cell8_arrivals :
    iter 160 982298386 = 1 ∧ iter 187 8840685473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 982298386 ↔ P 8840685473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 982298386 ≠ iter k 8840685473 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3330: u = 675 + 3330*1024 = 3410595, B = 1964502802, arrivals 318/188. -/
theorem cell9_arrivals :
    iter 318 1964502802 = 1 ∧ iter 188 17680525217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1964502802 ↔ P 17680525217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 317, value 2. -/
theorem cell9_meet : iter 317 1964502802 = iter 317 17680525217 := by
  decide +kernel
/-- Cell 10 at j = 3330: u = 163 + 3330*2048 = 6820003, B = 3928321810, arrivals 94/143. -/
theorem cell10_arrivals :
    iter 94 3928321810 = 1 ∧ iter 143 35354896289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3928321810 ↔ P 35354896289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3928321810 ≠ iter k 35354896289 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3330: u = 1187 + 3330*4096 = 13640867, B = 7857139474, arrivals 98/209. -/
theorem cell11_arrivals :
    iter 98 7857139474 = 1 ∧ iter 209 70714255265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7857139474 ↔ P 70714255265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7857139474 ≠ iter k 70714255265 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3330: u = 7331 + 3330*8192 = 27286691, B = 15717134098, arrivals 153/148. -/
theorem cell12_arrivals :
    iter 153 15717134098 = 1 ∧ iter 148 141454206881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15717134098 ↔ P 141454206881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15717134098 ≠ iter k 141454206881 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3330: u = 3235 + 3330*16384 = 54561955, B = 31427686162, arrivals 154/211. -/
theorem cell13_arrivals :
    iter 154 31427686162 = 1 ∧ iter 211 282849175457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31427686162 ↔ P 282849175457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31427686162 ≠ iter k 282849175457 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3330: u = 11427 + 3330*32768 = 109128867, B = 62858227474, arrivals 101/174. -/
theorem cell14_arrivals :
    iter 101 62858227474 = 1 ∧ iter 174 565724047265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62858227474 ↔ P 565724047265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62858227474 ≠ iter k 565724047265 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3330: u = 27811 + 3330*131072 = 436497571, B = 251422600978, arrivals 214/214. -/
theorem cell16_arrivals :
    iter 214 251422600978 = 1 ∧ iter 214 2262803408801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251422600978 ↔ P 2262803408801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 373319570. -/
theorem cell16_meet : iter 30 251422600978 = iter 30 2262803408801 := by
  decide +kernel
/-- Cell 17 at j = 3330: u = 224419 + 3330*262144 = 873163939, B = 502942428946, arrivals 158/253. -/
theorem cell17_arrivals :
    iter 158 502942428946 = 1 ∧ iter 253 4526481860513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502942428946 ↔ P 4526481860513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 502942428946 ≠ iter k 4526481860513 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3330: u = 93347 + 3330*524288 = 1745972387, B = 1005680094994, arrivals 154/262. -/
theorem cell18_arrivals :
    iter 154 1005680094994 = 1 ∧ iter 262 9051120854945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1005680094994 ↔ P 9051120854945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 261, value 2. -/
theorem cell18_meet : iter 261 1005680094994 = iter 261 9051120854945 := by
  decide +kernel
/-- Cell 28 at j = 3330: u = 409824419 + 3330*452984832 = 1508849314979, B = 869097205427986, arrivals 210/210. -/
theorem cell28_arrivals :
    iter 210 869097205427986 = 1 ∧ iter 210 7821874848851873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 869097205427986 ↔ P 7821874848851873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 70, value 36830920421. -/
theorem cell28_meet : iter 70 869097205427986 = iter 70 7821874848851873 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3330: [0, 1, 3, 8, 10, 11, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3836242 ≠ iter k 34526177 ∧
    iter k 7672978 ≠ iter k 69056801 ∧
    iter k 30695698 ≠ iter k 276261281 ∧
    iter k 982298386 ≠ iter k 8840685473 ∧
    iter k 3928321810 ≠ iter k 35354896289 ∧
    iter k 7857139474 ≠ iter k 70714255265 ∧
    iter k 15717134098 ≠ iter k 141454206881 ∧
    iter k 31427686162 ≠ iter k 282849175457 ∧
    iter k 62858227474 ≠ iter k 565724047265 ∧
    iter k 502942428946 ≠ iter k 4526481860513 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3330
