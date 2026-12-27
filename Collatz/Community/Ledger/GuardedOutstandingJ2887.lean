set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2887.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2887, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2887 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2887.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2887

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










/-- Cell 0 at j = 2887: u = 0 + 2887*2 = 5774, B = 3325906, arrivals 155/71. -/
theorem cell0_arrivals :
    iter 155 3325906 = 1 ∧ iter 71 29933153 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3325906 ↔ P 29933153 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 154, value 2. -/
theorem cell0_meet : iter 154 3325906 = iter 154 29933153 := by
  decide +kernel
/-- Cell 1 at j = 2887: u = 1 + 2887*4 = 11549, B = 6652306, arrivals 45/94. -/
theorem cell1_arrivals :
    iter 45 6652306 = 1 ∧ iter 94 59870753 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6652306 ↔ P 59870753 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6652306 ≠ iter k 59870753 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2887: u = 7 + 2887*8 = 23103, B = 13307410, arrivals 95/111. -/
theorem cell2_arrivals :
    iter 95 13307410 = 1 ∧ iter 111 119766689 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13307410 ↔ P 119766689 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 110, value 2. -/
theorem cell2_meet : iter 110 13307410 = iter 110 119766689 := by
  decide +kernel
/-- Cell 3 at j = 2887: u = 11 + 2887*16 = 46203, B = 26613010, arrivals 112/96. -/
theorem cell3_arrivals :
    iter 112 26613010 = 1 ∧ iter 96 239517089 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26613010 ↔ P 239517089 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 111, value 2. -/
theorem cell3_meet : iter 111 26613010 = iter 111 239517089 := by
  decide +kernel
/-- Cell 4 at j = 2887: u = 19 + 2887*32 = 92403, B = 53224210, arrivals 197/97. -/
theorem cell4_arrivals :
    iter 197 53224210 = 1 ∧ iter 97 479017889 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53224210 ↔ P 479017889 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 196, value 2. -/
theorem cell4_meet : iter 196 53224210 = iter 196 479017889 := by
  decide +kernel
/-- Cell 5 at j = 2887: u = 3 + 2887*64 = 184771, B = 106428178, arrivals 182/76. -/
theorem cell5_arrivals :
    iter 182 106428178 = 1 ∧ iter 76 957853601 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106428178 ↔ P 957853601 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 181, value 2. -/
theorem cell5_meet : iter 181 106428178 = iter 181 957853601 := by
  decide +kernel
/-- Cell 6 at j = 2887: u = 99 + 2887*128 = 369635, B = 212909842, arrivals 142/99. -/
theorem cell6_arrivals :
    iter 142 212909842 = 1 ∧ iter 99 1916188577 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 212909842 ↔ P 1916188577 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 212909842 ≠ iter k 1916188577 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2887: u = 35 + 2887*256 = 739107, B = 425725714, arrivals 189/78. -/
theorem cell7_arrivals :
    iter 189 425725714 = 1 ∧ iter 78 3831531425 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 425725714 ↔ P 3831531425 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 425725714 ≠ iter k 3831531425 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2887: u = 419 + 2887*512 = 1478563, B = 851652370, arrivals 136/144. -/
theorem cell8_arrivals :
    iter 136 851652370 = 1 ∧ iter 144 7664871329 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 851652370 ↔ P 7664871329 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 143, value 2. -/
theorem cell8_meet : iter 143 851652370 = iter 143 7664871329 := by
  decide +kernel
/-- Cell 9 at j = 2887: u = 675 + 2887*1024 = 2956963, B = 1703210770, arrivals 137/118. -/
theorem cell9_arrivals :
    iter 137 1703210770 = 1 ∧ iter 118 15328896929 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1703210770 ↔ P 15328896929 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1703210770 ≠ iter k 15328896929 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2887: u = 163 + 2887*2048 = 5912739, B = 3405737746, arrivals 165/138. -/
theorem cell10_arrivals :
    iter 165 3405737746 = 1 ∧ iter 138 30651639713 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3405737746 ↔ P 30651639713 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3405737746 ≠ iter k 30651639713 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2887: u = 1187 + 2887*4096 = 11826339, B = 6811971346, arrivals 136/136. -/
theorem cell11_arrivals :
    iter 136 6811971346 = 1 ∧ iter 136 61307742113 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6811971346 ↔ P 61307742113 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 22757879. -/
theorem cell11_meet : iter 32 6811971346 = iter 32 61307742113 := by
  decide +kernel
/-- Cell 12 at j = 2887: u = 7331 + 2887*8192 = 23657635, B = 13626797842, arrivals 148/175. -/
theorem cell12_arrivals :
    iter 148 13626797842 = 1 ∧ iter 175 122641180577 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13626797842 ↔ P 122641180577 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13626797842 ≠ iter k 122641180577 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2887: u = 3235 + 2887*16384 = 47303843, B = 27247013650, arrivals 195/206. -/
theorem cell13_arrivals :
    iter 195 27247013650 = 1 ∧ iter 206 245223122849 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27247013650 ↔ P 245223122849 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 27247013650 ≠ iter k 245223122849 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2887: u = 11427 + 2887*32768 = 94612643, B = 54496882450, arrivals 142/142. -/
theorem cell14_arrivals :
    iter 142 54496882450 = 1 ∧ iter 142 490471942049 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54496882450 ↔ P 490471942049 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 89, value 2341001. -/
theorem cell14_meet : iter 89 54496882450 = iter 89 490471942049 := by
  decide +kernel
/-- Cell 16 at j = 2887: u = 27811 + 2887*131072 = 378432675, B = 217977220882, arrivals 125/125. -/
theorem cell16_arrivals :
    iter 125 217977220882 = 1 ∧ iter 125 1961794987937 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217977220882 ↔ P 1961794987937 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 1638523181. -/
theorem cell16_meet : iter 34 217977220882 = iter 34 1961794987937 := by
  decide +kernel
/-- Cell 17 at j = 2887: u = 224419 + 2887*262144 = 757034147, B = 436051668754, arrivals 110/145. -/
theorem cell17_arrivals :
    iter 110 436051668754 = 1 ∧ iter 145 3924465018785 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 436051668754 ↔ P 3924465018785 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 436051668754 ≠ iter k 3924465018785 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2887: u = 93347 + 2887*524288 = 1513712803, B = 871898574610, arrivals 219/195. -/
theorem cell18_arrivals :
    iter 219 871898574610 = 1 ∧ iter 195 7847087171489 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 871898574610 ↔ P 7847087171489 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 218, value 2. -/
theorem cell18_meet : iter 218 871898574610 = iter 218 7847087171489 := by
  decide +kernel
/-- Cell 28 at j = 2887: u = 409824419 + 2887*452984832 = 1308177034403, B = 753509971816210, arrivals 178/300. -/
theorem cell28_arrivals :
    iter 178 753509971816210 = 1 ∧ iter 300 6781589746345889 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 753509971816210 ↔ P 6781589746345889 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 299, value 2. -/
theorem cell28_meet : iter 299 753509971816210 = iter 299 6781589746345889 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2887: [1, 6, 7, 9, 10, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6652306 ≠ iter k 59870753 ∧
    iter k 212909842 ≠ iter k 1916188577 ∧
    iter k 425725714 ≠ iter k 3831531425 ∧
    iter k 1703210770 ≠ iter k 15328896929 ∧
    iter k 3405737746 ≠ iter k 30651639713 ∧
    iter k 13626797842 ≠ iter k 122641180577 ∧
    iter k 27247013650 ≠ iter k 245223122849 ∧
    iter k 436051668754 ≠ iter k 3924465018785 :=
  ⟨cell1_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2887
