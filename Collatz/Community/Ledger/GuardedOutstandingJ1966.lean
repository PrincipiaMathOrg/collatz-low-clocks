set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1966.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1966, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1966 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1966.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1966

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










/-- Cell 0 at j = 1966: u = 0 + 1966*2 = 3932, B = 2264914, arrivals 91/137. -/
theorem cell0_arrivals :
    iter 91 2264914 = 1 ∧ iter 137 20384225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2264914 ↔ P 20384225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 136, value 2. -/
theorem cell0_meet : iter 136 2264914 = iter 136 20384225 := by
  decide +kernel
/-- Cell 1 at j = 1966: u = 1 + 1966*4 = 7865, B = 4530322, arrivals 100/165. -/
theorem cell1_arrivals :
    iter 100 4530322 = 1 ∧ iter 165 40772897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4530322 ↔ P 40772897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4530322 ≠ iter k 40772897 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1966: u = 7 + 1966*8 = 15735, B = 9063442, arrivals 93/250. -/
theorem cell2_arrivals :
    iter 93 9063442 = 1 ∧ iter 250 81570977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9063442 ↔ P 81570977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9063442 ≠ iter k 81570977 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1966: u = 11 + 1966*16 = 31467, B = 18125074, arrivals 167/167. -/
theorem cell3_arrivals :
    iter 167 18125074 = 1 ∧ iter 167 163125665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18125074 ↔ P 163125665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 61, value 393275. -/
theorem cell3_meet : iter 61 18125074 = iter 61 163125665 := by
  decide +kernel
/-- Cell 4 at j = 1966: u = 19 + 1966*32 = 62931, B = 36248338, arrivals 68/141. -/
theorem cell4_arrivals :
    iter 68 36248338 = 1 ∧ iter 141 326235041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36248338 ↔ P 326235041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 36248338 ≠ iter k 326235041 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1966: u = 3 + 1966*64 = 125827, B = 72476434, arrivals 142/142. -/
theorem cell5_arrivals :
    iter 142 72476434 = 1 ∧ iter 142 652287905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72476434 ↔ P 652287905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 67, value 8201. -/
theorem cell5_meet : iter 67 72476434 = iter 67 652287905 := by
  decide +kernel
/-- Cell 6 at j = 1966: u = 99 + 1966*128 = 251747, B = 145006354, arrivals 151/132. -/
theorem cell6_arrivals :
    iter 151 145006354 = 1 ∧ iter 132 1305057185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145006354 ↔ P 1305057185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 145006354 ≠ iter k 1305057185 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1966: u = 35 + 1966*256 = 503331, B = 289918738, arrivals 125/125. -/
theorem cell7_arrivals :
    iter 125 289918738 = 1 ∧ iter 125 2609268641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 289918738 ↔ P 2609268641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 24, value 3061190. -/
theorem cell7_meet : iter 24 289918738 = iter 24 2609268641 := by
  decide +kernel
/-- Cell 8 at j = 1966: u = 419 + 1966*512 = 1007011, B = 580038418, arrivals 145/145. -/
theorem cell8_arrivals :
    iter 145 580038418 = 1 ∧ iter 145 5220345761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 580038418 ↔ P 5220345761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 65328005. -/
theorem cell8_meet : iter 19 580038418 = iter 19 5220345761 := by
  decide +kernel
/-- Cell 9 at j = 1966: u = 675 + 1966*1024 = 2013859, B = 1159982866, arrivals 146/135. -/
theorem cell9_arrivals :
    iter 146 1159982866 = 1 ∧ iter 135 10439845793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1159982866 ↔ P 10439845793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1159982866 ≠ iter k 10439845793 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1966: u = 163 + 1966*2048 = 4026531, B = 2319281938, arrivals 101/174. -/
theorem cell10_arrivals :
    iter 101 2319281938 = 1 ∧ iter 174 20873537441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2319281938 ↔ P 20873537441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2319281938 ≠ iter k 20873537441 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1966: u = 1187 + 1966*4096 = 8053923, B = 4639059730, arrivals 110/175. -/
theorem cell11_arrivals :
    iter 110 4639059730 = 1 ∧ iter 175 41751537569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4639059730 ↔ P 41751537569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4639059730 ≠ iter k 41751537569 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1966: u = 7331 + 1966*8192 = 16112803, B = 9280974610, arrivals 157/157. -/
theorem cell12_arrivals :
    iter 157 9280974610 = 1 ∧ iter 157 83528771489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9280974610 ↔ P 83528771489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 58, value 2209889. -/
theorem cell12_meet : iter 58 9280974610 = iter 58 83528771489 := by
  decide +kernel
/-- Cell 13 at j = 1966: u = 3235 + 1966*16384 = 32214179, B = 18555367186, arrivals 177/150. -/
theorem cell13_arrivals :
    iter 177 18555367186 = 1 ∧ iter 150 166998304673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18555367186 ↔ P 166998304673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 18555367186 ≠ iter k 166998304673 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1966: u = 11427 + 1966*32768 = 64433315, B = 37113589522, arrivals 151/224. -/
theorem cell14_arrivals :
    iter 151 37113589522 = 1 ∧ iter 224 334022305697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37113589522 ↔ P 334022305697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 37113589522 ≠ iter k 334022305697 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1966: u = 27811 + 1966*131072 = 257715363, B = 148444049170, arrivals 180/180. -/
theorem cell16_arrivals :
    iter 180 148444049170 = 1 ∧ iter 180 1335996442529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 148444049170 ↔ P 1335996442529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 134, value 5690. -/
theorem cell16_meet : iter 134 148444049170 = iter 134 1335996442529 := by
  decide +kernel
/-- Cell 17 at j = 1966: u = 224419 + 1966*262144 = 515599523, B = 296985325330, arrivals 135/265. -/
theorem cell17_arrivals :
    iter 135 296985325330 = 1 ∧ iter 265 2672867927969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 296985325330 ↔ P 2672867927969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 264, value 2. -/
theorem cell17_meet : iter 264 296985325330 = iter 264 2672867927969 := by
  decide +kernel
/-- Cell 18 at j = 1966: u = 93347 + 1966*524288 = 1030843555, B = 593765887762, arrivals 201/182. -/
theorem cell18_arrivals :
    iter 201 593765887762 = 1 ∧ iter 182 5343892989857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 593765887762 ↔ P 5343892989857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 593765887762 ≠ iter k 5343892989857 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1966: u = 409824419 + 1966*452984832 = 890978004131, B = 513203330379538, arrivals 206/206. -/
theorem cell28_arrivals :
    iter 206 513203330379538 = 1 ∧ iter 206 4618829973415841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513203330379538 ↔ P 4618829973415841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 101717283026. -/
theorem cell28_meet : iter 44 513203330379538 = iter 44 4618829973415841 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 1966: [1, 2, 4, 6, 9, 10, 11, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4530322 ≠ iter k 40772897 ∧
    iter k 9063442 ≠ iter k 81570977 ∧
    iter k 36248338 ≠ iter k 326235041 ∧
    iter k 145006354 ≠ iter k 1305057185 ∧
    iter k 1159982866 ≠ iter k 10439845793 ∧
    iter k 2319281938 ≠ iter k 20873537441 ∧
    iter k 4639059730 ≠ iter k 41751537569 ∧
    iter k 18555367186 ≠ iter k 166998304673 ∧
    iter k 37113589522 ≠ iter k 334022305697 ∧
    iter k 593765887762 ≠ iter k 5343892989857 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1966
