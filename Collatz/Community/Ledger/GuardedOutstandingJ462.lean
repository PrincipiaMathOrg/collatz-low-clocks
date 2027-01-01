set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 462.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 462, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 462 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 462.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ462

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










/-- Cell 0 at j = 462: u = 0 + 462*2 = 924, B = 532306, arrivals 89/65. -/
theorem cell0_arrivals :
    iter 89 532306 = 1 ∧ iter 65 4790753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 532306 ↔ P 4790753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 88, value 2. -/
theorem cell0_meet : iter 88 532306 = iter 88 4790753 := by
  decide +kernel
/-- Cell 1 at j = 462: u = 1 + 462*4 = 1849, B = 1065106, arrivals 71/128. -/
theorem cell1_arrivals :
    iter 71 1065106 = 1 ∧ iter 128 9585953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1065106 ↔ P 9585953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1065106 ≠ iter k 9585953 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 462: u = 7 + 462*8 = 3703, B = 2133010, arrivals 151/110. -/
theorem cell2_arrivals :
    iter 151 2133010 = 1 ∧ iter 110 19197089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2133010 ↔ P 19197089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2133010 ≠ iter k 19197089 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 462: u = 11 + 462*16 = 7403, B = 4264210, arrivals 84/84. -/
theorem cell3_arrivals :
    iter 84 4264210 = 1 ∧ iter 84 38377889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4264210 ↔ P 38377889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 48, value 115526. -/
theorem cell3_meet : iter 48 4264210 = iter 48 38377889 := by
  decide +kernel
/-- Cell 4 at j = 462: u = 19 + 462*32 = 14803, B = 8526610, arrivals 85/85. -/
theorem cell4_arrivals :
    iter 85 8526610 = 1 ∧ iter 85 76739489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8526610 ↔ P 76739489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 59, value 9137. -/
theorem cell4_meet : iter 59 8526610 = iter 59 76739489 := by
  decide +kernel
/-- Cell 5 at j = 462: u = 3 + 462*64 = 29571, B = 17032978, arrivals 94/154. -/
theorem cell5_arrivals :
    iter 94 17032978 = 1 ∧ iter 154 153296801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17032978 ↔ P 153296801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 153, value 2. -/
theorem cell5_meet : iter 153 17032978 = iter 153 153296801 := by
  decide +kernel
/-- Cell 6 at j = 462: u = 99 + 462*128 = 59235, B = 34119442, arrivals 152/141. -/
theorem cell6_arrivals :
    iter 152 34119442 = 1 ∧ iter 141 307074977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34119442 ↔ P 307074977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 34119442 ≠ iter k 307074977 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 462: u = 35 + 462*256 = 118307, B = 68144914, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 68144914 = 1 ∧ iter 88 613304225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68144914 ↔ P 613304225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 28, value 134912. -/
theorem cell7_meet : iter 28 68144914 = iter 28 613304225 := by
  decide +kernel
/-- Cell 8 at j = 462: u = 419 + 462*512 = 236963, B = 136490770, arrivals 108/108. -/
theorem cell8_arrivals :
    iter 108 136490770 = 1 ∧ iter 108 1228416929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 136490770 ↔ P 1228416929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 15372551. -/
theorem cell8_meet : iter 19 136490770 = iter 19 1228416929 := by
  decide +kernel
/-- Cell 9 at j = 462: u = 675 + 462*1024 = 473763, B = 272887570, arrivals 90/90. -/
theorem cell9_arrivals :
    iter 90 272887570 = 1 ∧ iter 90 2455988129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 272887570 ↔ P 2455988129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 43, value 973559. -/
theorem cell9_meet : iter 43 272887570 = iter 43 2455988129 := by
  decide +kernel
/-- Cell 10 at j = 462: u = 163 + 462*2048 = 946339, B = 545091346, arrivals 99/159. -/
theorem cell10_arrivals :
    iter 99 545091346 = 1 ∧ iter 159 4905822113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 545091346 ↔ P 4905822113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 158, value 2. -/
theorem cell10_meet : iter 158 545091346 = iter 158 4905822113 := by
  decide +kernel
/-- Cell 11 at j = 462: u = 1187 + 462*4096 = 1893539, B = 1090678546, arrivals 138/203. -/
theorem cell11_arrivals :
    iter 138 1090678546 = 1 ∧ iter 203 9816106913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1090678546 ↔ P 9816106913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1090678546 ≠ iter k 9816106913 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 462: u = 7331 + 462*8192 = 3792035, B = 2184212242, arrivals 161/109. -/
theorem cell12_arrivals :
    iter 161 2184212242 = 1 ∧ iter 109 19657910177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2184212242 ↔ P 19657910177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 2184212242 = iter 160 19657910177 := by
  decide +kernel
/-- Cell 13 at j = 462: u = 3235 + 462*16384 = 7572643, B = 4361842450, arrivals 178/162. -/
theorem cell13_arrivals :
    iter 178 4361842450 = 1 ∧ iter 162 39256582049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4361842450 ↔ P 39256582049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 177, value 2. -/
theorem cell13_meet : iter 177 4361842450 = iter 177 39256582049 := by
  decide +kernel
/-- Cell 14 at j = 462: u = 11427 + 462*32768 = 15150243, B = 8726540050, arrivals 79/252. -/
theorem cell14_arrivals :
    iter 79 8726540050 = 1 ∧ iter 252 78538860449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8726540050 ↔ P 78538860449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 8726540050 ≠ iter k 78538860449 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 462: u = 27811 + 462*131072 = 60583075, B = 34895851282, arrivals 162/170. -/
theorem cell16_arrivals :
    iter 162 34895851282 = 1 ∧ iter 170 314062661537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34895851282 ↔ P 314062661537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 169, value 2. -/
theorem cell16_meet : iter 169 34895851282 = iter 169 314062661537 := by
  decide +kernel
/-- Cell 17 at j = 462: u = 224419 + 462*262144 = 121334947, B = 69888929554, arrivals 114/182. -/
theorem cell17_arrivals :
    iter 114 69888929554 = 1 ∧ iter 182 629000365985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69888929554 ↔ P 629000365985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 181, value 2. -/
theorem cell17_meet : iter 181 69888929554 = iter 181 629000365985 := by
  decide +kernel
/-- Cell 18 at j = 462: u = 93347 + 462*524288 = 242314403, B = 139573096210, arrivals 145/202. -/
theorem cell18_arrivals :
    iter 145 139573096210 = 1 ∧ iter 202 1256157865889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139573096210 ↔ P 1256157865889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 139573096210 ≠ iter k 1256157865889 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 462: u = 409824419 + 462*452984832 = 209688816803, B = 120780758478610, arrivals 261/261. -/
theorem cell28_arrivals :
    iter 261 120780758478610 = 1 ∧ iter 261 1087026826307489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 120780758478610 ↔ P 1087026826307489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 61, value 10784640152. -/
theorem cell28_meet : iter 61 120780758478610 = iter 61 1087026826307489 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 462: [1, 2, 6, 11, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1065106 ≠ iter k 9585953 ∧
    iter k 2133010 ≠ iter k 19197089 ∧
    iter k 34119442 ≠ iter k 307074977 ∧
    iter k 1090678546 ≠ iter k 9816106913 ∧
    iter k 8726540050 ≠ iter k 78538860449 ∧
    iter k 139573096210 ≠ iter k 1256157865889 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell11_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ462
