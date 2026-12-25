set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2712.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2712, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2712 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2712.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2712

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










/-- Cell 0 at j = 2712: u = 0 + 2712*2 = 5424, B = 3124306, arrivals 136/136. -/
theorem cell0_arrivals :
    iter 136 3124306 = 1 ∧ iter 136 28118753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3124306 ↔ P 28118753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 63, value 152543. -/
theorem cell0_meet : iter 63 3124306 = iter 63 28118753 := by
  decide +kernel
/-- Cell 1 at j = 2712: u = 1 + 2712*4 = 10849, B = 6249106, arrivals 194/121. -/
theorem cell1_arrivals :
    iter 194 6249106 = 1 ∧ iter 121 56241953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6249106 ↔ P 56241953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6249106 ≠ iter k 56241953 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2712: u = 7 + 2712*8 = 21703, B = 12501010, arrivals 57/122. -/
theorem cell2_arrivals :
    iter 57 12501010 = 1 ∧ iter 122 112509089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12501010 ↔ P 112509089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12501010 ≠ iter k 112509089 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2712: u = 11 + 2712*16 = 43403, B = 25000210, arrivals 139/177. -/
theorem cell3_arrivals :
    iter 139 25000210 = 1 ∧ iter 177 225001889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25000210 ↔ P 225001889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 176, value 2. -/
theorem cell3_meet : iter 176 25000210 = iter 176 225001889 := by
  decide +kernel
/-- Cell 4 at j = 2712: u = 19 + 2712*32 = 86803, B = 49998610, arrivals 94/94. -/
theorem cell4_arrivals :
    iter 94 49998610 = 1 ∧ iter 94 449987489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49998610 ↔ P 449987489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 20, value 2815598. -/
theorem cell4_meet : iter 20 49998610 = iter 20 449987489 := by
  decide +kernel
/-- Cell 5 at j = 2712: u = 3 + 2712*64 = 173571, B = 99976978, arrivals 95/141. -/
theorem cell5_arrivals :
    iter 95 99976978 = 1 ∧ iter 141 899792801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99976978 ↔ P 899792801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 140, value 2. -/
theorem cell5_meet : iter 140 99976978 = iter 140 899792801 := by
  decide +kernel
/-- Cell 6 at j = 2712: u = 99 + 2712*128 = 347235, B = 200007442, arrivals 96/199. -/
theorem cell6_arrivals :
    iter 96 200007442 = 1 ∧ iter 199 1800066977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200007442 ↔ P 1800066977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 200007442 ≠ iter k 1800066977 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2712: u = 35 + 2712*256 = 694307, B = 399920914, arrivals 78/78. -/
theorem cell7_arrivals :
    iter 78 399920914 = 1 ∧ iter 78 3599288225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 399920914 ↔ P 3599288225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 40037249. -/
theorem cell7_meet : iter 16 399920914 = iter 16 3599288225 := by
  decide +kernel
/-- Cell 8 at j = 2712: u = 419 + 2712*512 = 1388963, B = 800042770, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 800042770 = 1 ∧ iter 128 7200384929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 800042770 ↔ P 7200384929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 60070961. -/
theorem cell8_meet : iter 18 800042770 = iter 18 7200384929 := by
  decide +kernel
/-- Cell 9 at j = 2712: u = 675 + 2712*1024 = 2777763, B = 1599991570, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 1599991570 = 1 ∧ iter 129 14399924129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1599991570 ↔ P 14399924129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 27, value 57017135. -/
theorem cell9_meet : iter 27 1599991570 = iter 27 14399924129 := by
  decide +kernel
/-- Cell 10 at j = 2712: u = 163 + 2712*2048 = 5554339, B = 3199299346, arrivals 100/241. -/
theorem cell10_arrivals :
    iter 100 3199299346 = 1 ∧ iter 241 28793694113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3199299346 ↔ P 28793694113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3199299346 ≠ iter k 28793694113 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2712: u = 1187 + 2712*4096 = 11109539, B = 6399094546, arrivals 147/147. -/
theorem cell11_arrivals :
    iter 147 6399094546 = 1 ∧ iter 147 57591850913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6399094546 ↔ P 57591850913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 10689257. -/
theorem cell11_meet : iter 33 6399094546 = iter 33 57591850913 := by
  decide +kernel
/-- Cell 12 at j = 2712: u = 7331 + 2712*8192 = 22224035, B = 12801044242, arrivals 83/148. -/
theorem cell12_arrivals :
    iter 83 12801044242 = 1 ∧ iter 148 115209398177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12801044242 ↔ P 115209398177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12801044242 ≠ iter k 115209398177 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2712: u = 3235 + 2712*16384 = 44436643, B = 25595506450, arrivals 149/271. -/
theorem cell13_arrivals :
    iter 149 25595506450 = 1 ∧ iter 271 230359558049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25595506450 ↔ P 230359558049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 270, value 2. -/
theorem cell13_meet : iter 270 25595506450 = iter 270 230359558049 := by
  decide +kernel
/-- Cell 14 at j = 2712: u = 11427 + 2712*32768 = 88878243, B = 51193868050, arrivals 134/134. -/
theorem cell14_arrivals :
    iter 134 51193868050 = 1 ∧ iter 134 460744812449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51193868050 ↔ P 460744812449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 66, value 142850. -/
theorem cell14_meet : iter 66 51193868050 = iter 66 460744812449 := by
  decide +kernel
/-- Cell 16 at j = 2712: u = 27811 + 2712*131072 = 355495075, B = 204765163282, arrivals 106/274. -/
theorem cell16_arrivals :
    iter 106 204765163282 = 1 ∧ iter 274 1842886469537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 204765163282 ↔ P 1842886469537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 273, value 2. -/
theorem cell16_meet : iter 273 204765163282 = iter 273 1842886469537 := by
  decide +kernel
/-- Cell 17 at j = 2712: u = 224419 + 2712*262144 = 711158947, B = 409627553554, arrivals 210/294. -/
theorem cell17_arrivals :
    iter 210 409627553554 = 1 ∧ iter 294 3686647981985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 409627553554 ↔ P 3686647981985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 293, value 2. -/
theorem cell17_meet : iter 293 409627553554 = iter 293 3686647981985 := by
  decide +kernel
/-- Cell 18 at j = 2712: u = 93347 + 2712*524288 = 1421962403, B = 819050344210, arrivals 108/154. -/
theorem cell18_arrivals :
    iter 108 819050344210 = 1 ∧ iter 154 7371453097889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 819050344210 ↔ P 7371453097889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 153, value 2. -/
theorem cell18_meet : iter 153 819050344210 = iter 153 7371453097889 := by
  decide +kernel
/-- Cell 28 at j = 2712: u = 409824419 + 2712*452984832 = 1228904688803, B = 707849100750610, arrivals 216/216. -/
theorem cell28_arrivals :
    iter 216 707849100750610 = 1 ∧ iter 216 6370641906755489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 707849100750610 ↔ P 6370641906755489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 150, value 47. -/
theorem cell28_meet : iter 150 707849100750610 = iter 150 6370641906755489 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2712: [1, 2, 6, 10, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6249106 ≠ iter k 56241953 ∧
    iter k 12501010 ≠ iter k 112509089 ∧
    iter k 200007442 ≠ iter k 1800066977 ∧
    iter k 3199299346 ≠ iter k 28793694113 ∧
    iter k 12801044242 ≠ iter k 115209398177 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ2712
