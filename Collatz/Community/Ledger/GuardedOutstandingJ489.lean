set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 489.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 489, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 489 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 489.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ489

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










/-- Cell 0 at j = 489: u = 0 + 489*2 = 978, B = 563410, arrivals 162/62. -/
theorem cell0_arrivals :
    iter 162 563410 = 1 ∧ iter 62 5070689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 563410 ↔ P 5070689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 161, value 2. -/
theorem cell0_meet : iter 161 563410 = iter 161 5070689 := by
  decide +kernel
/-- Cell 1 at j = 489: u = 1 + 489*4 = 1957, B = 1127314, arrivals 60/182. -/
theorem cell1_arrivals :
    iter 60 1127314 = 1 ∧ iter 182 10145825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1127314 ↔ P 10145825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 181, value 2. -/
theorem cell1_meet : iter 181 1127314 = iter 181 10145825 := by
  decide +kernel
/-- Cell 2 at j = 489: u = 7 + 489*8 = 3919, B = 2257426, arrivals 75/202. -/
theorem cell2_arrivals :
    iter 75 2257426 = 1 ∧ iter 202 20316833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2257426 ↔ P 20316833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2257426 ≠ iter k 20316833 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 489: u = 11 + 489*16 = 7835, B = 4513042, arrivals 108/108. -/
theorem cell3_arrivals :
    iter 108 4513042 = 1 ∧ iter 108 40617377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4513042 ↔ P 40617377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 23, value 285914. -/
theorem cell3_meet : iter 23 4513042 = iter 23 40617377 := by
  decide +kernel
/-- Cell 4 at j = 489: u = 19 + 489*32 = 15667, B = 9024274, arrivals 109/93. -/
theorem cell4_arrivals :
    iter 109 9024274 = 1 ∧ iter 93 81218465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9024274 ↔ P 81218465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 108, value 2. -/
theorem cell4_meet : iter 108 9024274 = iter 108 81218465 := by
  decide +kernel
/-- Cell 5 at j = 489: u = 3 + 489*64 = 31299, B = 18028306, arrivals 167/94. -/
theorem cell5_arrivals :
    iter 167 18028306 = 1 ∧ iter 94 162254753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18028306 ↔ P 162254753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 18028306 ≠ iter k 162254753 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 489: u = 99 + 489*128 = 62691, B = 36110098, arrivals 122/122. -/
theorem cell6_arrivals :
    iter 122 36110098 = 1 ∧ iter 122 324990881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36110098 ↔ P 324990881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 13726037. -/
theorem cell6_meet : iter 22 36110098 = iter 22 324990881 := by
  decide +kernel
/-- Cell 7 at j = 489: u = 35 + 489*256 = 125219, B = 72126226, arrivals 131/131. -/
theorem cell7_arrivals :
    iter 131 72126226 = 1 ∧ iter 131 649136033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72126226 ↔ P 649136033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 10831151. -/
theorem cell7_meet : iter 17 72126226 = iter 17 649136033 := by
  decide +kernel
/-- Cell 8 at j = 489: u = 419 + 489*512 = 250787, B = 144453394, arrivals 97/97. -/
theorem cell8_arrivals :
    iter 97 144453394 = 1 ∧ iter 97 1300080545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 144453394 ↔ P 1300080545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 8134679. -/
theorem cell8_meet : iter 20 144453394 = iter 20 1300080545 := by
  decide +kernel
/-- Cell 9 at j = 489: u = 675 + 489*1024 = 501411, B = 288812818, arrivals 114/114. -/
theorem cell9_arrivals :
    iter 114 288812818 = 1 ∧ iter 114 2599315361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 288812818 ↔ P 2599315361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 8132033. -/
theorem cell9_meet : iter 21 288812818 = iter 21 2599315361 := by
  decide +kernel
/-- Cell 10 at j = 489: u = 163 + 489*2048 = 1001635, B = 576941842, arrivals 137/83. -/
theorem cell10_arrivals :
    iter 137 576941842 = 1 ∧ iter 83 5192476577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 576941842 ↔ P 5192476577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 136, value 2. -/
theorem cell10_meet : iter 136 576941842 = iter 136 5192476577 := by
  decide +kernel
/-- Cell 11 at j = 489: u = 1187 + 489*4096 = 2004131, B = 1154379538, arrivals 116/116. -/
theorem cell11_arrivals :
    iter 116 1154379538 = 1 ∧ iter 116 10389415841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1154379538 ↔ P 10389415841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 10284338. -/
theorem cell11_meet : iter 29 1154379538 = iter 29 10389415841 := by
  decide +kernel
/-- Cell 12 at j = 489: u = 7331 + 489*8192 = 4013219, B = 2311614226, arrivals 212/212. -/
theorem cell12_arrivals :
    iter 212 2311614226 = 1 ∧ iter 212 20804528033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2311614226 ↔ P 20804528033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 55, value 4403342. -/
theorem cell12_meet : iter 55 2311614226 = iter 55 20804528033 := by
  decide +kernel
/-- Cell 13 at j = 489: u = 3235 + 489*16384 = 8015011, B = 4616646418, arrivals 102/183. -/
theorem cell13_arrivals :
    iter 102 4616646418 = 1 ∧ iter 183 41549817761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4616646418 ↔ P 41549817761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4616646418 ≠ iter k 41549817761 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 489: u = 11427 + 489*32768 = 16034979, B = 9236147986, arrivals 157/176. -/
theorem cell14_arrivals :
    iter 157 9236147986 = 1 ∧ iter 176 83125331873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9236147986 ↔ P 83125331873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 9236147986 ≠ iter k 83125331873 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 489: u = 27811 + 489*131072 = 64122019, B = 36934283026, arrivals 205/281. -/
theorem cell16_arrivals :
    iter 205 36934283026 = 1 ∧ iter 281 332408547233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36934283026 ↔ P 332408547233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 280, value 2. -/
theorem cell16_meet : iter 280 36934283026 = iter 280 332408547233 := by
  decide +kernel
/-- Cell 17 at j = 489: u = 224419 + 489*262144 = 128412835, B = 73965793042, arrivals 90/171. -/
theorem cell17_arrivals :
    iter 90 73965793042 = 1 ∧ iter 171 665692137377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 73965793042 ↔ P 665692137377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 73965793042 ≠ iter k 665692137377 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 489: u = 93347 + 489*524288 = 256470179, B = 147726823186, arrivals 91/199. -/
theorem cell18_arrivals :
    iter 91 147726823186 = 1 ∧ iter 199 1329541408673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 147726823186 ↔ P 1329541408673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 198, value 2. -/
theorem cell18_meet : iter 198 147726823186 = iter 198 1329541408673 := by
  decide +kernel
/-- Cell 28 at j = 489: u = 409824419 + 489*452984832 = 221919407267, B = 127825578585874, arrivals 177/177. -/
theorem cell28_arrivals :
    iter 177 127825578585874 = 1 ∧ iter 177 1150430207272865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127825578585874 ↔ P 1150430207272865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 49, value 7125503924. -/
theorem cell28_meet : iter 49 127825578585874 = iter 49 1150430207272865 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 489: [2, 5, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2257426 ≠ iter k 20316833 ∧
    iter k 18028306 ≠ iter k 162254753 ∧
    iter k 4616646418 ≠ iter k 41549817761 ∧
    iter k 9236147986 ≠ iter k 83125331873 ∧
    iter k 73965793042 ≠ iter k 665692137377 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ489
