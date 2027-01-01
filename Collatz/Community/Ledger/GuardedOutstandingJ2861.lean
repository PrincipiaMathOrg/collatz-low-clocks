set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2861.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2861, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2861 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2861.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2861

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










/-- Cell 0 at j = 2861: u = 0 + 2861*2 = 5722, B = 3295954, arrivals 79/136. -/
theorem cell0_arrivals :
    iter 79 3295954 = 1 ∧ iter 136 29663585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3295954 ↔ P 29663585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3295954 ≠ iter k 29663585 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2861: u = 1 + 2861*4 = 11445, B = 6592402, arrivals 80/145. -/
theorem cell1_arrivals :
    iter 80 6592402 = 1 ∧ iter 145 59331617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6592402 ↔ P 59331617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6592402 ≠ iter k 59331617 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2861: u = 7 + 2861*8 = 22895, B = 13187602, arrivals 81/127. -/
theorem cell2_arrivals :
    iter 81 13187602 = 1 ∧ iter 127 118688417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13187602 ↔ P 118688417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 13187602 = iter 126 118688417 := by
  decide +kernel
/-- Cell 3 at j = 2861: u = 11 + 2861*16 = 45787, B = 26373394, arrivals 196/196. -/
theorem cell3_arrivals :
    iter 196 26373394 = 1 ∧ iter 196 237360545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26373394 ↔ P 237360545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 95, value 348425. -/
theorem cell3_meet : iter 95 26373394 = iter 95 237360545 := by
  decide +kernel
/-- Cell 4 at j = 2861: u = 19 + 2861*32 = 91571, B = 52744978, arrivals 83/140. -/
theorem cell4_arrivals :
    iter 83 52744978 = 1 ∧ iter 140 474704801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52744978 ↔ P 474704801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 52744978 ≠ iter k 474704801 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2861: u = 3 + 2861*64 = 183107, B = 105469714, arrivals 149/149. -/
theorem cell5_arrivals :
    iter 149 105469714 = 1 ∧ iter 149 949227425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105469714 ↔ P 949227425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 82, value 2387. -/
theorem cell5_meet : iter 82 105469714 = iter 82 949227425 := by
  decide +kernel
/-- Cell 6 at j = 2861: u = 99 + 2861*128 = 366307, B = 210992914, arrivals 234/180. -/
theorem cell6_arrivals :
    iter 234 210992914 = 1 ∧ iter 180 1898936225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210992914 ↔ P 1898936225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 233, value 2. -/
theorem cell6_meet : iter 233 210992914 = iter 233 1898936225 := by
  decide +kernel
/-- Cell 7 at j = 2861: u = 35 + 2861*256 = 732451, B = 421891858, arrivals 227/70. -/
theorem cell7_arrivals :
    iter 227 421891858 = 1 ∧ iter 70 3797026721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421891858 ↔ P 3797026721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 421891858 ≠ iter k 3797026721 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2861: u = 419 + 2861*512 = 1465251, B = 843984658, arrivals 163/171. -/
theorem cell8_arrivals :
    iter 163 843984658 = 1 ∧ iter 171 7595861921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 843984658 ↔ P 7595861921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 170, value 2. -/
theorem cell8_meet : iter 170 843984658 = iter 170 7595861921 := by
  decide +kernel
/-- Cell 9 at j = 2861: u = 675 + 2861*1024 = 2930339, B = 1687875346, arrivals 172/210. -/
theorem cell9_arrivals :
    iter 172 1687875346 = 1 ∧ iter 210 15190878113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1687875346 ↔ P 15190878113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 209, value 2. -/
theorem cell9_meet : iter 209 1687875346 = iter 209 15190878113 := by
  decide +kernel
/-- Cell 10 at j = 2861: u = 163 + 2861*2048 = 5859491, B = 3375066898, arrivals 146/295. -/
theorem cell10_arrivals :
    iter 146 3375066898 = 1 ∧ iter 295 30375602081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3375066898 ↔ P 30375602081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3375066898 ≠ iter k 30375602081 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2861: u = 1187 + 2861*4096 = 11719843, B = 6750629650, arrivals 193/155. -/
theorem cell11_arrivals :
    iter 193 6750629650 = 1 ∧ iter 155 60755666849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6750629650 ↔ P 60755666849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 192, value 2. -/
theorem cell11_meet : iter 192 6750629650 = iter 192 60755666849 := by
  decide +kernel
/-- Cell 12 at j = 2861: u = 7331 + 2861*8192 = 23444643, B = 13504114450, arrivals 91/205. -/
theorem cell12_arrivals :
    iter 91 13504114450 = 1 ∧ iter 205 121537030049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13504114450 ↔ P 121537030049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 204, value 2. -/
theorem cell12_meet : iter 204 13504114450 = iter 204 121537030049 := by
  decide +kernel
/-- Cell 13 at j = 2861: u = 3235 + 2861*16384 = 46877859, B = 27001646866, arrivals 233/233. -/
theorem cell13_arrivals :
    iter 233 27001646866 = 1 ∧ iter 233 243014821793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27001646866 ↔ P 243014821793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 89, value 3479699. -/
theorem cell13_meet : iter 89 27001646866 = iter 89 243014821793 := by
  decide +kernel
/-- Cell 14 at j = 2861: u = 11427 + 2861*32768 = 93760675, B = 54006148882, arrivals 234/196. -/
theorem cell14_arrivals :
    iter 234 54006148882 = 1 ∧ iter 196 486055339937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54006148882 ↔ P 486055339937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 233, value 2. -/
theorem cell14_meet : iter 233 54006148882 = iter 233 486055339937 := by
  decide +kernel
/-- Cell 16 at j = 2861: u = 27811 + 2861*131072 = 375024803, B = 216014286610, arrivals 114/114. -/
theorem cell16_arrivals :
    iter 114 216014286610 = 1 ∧ iter 114 1944128579489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216014286610 ↔ P 1944128579489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 47, value 48165968. -/
theorem cell16_meet : iter 47 216014286610 = iter 47 1944128579489 := by
  decide +kernel
/-- Cell 17 at j = 2861: u = 224419 + 2861*262144 = 750218403, B = 432125800210, arrivals 96/172. -/
theorem cell17_arrivals :
    iter 96 432125800210 = 1 ∧ iter 172 3889132201889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432125800210 ↔ P 3889132201889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 171, value 2. -/
theorem cell17_meet : iter 171 432125800210 = iter 171 3889132201889 := by
  decide +kernel
/-- Cell 18 at j = 2861: u = 93347 + 2861*524288 = 1500081315, B = 864046837522, arrivals 162/154. -/
theorem cell18_arrivals :
    iter 162 864046837522 = 1 ∧ iter 154 7776421537697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 864046837522 ↔ P 7776421537697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 2. -/
theorem cell18_meet : iter 161 864046837522 = iter 161 7776421537697 := by
  decide +kernel
/-- Cell 28 at j = 2861: u = 409824419 + 2861*452984832 = 1296399428771, B = 746726070972178, arrivals 205/346. -/
theorem cell28_arrivals :
    iter 205 746726070972178 = 1 ∧ iter 346 6720534638749601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 746726070972178 ↔ P 6720534638749601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 746726070972178 ≠ iter k 6720534638749601 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 2861: [0, 1, 4, 7, 10, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3295954 ≠ iter k 29663585 ∧
    iter k 6592402 ≠ iter k 59331617 ∧
    iter k 52744978 ≠ iter k 474704801 ∧
    iter k 421891858 ≠ iter k 3797026721 ∧
    iter k 3375066898 ≠ iter k 30375602081 ∧
    iter k 746726070972178 ≠ iter k 6720534638749601 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell7_never_meet k, cell10_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2861
