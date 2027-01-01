set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4161.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4161, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4161 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4161.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4161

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










/-- Cell 0 at j = 4161: u = 0 + 4161*2 = 8322, B = 4793554, arrivals 65/154. -/
theorem cell0_arrivals :
    iter 65 4793554 = 1 ∧ iter 154 43141985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4793554 ↔ P 43141985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4793554 ≠ iter k 43141985 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 4161: u = 1 + 4161*4 = 16645, B = 9587602, arrivals 66/155. -/
theorem cell1_arrivals :
    iter 66 9587602 = 1 ∧ iter 155 86288417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9587602 ↔ P 86288417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 9587602 ≠ iter k 86288417 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 4161: u = 7 + 4161*8 = 33295, B = 19178002, arrivals 99/99. -/
theorem cell2_arrivals :
    iter 99 19178002 = 1 ∧ iter 99 172602017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19178002 ↔ P 172602017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 51, value 64946. -/
theorem cell2_meet : iter 51 19178002 = iter 51 172602017 := by
  decide +kernel
/-- Cell 3 at j = 4161: u = 11 + 4161*16 = 66587, B = 38354194, arrivals 149/149. -/
theorem cell3_arrivals :
    iter 149 38354194 = 1 ∧ iter 149 345187745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38354194 ↔ P 345187745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 28, value 6150539. -/
theorem cell3_meet : iter 28 38354194 = iter 28 345187745 := by
  decide +kernel
/-- Cell 4 at j = 4161: u = 19 + 4161*32 = 133171, B = 76706578, arrivals 69/69. -/
theorem cell4_arrivals :
    iter 69 76706578 = 1 ∧ iter 69 690359201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76706578 ↔ P 690359201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 26, value 5467016. -/
theorem cell4_meet : iter 26 76706578 = iter 26 690359201 := by
  decide +kernel
/-- Cell 5 at j = 4161: u = 3 + 4161*64 = 266307, B = 153392914, arrivals 102/70. -/
theorem cell5_arrivals :
    iter 102 153392914 = 1 ∧ iter 70 1380536225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153392914 ↔ P 1380536225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 101, value 2. -/
theorem cell5_meet : iter 101 153392914 = iter 101 1380536225 := by
  decide +kernel
/-- Cell 6 at j = 4161: u = 99 + 4161*128 = 532707, B = 306839314, arrivals 244/244. -/
theorem cell6_arrivals :
    iter 244 306839314 = 1 ∧ iter 244 2761553825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 306839314 ↔ P 2761553825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 178, value 47. -/
theorem cell6_meet : iter 178 306839314 = iter 178 2761553825 := by
  decide +kernel
/-- Cell 7 at j = 4161: u = 35 + 4161*256 = 1065251, B = 613584658, arrivals 72/72. -/
theorem cell7_arrivals :
    iter 72 613584658 = 1 ∧ iter 72 5522261921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613584658 ↔ P 5522261921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 92141624. -/
theorem cell7_meet : iter 17 613584658 = iter 17 5522261921 := by
  decide +kernel
/-- Cell 8 at j = 4161: u = 419 + 4161*512 = 2130851, B = 1227370258, arrivals 200/200. -/
theorem cell8_arrivals :
    iter 200 1227370258 = 1 ∧ iter 200 11046332321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1227370258 ↔ P 11046332321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 23, value 233271677. -/
theorem cell8_meet : iter 23 1227370258 = iter 23 11046332321 := by
  decide +kernel
/-- Cell 9 at j = 4161: u = 675 + 4161*1024 = 4261539, B = 2454646546, arrivals 155/201. -/
theorem cell9_arrivals :
    iter 155 2454646546 = 1 ∧ iter 201 22091818913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2454646546 ↔ P 22091818913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 200, value 2. -/
theorem cell9_meet : iter 200 2454646546 = iter 200 22091818913 := by
  decide +kernel
/-- Cell 10 at j = 4161: u = 163 + 4161*2048 = 8521891, B = 4908609298, arrivals 159/164. -/
theorem cell10_arrivals :
    iter 159 4908609298 = 1 ∧ iter 164 44177483681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4908609298 ↔ P 44177483681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4908609298 ≠ iter k 44177483681 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4161: u = 1187 + 4161*4096 = 17044643, B = 9817714450, arrivals 249/249. -/
theorem cell11_arrivals :
    iter 249 9817714450 = 1 ∧ iter 249 88359430049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9817714450 ↔ P 88359430049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 38, value 13837358. -/
theorem cell11_meet : iter 38 9817714450 = iter 38 88359430049 := by
  decide +kernel
/-- Cell 12 at j = 4161: u = 7331 + 4161*8192 = 34094243, B = 19638284050, arrivals 109/161. -/
theorem cell12_arrivals :
    iter 109 19638284050 = 1 ∧ iter 161 176744556449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19638284050 ↔ P 176744556449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 160, value 2. -/
theorem cell12_meet : iter 160 19638284050 = iter 160 176744556449 := by
  decide +kernel
/-- Cell 13 at j = 4161: u = 3235 + 4161*16384 = 68177059, B = 39269986066, arrivals 335/162. -/
theorem cell13_arrivals :
    iter 335 39269986066 = 1 ∧ iter 162 353429874593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39269986066 ↔ P 353429874593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 39269986066 ≠ iter k 353429874593 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 4161: u = 11427 + 4161*32768 = 136359075, B = 78542827282, arrivals 163/163. -/
theorem cell14_arrivals :
    iter 163 78542827282 = 1 ∧ iter 163 706885445537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 78542827282 ↔ P 706885445537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 76, value 12637964. -/
theorem cell14_meet : iter 76 78542827282 = iter 76 706885445537 := by
  decide +kernel
/-- Cell 16 at j = 4161: u = 27811 + 4161*131072 = 545418403, B = 314161000210, arrivals 170/170. -/
theorem cell16_arrivals :
    iter 170 314161000210 = 1 ∧ iter 170 2827449001889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 314161000210 ↔ P 2827449001889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 59, value 1385273. -/
theorem cell16_meet : iter 59 314161000210 = iter 59 2827449001889 := by
  decide +kernel
/-- Cell 17 at j = 4161: u = 224419 + 4161*262144 = 1091005603, B = 628419227410, arrivals 163/166. -/
theorem cell17_arrivals :
    iter 163 628419227410 = 1 ∧ iter 166 5655773046689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 628419227410 ↔ P 5655773046689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 628419227410 ≠ iter k 5655773046689 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4161: u = 93347 + 4161*524288 = 2181655715, B = 1256633691922, arrivals 251/256. -/
theorem cell18_arrivals :
    iter 251 1256633691922 = 1 ∧ iter 256 11309703227297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1256633691922 ↔ P 11309703227297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1256633691922 ≠ iter k 11309703227297 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 4161: u = 409824419 + 4161*452984832 = 1885279710371, B = 1085921113173778, arrivals 188/188. -/
theorem cell28_arrivals :
    iter 188 1085921113173778 = 1 ∧ iter 188 9773290018564001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1085921113173778 ↔ P 9773290018564001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 41, value 63771962942. -/
theorem cell28_meet : iter 41 1085921113173778 = iter 41 9773290018564001 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 4161: [0, 1, 10, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4793554 ≠ iter k 43141985 ∧
    iter k 9587602 ≠ iter k 86288417 ∧
    iter k 4908609298 ≠ iter k 44177483681 ∧
    iter k 39269986066 ≠ iter k 353429874593 ∧
    iter k 628419227410 ≠ iter k 5655773046689 ∧
    iter k 1256633691922 ≠ iter k 11309703227297 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell10_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ4161
