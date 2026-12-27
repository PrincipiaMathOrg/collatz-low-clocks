set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3001.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3001, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3001 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3001.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3001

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










/-- Cell 0 at j = 3001: u = 0 + 3001*2 = 6002, B = 3457234, arrivals 125/152. -/
theorem cell0_arrivals :
    iter 125 3457234 = 1 ∧ iter 152 31115105 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3457234 ↔ P 31115105 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3457234 ≠ iter k 31115105 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3001: u = 1 + 3001*4 = 12005, B = 6914962, arrivals 72/164. -/
theorem cell1_arrivals :
    iter 72 6914962 = 1 ∧ iter 164 62234657 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6914962 ↔ P 62234657 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 163, value 2. -/
theorem cell1_meet : iter 163 6914962 = iter 163 62234657 := by
  decide +kernel
/-- Cell 2 at j = 3001: u = 7 + 3001*8 = 24015, B = 13832722, arrivals 127/173. -/
theorem cell2_arrivals :
    iter 127 13832722 = 1 ∧ iter 173 124494497 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13832722 ↔ P 124494497 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 172, value 2. -/
theorem cell2_meet : iter 172 13832722 = iter 172 124494497 := by
  decide +kernel
/-- Cell 3 at j = 3001: u = 11 + 3001*16 = 48027, B = 27663634, arrivals 120/166. -/
theorem cell3_arrivals :
    iter 120 27663634 = 1 ∧ iter 166 248972705 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27663634 ↔ P 248972705 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 165, value 2. -/
theorem cell3_meet : iter 165 27663634 = iter 165 248972705 := by
  decide +kernel
/-- Cell 4 at j = 3001: u = 19 + 3001*32 = 96051, B = 55325458, arrivals 110/110. -/
theorem cell4_arrivals :
    iter 110 55325458 = 1 ∧ iter 110 497929121 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55325458 ↔ P 497929121 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 55, value 11711. -/
theorem cell4_meet : iter 55 55325458 = iter 55 497929121 := by
  decide +kernel
/-- Cell 5 at j = 3001: u = 3 + 3001*64 = 192067, B = 110630674, arrivals 125/125. -/
theorem cell5_arrivals :
    iter 125 110630674 = 1 ∧ iter 125 995676065 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 110630674 ↔ P 995676065 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 25, value 15769694. -/
theorem cell5_meet : iter 25 110630674 = iter 25 995676065 := by
  decide +kernel
/-- Cell 6 at j = 3001: u = 99 + 3001*128 = 384227, B = 221314834, arrivals 123/123. -/
theorem cell6_arrivals :
    iter 123 221314834 = 1 ∧ iter 123 1991833505 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 221314834 ↔ P 1991833505 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 19, value 24926033. -/
theorem cell6_meet : iter 19 221314834 = iter 19 1991833505 := by
  decide +kernel
/-- Cell 7 at j = 3001: u = 35 + 3001*256 = 768291, B = 442535698, arrivals 170/170. -/
theorem cell7_arrivals :
    iter 170 442535698 = 1 ∧ iter 170 3982821281 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 442535698 ↔ P 3982821281 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 66455309. -/
theorem cell7_meet : iter 17 442535698 = iter 17 3982821281 := by
  decide +kernel
/-- Cell 8 at j = 3001: u = 419 + 3001*512 = 1536931, B = 885272338, arrivals 198/144. -/
theorem cell8_arrivals :
    iter 198 885272338 = 1 ∧ iter 144 7967451041 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 885272338 ↔ P 7967451041 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 197, value 2. -/
theorem cell8_meet : iter 197 885272338 = iter 197 7967451041 := by
  decide +kernel
/-- Cell 9 at j = 3001: u = 675 + 3001*1024 = 3073699, B = 1770450706, arrivals 172/172. -/
theorem cell9_arrivals :
    iter 172 1770450706 = 1 ∧ iter 172 15934056353 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1770450706 ↔ P 15934056353 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 77, value 5276. -/
theorem cell9_meet : iter 77 1770450706 = iter 77 15934056353 := by
  decide +kernel
/-- Cell 10 at j = 3001: u = 163 + 3001*2048 = 6146211, B = 3540217618, arrivals 192/130. -/
theorem cell10_arrivals :
    iter 192 3540217618 = 1 ∧ iter 130 31861958561 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3540217618 ↔ P 31861958561 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 191, value 2. -/
theorem cell10_meet : iter 191 3540217618 = iter 191 31861958561 := by
  decide +kernel
/-- Cell 11 at j = 3001: u = 1187 + 3001*4096 = 12293283, B = 7080931090, arrivals 182/136. -/
theorem cell11_arrivals :
    iter 182 7080931090 = 1 ∧ iter 136 63728379809 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7080931090 ↔ P 63728379809 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 181, value 2. -/
theorem cell11_meet : iter 181 7080931090 = iter 181 63728379809 := by
  decide +kernel
/-- Cell 12 at j = 3001: u = 7331 + 3001*8192 = 24591523, B = 14164717330, arrivals 132/194. -/
theorem cell12_arrivals :
    iter 132 14164717330 = 1 ∧ iter 194 127482455969 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14164717330 ↔ P 127482455969 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 193, value 2. -/
theorem cell12_meet : iter 193 14164717330 = iter 193 127482455969 := by
  decide +kernel
/-- Cell 13 at j = 3001: u = 3235 + 3001*16384 = 49171619, B = 28322852626, arrivals 203/168. -/
theorem cell13_arrivals :
    iter 203 28322852626 = 1 ∧ iter 168 254905673633 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28322852626 ↔ P 254905673633 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 28322852626 ≠ iter k 254905673633 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3001: u = 11427 + 3001*32768 = 98348195, B = 56648560402, arrivals 134/242. -/
theorem cell14_arrivals :
    iter 134 56648560402 = 1 ∧ iter 242 509837043617 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56648560402 ↔ P 509837043617 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 241, value 2. -/
theorem cell14_meet : iter 241 56648560402 = iter 241 509837043617 := by
  decide +kernel
/-- Cell 16 at j = 3001: u = 27811 + 3001*131072 = 393374883, B = 226583932690, arrivals 136/136. -/
theorem cell16_arrivals :
    iter 136 226583932690 = 1 ∧ iter 136 2039255394209 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 226583932690 ↔ P 2039255394209 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 34, value 567739793. -/
theorem cell16_meet : iter 34 226583932690 = iter 34 2039255394209 := by
  decide +kernel
/-- Cell 17 at j = 3001: u = 224419 + 3001*262144 = 786918563, B = 453265092370, arrivals 199/221. -/
theorem cell17_arrivals :
    iter 199 453265092370 = 1 ∧ iter 221 4079385831329 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453265092370 ↔ P 4079385831329 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 220, value 2. -/
theorem cell17_meet : iter 220 453265092370 = iter 220 4079385831329 := by
  decide +kernel
/-- Cell 18 at j = 3001: u = 93347 + 3001*524288 = 1573481635, B = 906325421842, arrivals 154/154. -/
theorem cell18_arrivals :
    iter 154 906325421842 = 1 ∧ iter 154 8156928796577 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 906325421842 ↔ P 8156928796577 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 148, value 20. -/
theorem cell18_meet : iter 148 906325421842 = iter 148 8156928796577 := by
  decide +kernel
/-- Cell 28 at j = 3001: u = 409824419 + 3001*452984832 = 1359817305251, B = 783254767824658, arrivals 213/213. -/
theorem cell28_arrivals :
    iter 213 783254767824658 = 1 ∧ iter 213 7049292910421921 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 783254767824658 ↔ P 7049292910421921 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 171, value 3134. -/
theorem cell28_meet : iter 171 783254767824658 = iter 171 7049292910421921 := by
  decide +kernel
/-- The 2 opposite-parity cells at j = 3001: [0, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3457234 ≠ iter k 31115105 ∧
    iter k 28322852626 ≠ iter k 254905673633 :=
  ⟨cell0_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ3001
