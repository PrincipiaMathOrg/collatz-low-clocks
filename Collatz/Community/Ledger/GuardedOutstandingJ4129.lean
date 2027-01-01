set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 4129.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 4129, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 4129 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 4129.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ4129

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










/-- Cell 0 at j = 4129: u = 0 + 4129*2 = 8258, B = 4756690, arrivals 116/192. -/
theorem cell0_arrivals :
    iter 116 4756690 = 1 ∧ iter 192 42810209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4756690 ↔ P 42810209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 191, value 2. -/
theorem cell0_meet : iter 191 4756690 = iter 191 42810209 := by
  decide +kernel
/-- Cell 1 at j = 4129: u = 1 + 4129*4 = 16517, B = 9513874, arrivals 109/277. -/
theorem cell1_arrivals :
    iter 109 9513874 = 1 ∧ iter 277 85624865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9513874 ↔ P 85624865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 276, value 2. -/
theorem cell1_meet : iter 276 9513874 = iter 276 85624865 := by
  decide +kernel
/-- Cell 2 at j = 4129: u = 7 + 4129*8 = 33039, B = 19030546, arrivals 72/194. -/
theorem cell2_arrivals :
    iter 72 19030546 = 1 ∧ iter 194 171274913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19030546 ↔ P 171274913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 193, value 2. -/
theorem cell2_meet : iter 193 19030546 = iter 193 171274913 := by
  decide +kernel
/-- Cell 3 at j = 4129: u = 11 + 4129*16 = 66075, B = 38059282, arrivals 184/149. -/
theorem cell3_arrivals :
    iter 184 38059282 = 1 ∧ iter 149 342533537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38059282 ↔ P 342533537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 38059282 ≠ iter k 342533537 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 4129: u = 19 + 4129*32 = 132147, B = 76116754, arrivals 104/104. -/
theorem cell4_arrivals :
    iter 104 76116754 = 1 ∧ iter 104 685050785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 76116754 ↔ P 685050785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 22, value 3214802. -/
theorem cell4_meet : iter 22 76116754 = iter 22 685050785 := by
  decide +kernel
/-- Cell 5 at j = 4129: u = 3 + 4129*64 = 264259, B = 152213266, arrivals 189/89. -/
theorem cell5_arrivals :
    iter 189 152213266 = 1 ∧ iter 89 1369919393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 152213266 ↔ P 1369919393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 188, value 2. -/
theorem cell5_meet : iter 188 152213266 = iter 188 1369919393 := by
  decide +kernel
/-- Cell 6 at j = 4129: u = 99 + 4129*128 = 528611, B = 304480018, arrivals 122/122. -/
theorem cell6_arrivals :
    iter 122 304480018 = 1 ∧ iter 122 2740320161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 304480018 ↔ P 2740320161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 6103361. -/
theorem cell6_meet : iter 31 304480018 = iter 31 2740320161 := by
  decide +kernel
/-- Cell 7 at j = 4129: u = 35 + 4129*256 = 1057059, B = 608866066, arrivals 123/123. -/
theorem cell7_arrivals :
    iter 123 608866066 = 1 ∧ iter 123 5479794593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 608866066 ↔ P 5479794593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 91433036. -/
theorem cell7_meet : iter 17 608866066 = iter 17 5479794593 := by
  decide +kernel
/-- Cell 8 at j = 4129: u = 419 + 4129*512 = 2114467, B = 1217933074, arrivals 154/154. -/
theorem cell8_arrivals :
    iter 154 1217933074 = 1 ∧ iter 154 10961397665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1217933074 ↔ P 10961397665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 154318709. -/
theorem cell8_meet : iter 22 1217933074 = iter 22 10961397665 := by
  decide +kernel
/-- Cell 9 at j = 4129: u = 675 + 4129*1024 = 4228771, B = 2435772178, arrivals 163/125. -/
theorem cell9_arrivals :
    iter 163 2435772178 = 1 ∧ iter 125 21921949601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2435772178 ↔ P 21921949601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 162, value 2. -/
theorem cell9_meet : iter 162 2435772178 = iter 162 21921949601 := by
  decide +kernel
/-- Cell 10 at j = 4129: u = 163 + 4129*2048 = 8456355, B = 4870860562, arrivals 107/248. -/
theorem cell10_arrivals :
    iter 107 4870860562 = 1 ∧ iter 248 43837745057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4870860562 ↔ P 43837745057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4870860562 ≠ iter k 43837745057 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 4129: u = 1187 + 4129*4096 = 16913571, B = 9742216978, arrivals 287/195. -/
theorem cell11_arrivals :
    iter 287 9742216978 = 1 ∧ iter 195 87679952801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9742216978 ↔ P 87679952801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 286, value 2. -/
theorem cell11_meet : iter 286 9742216978 = iter 286 87679952801 := by
  decide +kernel
/-- Cell 12 at j = 4129: u = 7331 + 4129*8192 = 33832099, B = 19487289106, arrivals 158/437. -/
theorem cell12_arrivals :
    iter 158 19487289106 = 1 ∧ iter 437 175385601953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19487289106 ↔ P 175385601953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 19487289106 ≠ iter k 175385601953 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 4129: u = 3235 + 4129*16384 = 67652771, B = 38967996178, arrivals 129/129. -/
theorem cell13_arrivals :
    iter 129 38967996178 = 1 ∧ iter 129 350711965601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38967996178 ↔ P 350711965601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 59, value 41753918. -/
theorem cell13_meet : iter 59 38967996178 = iter 59 350711965601 := by
  decide +kernel
/-- Cell 14 at j = 4129: u = 11427 + 4129*32768 = 135310499, B = 77938847506, arrivals 206/122. -/
theorem cell14_arrivals :
    iter 206 77938847506 = 1 ∧ iter 122 701449627553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77938847506 ↔ P 701449627553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 205, value 2. -/
theorem cell14_meet : iter 205 77938847506 = iter 205 701449627553 := by
  decide +kernel
/-- Cell 16 at j = 4129: u = 27811 + 4129*131072 = 541224099, B = 311745081106, arrivals 254/132. -/
theorem cell16_arrivals :
    iter 254 311745081106 = 1 ∧ iter 132 2805705729953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 311745081106 ↔ P 2805705729953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 253, value 2. -/
theorem cell16_meet : iter 253 311745081106 = iter 253 2805705729953 := by
  decide +kernel
/-- Cell 17 at j = 4129: u = 224419 + 4129*262144 = 1082616995, B = 623587389202, arrivals 228/163. -/
theorem cell17_arrivals :
    iter 228 623587389202 = 1 ∧ iter 163 5612286502817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 623587389202 ↔ P 5612286502817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 623587389202 ≠ iter k 5612286502817 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 4129: u = 93347 + 4129*524288 = 2164878499, B = 1246970015506, arrivals 210/256. -/
theorem cell18_arrivals :
    iter 210 1246970015506 = 1 ∧ iter 256 11222730139553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1246970015506 ↔ P 11222730139553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 255, value 2. -/
theorem cell18_meet : iter 255 1246970015506 = iter 255 11222730139553 := by
  decide +kernel
/-- Cell 28 at j = 4129: u = 409824419 + 4129*452984832 = 1870784195747, B = 1077571696750354, arrivals 234/234. -/
theorem cell28_arrivals :
    iter 234 1077571696750354 = 1 ∧ iter 234 9698145270753185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1077571696750354 ↔ P 9698145270753185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 100, value 1830756566. -/
theorem cell28_meet : iter 100 1077571696750354 = iter 100 9698145270753185 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 4129: [3, 10, 12, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 38059282 ≠ iter k 342533537 ∧
    iter k 4870860562 ≠ iter k 43837745057 ∧
    iter k 19487289106 ≠ iter k 175385601953 ∧
    iter k 623587389202 ≠ iter k 5612286502817 :=
  ⟨cell3_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ4129
