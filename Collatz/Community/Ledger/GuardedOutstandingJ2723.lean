set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2723.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2723, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2723 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2723.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2723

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










/-- Cell 0 at j = 2723: u = 0 + 2723*2 = 5446, B = 3136978, arrivals 147/147. -/
theorem cell0_arrivals :
    iter 147 3136978 = 1 ∧ iter 147 28232801 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3136978 ↔ P 28232801 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 48, value 84989. -/
theorem cell0_meet : iter 48 3136978 = iter 48 28232801 := by
  decide +kernel
/-- Cell 1 at j = 2723: u = 1 + 2723*4 = 10893, B = 6274450, arrivals 91/129. -/
theorem cell1_arrivals :
    iter 91 6274450 = 1 ∧ iter 129 56470049 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6274450 ↔ P 56470049 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 128, value 2. -/
theorem cell1_meet : iter 128 6274450 = iter 128 56470049 := by
  decide +kernel
/-- Cell 2 at j = 2723: u = 7 + 2723*8 = 21791, B = 12551698, arrivals 92/92. -/
theorem cell2_arrivals :
    iter 92 12551698 = 1 ∧ iter 92 112965281 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12551698 ↔ P 112965281 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 64, value 1262. -/
theorem cell2_meet : iter 64 12551698 = iter 64 112965281 := by
  decide +kernel
/-- Cell 3 at j = 2723: u = 11 + 2723*16 = 43579, B = 25101586, arrivals 177/93. -/
theorem cell3_arrivals :
    iter 177 25101586 = 1 ∧ iter 93 225914273 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25101586 ↔ P 225914273 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 176, value 2. -/
theorem cell3_meet : iter 176 25101586 = iter 176 225914273 := by
  decide +kernel
/-- Cell 4 at j = 2723: u = 19 + 2723*32 = 87155, B = 50201362, arrivals 94/94. -/
theorem cell4_arrivals :
    iter 94 50201362 = 1 ∧ iter 94 451812257 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50201362 ↔ P 451812257 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 35, value 62894. -/
theorem cell4_meet : iter 35 50201362 = iter 35 451812257 := by
  decide +kernel
/-- Cell 5 at j = 2723: u = 3 + 2723*64 = 174275, B = 100382482, arrivals 122/141. -/
theorem cell5_arrivals :
    iter 122 100382482 = 1 ∧ iter 141 903442337 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 100382482 ↔ P 903442337 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 100382482 ≠ iter k 903442337 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2723: u = 99 + 2723*128 = 348643, B = 200818450, arrivals 96/172. -/
theorem cell6_arrivals :
    iter 96 200818450 = 1 ∧ iter 172 1807366049 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200818450 ↔ P 1807366049 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 171, value 2. -/
theorem cell6_meet : iter 171 200818450 = iter 171 1807366049 := by
  decide +kernel
/-- Cell 7 at j = 2723: u = 35 + 2723*256 = 697123, B = 401542930, arrivals 97/154. -/
theorem cell7_arrivals :
    iter 97 401542930 = 1 ∧ iter 154 3613886369 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401542930 ↔ P 3613886369 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 401542930 ≠ iter k 3613886369 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2723: u = 419 + 2723*512 = 1394595, B = 803286802, arrivals 209/98. -/
theorem cell8_arrivals :
    iter 209 803286802 = 1 ∧ iter 98 7229581217 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 803286802 ↔ P 7229581217 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 803286802 ≠ iter k 7229581217 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2723: u = 675 + 2723*1024 = 2789027, B = 1606479634, arrivals 175/202. -/
theorem cell9_arrivals :
    iter 175 1606479634 = 1 ∧ iter 202 14458316705 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1606479634 ↔ P 14458316705 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1606479634 ≠ iter k 14458316705 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2723: u = 163 + 2723*2048 = 5576867, B = 3212275474, arrivals 184/184. -/
theorem cell10_arrivals :
    iter 184 3212275474 = 1 ∧ iter 184 28910479265 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3212275474 ↔ P 28910479265 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 121, value 4151. -/
theorem cell10_meet : iter 121 3212275474 = iter 121 28910479265 := by
  decide +kernel
/-- Cell 11 at j = 2723: u = 1187 + 2723*4096 = 11154595, B = 6425046802, arrivals 185/269. -/
theorem cell11_arrivals :
    iter 185 6425046802 = 1 ∧ iter 269 57825421217 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6425046802 ↔ P 57825421217 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 268, value 2. -/
theorem cell11_meet : iter 268 6425046802 = iter 268 57825421217 := by
  decide +kernel
/-- Cell 12 at j = 2723: u = 7331 + 2723*8192 = 22314147, B = 12852948754, arrivals 102/132. -/
theorem cell12_arrivals :
    iter 102 12852948754 = 1 ∧ iter 132 115676538785 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12852948754 ↔ P 115676538785 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 131, value 2. -/
theorem cell12_meet : iter 131 12852948754 = iter 131 115676538785 := by
  decide +kernel
/-- Cell 13 at j = 2723: u = 3235 + 2723*16384 = 44616867, B = 25699315474, arrivals 133/282. -/
theorem cell13_arrivals :
    iter 133 25699315474 = 1 ∧ iter 282 231293839265 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25699315474 ↔ P 231293839265 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25699315474 ≠ iter k 231293839265 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2723: u = 11427 + 2723*32768 = 89238691, B = 51401486098, arrivals 207/134. -/
theorem cell14_arrivals :
    iter 207 51401486098 = 1 ∧ iter 134 462613374881 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 51401486098 ↔ P 462613374881 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 51401486098 ≠ iter k 462613374881 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2723: u = 27811 + 2723*131072 = 356936867, B = 205595635474, arrivals 136/136. -/
theorem cell16_arrivals :
    iter 136 205595635474 = 1 ∧ iter 136 1850360719265 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205595635474 ↔ P 1850360719265 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 29, value 610548725. -/
theorem cell16_meet : iter 29 205595635474 = iter 29 1850360719265 := by
  decide +kernel
/-- Cell 17 at j = 2723: u = 224419 + 2723*262144 = 714042531, B = 411288497938, arrivals 191/191. -/
theorem cell17_arrivals :
    iter 191 411288497938 = 1 ∧ iter 191 3701596481441 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 411288497938 ↔ P 3701596481441 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 56, value 14508398. -/
theorem cell17_meet : iter 56 411288497938 = iter 56 3701596481441 := by
  decide +kernel
/-- Cell 18 at j = 2723: u = 93347 + 2723*524288 = 1427729571, B = 822372232978, arrivals 108/230. -/
theorem cell18_arrivals :
    iter 108 822372232978 = 1 ∧ iter 230 7401350096801 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 822372232978 ↔ P 7401350096801 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 229, value 2. -/
theorem cell18_meet : iter 229 822372232978 = iter 229 7401350096801 := by
  decide +kernel
/-- Cell 28 at j = 2723: u = 409824419 + 2723*452984832 = 1233887521955, B = 710719212646162, arrivals 197/254. -/
theorem cell28_arrivals :
    iter 197 710719212646162 = 1 ∧ iter 254 6396472913815457 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 710719212646162 ↔ P 6396472913815457 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 710719212646162 ≠ iter k 6396472913815457 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2723: [5, 7, 8, 9, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 100382482 ≠ iter k 903442337 ∧
    iter k 401542930 ≠ iter k 3613886369 ∧
    iter k 803286802 ≠ iter k 7229581217 ∧
    iter k 1606479634 ≠ iter k 14458316705 ∧
    iter k 25699315474 ≠ iter k 231293839265 ∧
    iter k 51401486098 ≠ iter k 462613374881 ∧
    iter k 710719212646162 ≠ iter k 6396472913815457 :=
  ⟨cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2723
