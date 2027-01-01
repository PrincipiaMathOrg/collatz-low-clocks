set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2521.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2521, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2521 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2521.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2521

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










/-- Cell 0 at j = 2521: u = 0 + 2521*2 = 5042, B = 2904274, arrivals 66/120. -/
theorem cell0_arrivals :
    iter 66 2904274 = 1 ∧ iter 120 26138465 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2904274 ↔ P 26138465 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 119, value 2. -/
theorem cell0_meet : iter 119 2904274 = iter 119 26138465 := by
  decide +kernel
/-- Cell 1 at j = 2521: u = 1 + 2521*4 = 10085, B = 5809042, arrivals 67/121. -/
theorem cell1_arrivals :
    iter 67 5809042 = 1 ∧ iter 121 52281377 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5809042 ↔ P 52281377 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 120, value 2. -/
theorem cell1_meet : iter 120 5809042 = iter 120 52281377 := by
  decide +kernel
/-- Cell 2 at j = 2521: u = 7 + 2521*8 = 20175, B = 11620882, arrivals 68/149. -/
theorem cell2_arrivals :
    iter 68 11620882 = 1 ∧ iter 149 104587937 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11620882 ↔ P 104587937 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11620882 ≠ iter k 104587937 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2521: u = 11 + 2521*16 = 40347, B = 23239954, arrivals 123/85. -/
theorem cell3_arrivals :
    iter 123 23239954 = 1 ∧ iter 85 209159585 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23239954 ↔ P 209159585 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 122, value 2. -/
theorem cell3_meet : iter 122 23239954 = iter 122 209159585 := by
  decide +kernel
/-- Cell 4 at j = 2521: u = 19 + 2521*32 = 80691, B = 46478098, arrivals 162/162. -/
theorem cell4_arrivals :
    iter 162 46478098 = 1 ∧ iter 162 418302881 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46478098 ↔ P 418302881 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 26, value 3312578. -/
theorem cell4_meet : iter 26 46478098 = iter 26 418302881 := by
  decide +kernel
/-- Cell 5 at j = 2521: u = 3 + 2521*64 = 161347, B = 92935954, arrivals 87/125. -/
theorem cell5_arrivals :
    iter 87 92935954 = 1 ∧ iter 125 836423585 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92935954 ↔ P 836423585 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 124, value 2. -/
theorem cell5_meet : iter 124 92935954 = iter 124 836423585 := by
  decide +kernel
/-- Cell 6 at j = 2521: u = 99 + 2521*128 = 322787, B = 185925394, arrivals 164/210. -/
theorem cell6_arrivals :
    iter 164 185925394 = 1 ∧ iter 210 1673328545 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 185925394 ↔ P 1673328545 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 209, value 2. -/
theorem cell6_meet : iter 209 185925394 = iter 209 1673328545 := by
  decide +kernel
/-- Cell 7 at j = 2521: u = 35 + 2521*256 = 645411, B = 371756818, arrivals 127/127. -/
theorem cell7_arrivals :
    iter 127 371756818 = 1 ∧ iter 127 3345811361 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 371756818 ↔ P 3345811361 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 55826489. -/
theorem cell7_meet : iter 17 371756818 = iter 17 3345811361 := by
  decide +kernel
/-- Cell 8 at j = 2521: u = 419 + 2521*512 = 1291171, B = 743714578, arrivals 185/128. -/
theorem cell8_arrivals :
    iter 185 743714578 = 1 ∧ iter 128 6693431201 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 743714578 ↔ P 6693431201 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 743714578 ≠ iter k 6693431201 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2521: u = 675 + 2521*1024 = 2582179, B = 1487335186, arrivals 129/94. -/
theorem cell9_arrivals :
    iter 129 1487335186 = 1 ∧ iter 94 13386016673 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1487335186 ↔ P 13386016673 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1487335186 ≠ iter k 13386016673 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2521: u = 163 + 2521*2048 = 5163171, B = 2973986578, arrivals 130/130. -/
theorem cell10_arrivals :
    iter 130 2973986578 = 1 ∧ iter 130 26765879201 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2973986578 ↔ P 26765879201 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 42, value 2357786. -/
theorem cell10_meet : iter 42 2973986578 = iter 42 26765879201 := by
  decide +kernel
/-- Cell 11 at j = 2521: u = 1187 + 2521*4096 = 10327203, B = 5948469010, arrivals 234/234. -/
theorem cell11_arrivals :
    iter 234 5948469010 = 1 ∧ iter 234 53536221089 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5948469010 ↔ P 53536221089 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 29, value 476952806. -/
theorem cell11_meet : iter 29 5948469010 = iter 29 53536221089 := by
  decide +kernel
/-- Cell 12 at j = 2521: u = 7331 + 2521*8192 = 20659363, B = 11899793170, arrivals 159/197. -/
theorem cell12_arrivals :
    iter 159 11899793170 = 1 ∧ iter 197 107098138529 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11899793170 ↔ P 107098138529 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 196, value 2. -/
theorem cell12_meet : iter 196 11899793170 = iter 196 107098138529 := by
  decide +kernel
/-- Cell 13 at j = 2521: u = 3235 + 2521*16384 = 41307299, B = 23793004306, arrivals 133/217. -/
theorem cell13_arrivals :
    iter 133 23793004306 = 1 ∧ iter 217 214137038753 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23793004306 ↔ P 214137038753 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 216, value 2. -/
theorem cell13_meet : iter 216 23793004306 = iter 216 214137038753 := by
  decide +kernel
/-- Cell 14 at j = 2521: u = 11427 + 2521*32768 = 82619555, B = 47588863762, arrivals 161/237. -/
theorem cell14_arrivals :
    iter 161 47588863762 = 1 ∧ iter 237 428299773857 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47588863762 ↔ P 428299773857 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 236, value 2. -/
theorem cell14_meet : iter 236 47588863762 = iter 236 428299773857 := by
  decide +kernel
/-- Cell 16 at j = 2521: u = 27811 + 2521*131072 = 330460323, B = 190345146130, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 190345146130 = 1 ∧ iter 163 1713106315169 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 190345146130 ↔ P 1713106315169 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 59, value 839315. -/
theorem cell16_meet : iter 59 190345146130 = iter 59 1713106315169 := by
  decide +kernel
/-- Cell 17 at j = 2521: u = 224419 + 2521*262144 = 661089443, B = 380787519250, arrivals 102/156. -/
theorem cell17_arrivals :
    iter 102 380787519250 = 1 ∧ iter 156 3427087673249 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 380787519250 ↔ P 3427087673249 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 155, value 2. -/
theorem cell17_meet : iter 155 380787519250 = iter 155 3427087673249 := by
  decide +kernel
/-- Cell 18 at j = 2521: u = 93347 + 2521*524288 = 1321823395, B = 761370275602, arrivals 222/287. -/
theorem cell18_arrivals :
    iter 222 761370275602 = 1 ∧ iter 287 6852332480417 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 761370275602 ↔ P 6852332480417 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 761370275602 ≠ iter k 6852332480417 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2521: u = 409824419 + 2521*452984832 = 1142384585891, B = 658013521473298, arrivals 189/189. -/
theorem cell28_arrivals :
    iter 189 658013521473298 = 1 ∧ iter 189 5922121693259681 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 658013521473298 ↔ P 5922121693259681 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 137395906850. -/
theorem cell28_meet : iter 36 658013521473298 = iter 36 5922121693259681 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2521: [2, 8, 9, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11620882 ≠ iter k 104587937 ∧
    iter k 743714578 ≠ iter k 6693431201 ∧
    iter k 1487335186 ≠ iter k 13386016673 ∧
    iter k 761370275602 ≠ iter k 6852332480417 :=
  ⟨cell2_never_meet k, cell8_never_meet k, cell9_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2521
