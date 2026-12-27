set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3044.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3044, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3044 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3044.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3044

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










/-- Cell 0 at j = 3044: u = 0 + 3044*2 = 6088, B = 3506770, arrivals 117/144. -/
theorem cell0_arrivals :
    iter 117 3506770 = 1 ∧ iter 144 31560929 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3506770 ↔ P 31560929 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3506770 ≠ iter k 31560929 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3044: u = 1 + 3044*4 = 12177, B = 7014034, arrivals 99/118. -/
theorem cell1_arrivals :
    iter 99 7014034 = 1 ∧ iter 118 63126305 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7014034 ↔ P 63126305 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7014034 ≠ iter k 63126305 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3044: u = 7 + 3044*8 = 24359, B = 14030866, arrivals 119/119. -/
theorem cell2_arrivals :
    iter 119 14030866 = 1 ∧ iter 119 126277793 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14030866 ↔ P 126277793 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 49, value 1710533. -/
theorem cell2_meet : iter 49 14030866 = iter 49 126277793 := by
  decide +kernel
/-- Cell 3 at j = 3044: u = 11 + 3044*16 = 48715, B = 28059922, arrivals 193/193. -/
theorem cell3_arrivals :
    iter 193 28059922 = 1 ∧ iter 193 252539297 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28059922 ↔ P 252539297 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 71, value 48161. -/
theorem cell3_meet : iter 71 28059922 = iter 71 252539297 := by
  decide +kernel
/-- Cell 4 at j = 3044: u = 19 + 3044*32 = 97427, B = 56118034, arrivals 148/148. -/
theorem cell4_arrivals :
    iter 148 56118034 = 1 ∧ iter 148 505062305 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56118034 ↔ P 505062305 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 19, value 2106803. -/
theorem cell4_meet : iter 19 56118034 = iter 19 505062305 := by
  decide +kernel
/-- Cell 5 at j = 3044: u = 3 + 3044*64 = 194819, B = 112215826, arrivals 157/176. -/
theorem cell5_arrivals :
    iter 157 112215826 = 1 ∧ iter 176 1009942433 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 112215826 ↔ P 1009942433 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 112215826 ≠ iter k 1009942433 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3044: u = 99 + 3044*128 = 389731, B = 224485138, arrivals 123/123. -/
theorem cell6_arrivals :
    iter 123 224485138 = 1 ∧ iter 123 2020366241 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224485138 ↔ P 2020366241 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 55, value 427619. -/
theorem cell6_meet : iter 55 224485138 = iter 55 2020366241 := by
  decide +kernel
/-- Cell 7 at j = 3044: u = 35 + 3044*256 = 779299, B = 448876306, arrivals 124/124. -/
theorem cell7_arrivals :
    iter 124 448876306 = 1 ∧ iter 124 4039886753 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448876306 ↔ P 4039886753 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 44938316. -/
theorem cell7_meet : iter 16 448876306 = iter 16 4039886753 := by
  decide +kernel
/-- Cell 8 at j = 3044: u = 419 + 3044*512 = 1558947, B = 897953554, arrivals 198/125. -/
theorem cell8_arrivals :
    iter 198 897953554 = 1 ∧ iter 125 8081581985 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 897953554 ↔ P 8081581985 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 897953554 ≠ iter k 8081581985 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3044: u = 675 + 3044*1024 = 3117731, B = 1795813138, arrivals 180/180. -/
theorem cell9_arrivals :
    iter 180 1795813138 = 1 ∧ iter 180 16162318241 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1795813138 ↔ P 16162318241 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 121, value 6959. -/
theorem cell9_meet : iter 121 1795813138 = iter 121 16162318241 := by
  decide +kernel
/-- Cell 10 at j = 3044: u = 163 + 3044*2048 = 6234275, B = 3590942482, arrivals 200/211. -/
theorem cell10_arrivals :
    iter 200 3590942482 = 1 ∧ iter 211 32318482337 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3590942482 ↔ P 32318482337 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3590942482 ≠ iter k 32318482337 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3044: u = 1187 + 3044*4096 = 12469411, B = 7182380818, arrivals 182/109. -/
theorem cell11_arrivals :
    iter 182 7182380818 = 1 ∧ iter 109 64641427361 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7182380818 ↔ P 64641427361 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7182380818 ≠ iter k 64641427361 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3044: u = 7331 + 3044*8192 = 24943779, B = 14367616786, arrivals 113/145. -/
theorem cell12_arrivals :
    iter 113 14367616786 = 1 ∧ iter 145 129308551073 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14367616786 ↔ P 129308551073 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 144, value 2. -/
theorem cell12_meet : iter 144 14367616786 = iter 144 129308551073 := by
  decide +kernel
/-- Cell 13 at j = 3044: u = 3235 + 3044*16384 = 49876131, B = 28728651538, arrivals 146/184. -/
theorem cell13_arrivals :
    iter 146 28728651538 = 1 ∧ iter 184 258557863841 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28728651538 ↔ P 258557863841 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 183, value 2. -/
theorem cell13_meet : iter 183 28728651538 = iter 183 258557863841 := by
  decide +kernel
/-- Cell 14 at j = 3044: u = 11427 + 3044*32768 = 99757219, B = 57460158226, arrivals 185/204. -/
theorem cell14_arrivals :
    iter 185 57460158226 = 1 ∧ iter 204 517141424033 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57460158226 ↔ P 517141424033 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 57460158226 ≠ iter k 517141424033 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3044: u = 27811 + 3044*131072 = 399010979, B = 229830323986, arrivals 117/201. -/
theorem cell16_arrivals :
    iter 117 229830323986 = 1 ∧ iter 201 2068472915873 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229830323986 ↔ P 2068472915873 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 200, value 2. -/
theorem cell16_meet : iter 200 229830323986 = iter 200 2068472915873 := by
  decide +kernel
/-- Cell 17 at j = 3044: u = 224419 + 3044*262144 = 798190755, B = 459757874962, arrivals 234/118. -/
theorem cell17_arrivals :
    iter 234 459757874962 = 1 ∧ iter 118 4137820874657 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 459757874962 ↔ P 4137820874657 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 233, value 2. -/
theorem cell17_meet : iter 233 459757874962 = iter 233 4137820874657 := by
  decide +kernel
/-- Cell 18 at j = 3044: u = 93347 + 3044*524288 = 1596026019, B = 919310987026, arrivals 154/170. -/
theorem cell18_arrivals :
    iter 154 919310987026 = 1 ∧ iter 170 8273798883233 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 919310987026 ↔ P 8273798883233 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 169, value 2. -/
theorem cell18_meet : iter 169 919310987026 = iter 169 8273798883233 := by
  decide +kernel
/-- Cell 28 at j = 3044: u = 409824419 + 3044*452984832 = 1379295653027, B = 794474296143634, arrivals 240/208. -/
theorem cell28_arrivals :
    iter 240 794474296143634 = 1 ∧ iter 208 7150268665292705 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 794474296143634 ↔ P 7150268665292705 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 239, value 2. -/
theorem cell28_meet : iter 239 794474296143634 = iter 239 7150268665292705 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3044: [0, 1, 5, 8, 10, 11, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3506770 ≠ iter k 31560929 ∧
    iter k 7014034 ≠ iter k 63126305 ∧
    iter k 112215826 ≠ iter k 1009942433 ∧
    iter k 897953554 ≠ iter k 8081581985 ∧
    iter k 3590942482 ≠ iter k 32318482337 ∧
    iter k 7182380818 ≠ iter k 64641427361 ∧
    iter k 57460158226 ≠ iter k 517141424033 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3044
