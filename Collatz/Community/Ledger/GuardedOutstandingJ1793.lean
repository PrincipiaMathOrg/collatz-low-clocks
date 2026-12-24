set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1793.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1793, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1793 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1793.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1793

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










/-- Cell 0 at j = 1793: u = 0 + 1793*2 = 3586, B = 2065618, arrivals 72/64. -/
theorem cell0_arrivals :
    iter 72 2065618 = 1 ∧ iter 64 18590561 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2065618 ↔ P 18590561 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 71, value 2. -/
theorem cell0_meet : iter 71 2065618 = iter 71 18590561 := by
  decide +kernel
/-- Cell 1 at j = 1793: u = 1 + 1793*4 = 7173, B = 4131730, arrivals 130/176. -/
theorem cell1_arrivals :
    iter 130 4131730 = 1 ∧ iter 176 37185569 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4131730 ↔ P 37185569 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 175, value 2. -/
theorem cell1_meet : iter 175 4131730 = iter 175 37185569 := by
  decide +kernel
/-- Cell 2 at j = 1793: u = 7 + 1793*8 = 14351, B = 8266258, arrivals 42/139. -/
theorem cell2_arrivals :
    iter 42 8266258 = 1 ∧ iter 139 74396321 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8266258 ↔ P 74396321 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8266258 ≠ iter k 74396321 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1793: u = 11 + 1793*16 = 28699, B = 16530706, arrivals 132/132. -/
theorem cell3_arrivals :
    iter 132 16530706 = 1 ∧ iter 132 148776353 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16530706 ↔ P 148776353 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 1570898. -/
theorem cell3_meet : iter 24 16530706 = iter 24 148776353 := by
  decide +kernel
/-- Cell 4 at j = 1793: u = 19 + 1793*32 = 57395, B = 33059602, arrivals 179/190. -/
theorem cell4_arrivals :
    iter 179 33059602 = 1 ∧ iter 190 297536417 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33059602 ↔ P 297536417 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 33059602 ≠ iter k 297536417 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1793: u = 3 + 1793*64 = 114755, B = 66098962, arrivals 80/118. -/
theorem cell5_arrivals :
    iter 80 66098962 = 1 ∧ iter 118 594890657 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66098962 ↔ P 594890657 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 117, value 2. -/
theorem cell5_meet : iter 117 66098962 = iter 117 594890657 := by
  decide +kernel
/-- Cell 6 at j = 1793: u = 99 + 1793*128 = 229603, B = 132251410, arrivals 219/143. -/
theorem cell6_arrivals :
    iter 219 132251410 = 1 ∧ iter 143 1190262689 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132251410 ↔ P 1190262689 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 218, value 2. -/
theorem cell6_meet : iter 218 132251410 = iter 218 1190262689 := by
  decide +kernel
/-- Cell 7 at j = 1793: u = 35 + 1793*256 = 459043, B = 264408850, arrivals 117/117. -/
theorem cell7_arrivals :
    iter 117 264408850 = 1 ∧ iter 117 2379679649 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264408850 ↔ P 2379679649 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 39706112. -/
theorem cell7_meet : iter 17 264408850 = iter 17 2379679649 := by
  decide +kernel
/-- Cell 8 at j = 1793: u = 419 + 1793*512 = 918435, B = 529018642, arrivals 118/118. -/
theorem cell8_arrivals :
    iter 118 529018642 = 1 ∧ iter 118 4761167777 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529018642 ↔ P 4761167777 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 150816431. -/
theorem cell8_meet : iter 24 529018642 = iter 24 4761167777 := by
  decide +kernel
/-- Cell 9 at j = 1793: u = 675 + 1793*1024 = 1836707, B = 1057943314, arrivals 138/138. -/
theorem cell9_arrivals :
    iter 138 1057943314 = 1 ∧ iter 138 9521489825 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1057943314 ↔ P 9521489825 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 100535357. -/
theorem cell9_meet : iter 24 1057943314 = iter 24 9521489825 := by
  decide +kernel
/-- Cell 10 at j = 1793: u = 163 + 1793*2048 = 3672227, B = 2115202834, arrivals 101/158. -/
theorem cell10_arrivals :
    iter 101 2115202834 = 1 ∧ iter 158 19036825505 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2115202834 ↔ P 19036825505 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2115202834 ≠ iter k 19036825505 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1793: u = 1187 + 1793*4096 = 7345315, B = 4230901522, arrivals 186/178. -/
theorem cell11_arrivals :
    iter 186 4230901522 = 1 ∧ iter 178 38078113697 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4230901522 ↔ P 38078113697 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 185, value 2. -/
theorem cell11_meet : iter 185 4230901522 = iter 185 38078113697 := by
  decide +kernel
/-- Cell 12 at j = 1793: u = 7331 + 1793*8192 = 14695587, B = 8464658194, arrivals 87/187. -/
theorem cell12_arrivals :
    iter 87 8464658194 = 1 ∧ iter 187 76181923745 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8464658194 ↔ P 76181923745 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 186, value 2. -/
theorem cell12_meet : iter 186 8464658194 = iter 186 76181923745 := by
  decide +kernel
/-- Cell 13 at j = 1793: u = 3235 + 1793*16384 = 29379747, B = 16922734354, arrivals 245/226. -/
theorem cell13_arrivals :
    iter 245 16922734354 = 1 ∧ iter 226 152304609185 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16922734354 ↔ P 152304609185 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16922734354 ≠ iter k 152304609185 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1793: u = 11427 + 1793*32768 = 58764451, B = 33848323858, arrivals 135/189. -/
theorem cell14_arrivals :
    iter 135 33848323858 = 1 ∧ iter 189 304634914721 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33848323858 ↔ P 304634914721 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 188, value 2. -/
theorem cell14_meet : iter 188 33848323858 = iter 188 304634914721 := by
  decide +kernel
/-- Cell 16 at j = 1793: u = 27811 + 1793*131072 = 235039907, B = 135382986514, arrivals 229/229. -/
theorem cell16_arrivals :
    iter 229 135382986514 = 1 ∧ iter 229 1218446878625 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135382986514 ↔ P 1218446878625 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 41, value 643992221. -/
theorem cell16_meet : iter 41 135382986514 = iter 41 1218446878625 := by
  decide +kernel
/-- Cell 17 at j = 1793: u = 224419 + 1793*262144 = 470248611, B = 270863200018, arrivals 192/230. -/
theorem cell17_arrivals :
    iter 192 270863200018 = 1 ∧ iter 230 2437768800161 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270863200018 ↔ P 2437768800161 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 229, value 2. -/
theorem cell17_meet : iter 229 270863200018 = iter 229 2437768800161 := by
  decide +kernel
/-- Cell 18 at j = 1793: u = 93347 + 1793*524288 = 940141731, B = 541521637138, arrivals 204/128. -/
theorem cell18_arrivals :
    iter 204 541521637138 = 1 ∧ iter 128 4873694734241 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541521637138 ↔ P 4873694734241 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 203, value 2. -/
theorem cell18_meet : iter 203 541521637138 = iter 203 4873694734241 := by
  decide +kernel
/-- Cell 28 at j = 1793: u = 409824419 + 1793*452984832 = 812611628195, B = 468064297840402, arrivals 198/198. -/
theorem cell28_arrivals :
    iter 198 468064297840402 = 1 ∧ iter 198 4212578680563617 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 468064297840402 ↔ P 4212578680563617 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 65, value 2612121896. -/
theorem cell28_meet : iter 65 468064297840402 = iter 65 4212578680563617 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1793: [2, 4, 10, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8266258 ≠ iter k 74396321 ∧
    iter k 33059602 ≠ iter k 297536417 ∧
    iter k 2115202834 ≠ iter k 19036825505 ∧
    iter k 16922734354 ≠ iter k 152304609185 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell10_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1793
