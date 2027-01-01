set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3341.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3341, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3341 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3341.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3341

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










/-- Cell 0 at j = 3341: u = 0 + 3341*2 = 6682, B = 3848914, arrivals 141/160. -/
theorem cell0_arrivals :
    iter 141 3848914 = 1 ∧ iter 160 34640225 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3848914 ↔ P 34640225 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3848914 ≠ iter k 34640225 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3341: u = 1 + 3341*4 = 13365, B = 7698322, arrivals 104/142. -/
theorem cell1_arrivals :
    iter 104 7698322 = 1 ∧ iter 142 69284897 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7698322 ↔ P 69284897 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 141, value 2. -/
theorem cell1_meet : iter 141 7698322 = iter 141 69284897 := by
  decide +kernel
/-- Cell 2 at j = 3341: u = 7 + 3341*8 = 26735, B = 15399442, arrivals 59/154. -/
theorem cell2_arrivals :
    iter 59 15399442 = 1 ∧ iter 154 138594977 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15399442 ↔ P 138594977 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15399442 ≠ iter k 138594977 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3341: u = 11 + 3341*16 = 53467, B = 30797074, arrivals 144/90. -/
theorem cell3_arrivals :
    iter 144 30797074 = 1 ∧ iter 90 277173665 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30797074 ↔ P 277173665 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 30797074 = iter 143 277173665 := by
  decide +kernel
/-- Cell 4 at j = 3341: u = 19 + 3341*32 = 106931, B = 61592338, arrivals 145/145. -/
theorem cell4_arrivals :
    iter 145 61592338 = 1 ∧ iter 145 554331041 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61592338 ↔ P 554331041 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 57, value 3260. -/
theorem cell4_meet : iter 57 61592338 = iter 57 554331041 := by
  decide +kernel
/-- Cell 5 at j = 3341: u = 3 + 3341*64 = 213827, B = 123164434, arrivals 157/157. -/
theorem cell5_arrivals :
    iter 157 123164434 = 1 ∧ iter 157 1108479905 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 123164434 ↔ P 1108479905 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 43, value 3954629. -/
theorem cell5_meet : iter 43 123164434 = iter 43 1108479905 := by
  decide +kernel
/-- Cell 6 at j = 3341: u = 99 + 3341*128 = 427747, B = 246382354, arrivals 93/93. -/
theorem cell6_arrivals :
    iter 93 246382354 = 1 ∧ iter 93 2217441185 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 246382354 ↔ P 2217441185 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 72, value 2612. -/
theorem cell6_meet : iter 72 246382354 = iter 72 2217441185 := by
  decide +kernel
/-- Cell 7 at j = 3341: u = 35 + 3341*256 = 855331, B = 492670738, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 492670738 = 1 ∧ iter 148 4434036641 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 492670738 ↔ P 4434036641 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 40, value 19289. -/
theorem cell7_meet : iter 40 492670738 = iter 40 4434036641 := by
  decide +kernel
/-- Cell 8 at j = 3341: u = 419 + 3341*512 = 1711011, B = 985542418, arrivals 149/195. -/
theorem cell8_arrivals :
    iter 149 985542418 = 1 ∧ iter 195 8869881761 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 985542418 ↔ P 8869881761 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 194, value 2. -/
theorem cell8_meet : iter 194 985542418 = iter 194 8869881761 := by
  decide +kernel
/-- Cell 9 at j = 3341: u = 675 + 3341*1024 = 3421859, B = 1970990866, arrivals 161/150. -/
theorem cell9_arrivals :
    iter 161 1970990866 = 1 ∧ iter 150 17738917793 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1970990866 ↔ P 17738917793 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1970990866 ≠ iter k 17738917793 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3341: u = 163 + 3341*2048 = 6842531, B = 3941297938, arrivals 151/319. -/
theorem cell10_arrivals :
    iter 151 3941297938 = 1 ∧ iter 319 35471681441 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3941297938 ↔ P 35471681441 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 318, value 2. -/
theorem cell10_meet : iter 318 3941297938 = iter 318 35471681441 := by
  decide +kernel
/-- Cell 11 at j = 3341: u = 1187 + 3341*4096 = 13685923, B = 7883091730, arrivals 133/255. -/
theorem cell11_arrivals :
    iter 133 7883091730 = 1 ∧ iter 255 70947825569 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7883091730 ↔ P 70947825569 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 254, value 2. -/
theorem cell11_meet : iter 254 7883091730 = iter 254 70947825569 := by
  decide +kernel
/-- Cell 12 at j = 3341: u = 7331 + 3341*8192 = 27376803, B = 15769038610, arrivals 164/148. -/
theorem cell12_arrivals :
    iter 164 15769038610 = 1 ∧ iter 148 141921347489 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15769038610 ↔ P 141921347489 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 163, value 2. -/
theorem cell12_meet : iter 163 15769038610 = iter 163 141921347489 := by
  decide +kernel
/-- Cell 13 at j = 3341: u = 3235 + 3341*16384 = 54742179, B = 31531495186, arrivals 154/181. -/
theorem cell13_arrivals :
    iter 154 31531495186 = 1 ∧ iter 181 283783456673 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31531495186 ↔ P 283783456673 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31531495186 ≠ iter k 283783456673 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3341: u = 11427 + 3341*32768 = 109489315, B = 63065845522, arrivals 220/247. -/
theorem cell14_arrivals :
    iter 220 63065845522 = 1 ∧ iter 247 567592609697 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63065845522 ↔ P 567592609697 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 63065845522 ≠ iter k 567592609697 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3341: u = 27811 + 3341*131072 = 437939363, B = 252253073170, arrivals 168/184. -/
theorem cell16_arrivals :
    iter 168 252253073170 = 1 ∧ iter 184 2270277658529 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252253073170 ↔ P 2270277658529 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 183, value 2. -/
theorem cell16_meet : iter 183 252253073170 = iter 183 2270277658529 := by
  decide +kernel
/-- Cell 17 at j = 3341: u = 224419 + 3341*262144 = 876047523, B = 504603373330, arrivals 104/242. -/
theorem cell17_arrivals :
    iter 104 504603373330 = 1 ∧ iter 242 4541430359969 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504603373330 ↔ P 4541430359969 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 241, value 2. -/
theorem cell17_meet : iter 241 504603373330 = iter 241 4541430359969 := by
  decide +kernel
/-- Cell 18 at j = 3341: u = 93347 + 3341*524288 = 1751739555, B = 1009001983762, arrivals 159/186. -/
theorem cell18_arrivals :
    iter 159 1009001983762 = 1 ∧ iter 186 9081017853857 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1009001983762 ↔ P 9081017853857 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1009001983762 ≠ iter k 9081017853857 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3341: u = 409824419 + 3341*452984832 = 1513832148131, B = 871967317323538, arrivals 202/332. -/
theorem cell28_arrivals :
    iter 202 871967317323538 = 1 ∧ iter 332 7847705855911841 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 871967317323538 ↔ P 7847705855911841 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 331, value 2. -/
theorem cell28_meet : iter 331 871967317323538 = iter 331 7847705855911841 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3341: [0, 2, 9, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3848914 ≠ iter k 34640225 ∧
    iter k 15399442 ≠ iter k 138594977 ∧
    iter k 1970990866 ≠ iter k 17738917793 ∧
    iter k 31531495186 ≠ iter k 283783456673 ∧
    iter k 63065845522 ≠ iter k 567592609697 ∧
    iter k 1009001983762 ≠ iter k 9081017853857 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3341
