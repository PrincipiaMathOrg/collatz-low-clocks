set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 916.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 916, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 916 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 916.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ916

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










/-- Cell 0 at j = 916: u = 0 + 916*2 = 1832, B = 1055314, arrivals 85/220. -/
theorem cell0_arrivals :
    iter 85 1055314 = 1 ∧ iter 220 9497825 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1055314 ↔ P 9497825 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1055314 ≠ iter k 9497825 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 916: u = 1 + 916*4 = 3665, B = 2111122, arrivals 53/118. -/
theorem cell1_arrivals :
    iter 53 2111122 = 1 ∧ iter 118 19000097 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2111122 ↔ P 19000097 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2111122 ≠ iter k 19000097 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 916: u = 7 + 916*8 = 7335, B = 4225042, arrivals 184/87. -/
theorem cell2_arrivals :
    iter 184 4225042 = 1 ∧ iter 87 38025377 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4225042 ↔ P 38025377 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 4225042 ≠ iter k 38025377 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 916: u = 11 + 916*16 = 14667, B = 8448274, arrivals 88/88. -/
theorem cell3_arrivals :
    iter 88 8448274 = 1 ∧ iter 88 76034465 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8448274 ↔ P 76034465 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 66, value 1910. -/
theorem cell3_meet : iter 66 8448274 = iter 66 76034465 := by
  decide +kernel
/-- Cell 4 at j = 916: u = 19 + 916*32 = 29331, B = 16894738, arrivals 75/75. -/
theorem cell4_arrivals :
    iter 75 16894738 = 1 ∧ iter 75 152052641 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16894738 ↔ P 152052641 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 47, value 33905. -/
theorem cell4_meet : iter 47 16894738 = iter 47 152052641 := by
  decide +kernel
/-- Cell 5 at j = 916: u = 3 + 916*64 = 58627, B = 33769234, arrivals 133/133. -/
theorem cell5_arrivals :
    iter 133 33769234 = 1 ∧ iter 133 303923105 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33769234 ↔ P 303923105 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 32, value 338456. -/
theorem cell5_meet : iter 32 33769234 = iter 32 303923105 := by
  decide +kernel
/-- Cell 6 at j = 916: u = 99 + 916*128 = 117347, B = 67591954, arrivals 77/91. -/
theorem cell6_arrivals :
    iter 77 67591954 = 1 ∧ iter 91 608327585 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67591954 ↔ P 608327585 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 90, value 2. -/
theorem cell6_meet : iter 90 67591954 = iter 90 608327585 := by
  decide +kernel
/-- Cell 7 at j = 916: u = 35 + 916*256 = 234531, B = 135089938, arrivals 116/116. -/
theorem cell7_arrivals :
    iter 116 135089938 = 1 ∧ iter 116 1215809441 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135089938 ↔ P 1215809441 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 13524248. -/
theorem cell7_meet : iter 16 135089938 = iter 16 1215809441 := by
  decide +kernel
/-- Cell 8 at j = 916: u = 419 + 916*512 = 469411, B = 270380818, arrivals 155/93. -/
theorem cell8_arrivals :
    iter 155 270380818 = 1 ∧ iter 93 2433427361 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270380818 ↔ P 2433427361 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 154, value 2. -/
theorem cell8_meet : iter 154 270380818 = iter 154 2433427361 := by
  decide +kernel
/-- Cell 9 at j = 916: u = 675 + 916*1024 = 938659, B = 540667666, arrivals 94/183. -/
theorem cell9_arrivals :
    iter 94 540667666 = 1 ∧ iter 183 4866008993 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540667666 ↔ P 4866008993 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 540667666 ≠ iter k 4866008993 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 916: u = 163 + 916*2048 = 1876131, B = 1080651538, arrivals 119/276. -/
theorem cell10_arrivals :
    iter 119 1080651538 = 1 ∧ iter 276 9725863841 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1080651538 ↔ P 9725863841 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1080651538 ≠ iter k 9725863841 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 916: u = 1187 + 916*4096 = 3753123, B = 2161798930, arrivals 96/128. -/
theorem cell11_arrivals :
    iter 96 2161798930 = 1 ∧ iter 128 19456190369 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2161798930 ↔ P 19456190369 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 127, value 2. -/
theorem cell11_meet : iter 127 2161798930 = iter 127 19456190369 := by
  decide +kernel
/-- Cell 12 at j = 916: u = 7331 + 916*8192 = 7511203, B = 4326453010, arrivals 97/129. -/
theorem cell12_arrivals :
    iter 97 4326453010 = 1 ∧ iter 129 38938077089 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4326453010 ↔ P 38938077089 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 128, value 2. -/
theorem cell12_meet : iter 128 4326453010 = iter 128 38938077089 := by
  decide +kernel
/-- Cell 13 at j = 916: u = 3235 + 916*16384 = 15010979, B = 8646323986, arrivals 206/214. -/
theorem cell13_arrivals :
    iter 206 8646323986 = 1 ∧ iter 214 77816915873 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8646323986 ↔ P 77816915873 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 213, value 2. -/
theorem cell13_meet : iter 213 8646323986 = iter 213 77816915873 := by
  decide +kernel
/-- Cell 14 at j = 916: u = 11427 + 916*32768 = 30026915, B = 17295503122, arrivals 199/196. -/
theorem cell14_arrivals :
    iter 199 17295503122 = 1 ∧ iter 196 155659528097 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17295503122 ↔ P 155659528097 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17295503122 ≠ iter k 155659528097 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 916: u = 27811 + 916*131072 = 120089763, B = 69171703570, arrivals 133/198. -/
theorem cell16_arrivals :
    iter 133 69171703570 = 1 ∧ iter 198 622545332129 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69171703570 ↔ P 622545332129 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 69171703570 ≠ iter k 622545332129 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 916: u = 224419 + 916*262144 = 240348323, B = 138440634130, arrivals 202/218. -/
theorem cell17_arrivals :
    iter 202 138440634130 = 1 ∧ iter 218 1245965707169 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 138440634130 ↔ P 1245965707169 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 217, value 2. -/
theorem cell17_meet : iter 217 138440634130 = iter 217 1245965707169 := by
  decide +kernel
/-- Cell 18 at j = 916: u = 93347 + 916*524288 = 480341155, B = 276676505362, arrivals 103/103. -/
theorem cell18_arrivals :
    iter 103 276676505362 = 1 ∧ iter 103 2490088548257 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276676505362 ↔ P 2490088548257 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 92, value 227. -/
theorem cell18_meet : iter 92 276676505362 = iter 92 2490088548257 := by
  decide +kernel
/-- Cell 28 at j = 916: u = 409824419 + 916*452984832 = 415343930531, B = 239238103985938, arrivals 143/273. -/
theorem cell28_arrivals :
    iter 143 239238103985938 = 1 ∧ iter 273 2153142935873441 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239238103985938 ↔ P 2153142935873441 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 272, value 2. -/
theorem cell28_meet : iter 272 239238103985938 = iter 272 2153142935873441 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 916: [0, 1, 2, 9, 10, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1055314 ≠ iter k 9497825 ∧
    iter k 2111122 ≠ iter k 19000097 ∧
    iter k 4225042 ≠ iter k 38025377 ∧
    iter k 540667666 ≠ iter k 4866008993 ∧
    iter k 1080651538 ≠ iter k 9725863841 ∧
    iter k 17295503122 ≠ iter k 155659528097 ∧
    iter k 69171703570 ≠ iter k 622545332129 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ916
