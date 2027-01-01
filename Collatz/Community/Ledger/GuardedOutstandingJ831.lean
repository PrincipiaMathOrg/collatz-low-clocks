set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 831.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 831, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 831 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 831.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ831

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










/-- Cell 0 at j = 831: u = 0 + 831*2 = 1662, B = 957394, arrivals 82/82. -/
theorem cell0_arrivals :
    iter 82 957394 = 1 ∧ iter 82 8616545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 957394 ↔ P 8616545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 30, value 115148. -/
theorem cell0_meet : iter 30 957394 = iter 30 8616545 := by
  decide +kernel
/-- Cell 1 at j = 831: u = 1 + 831*4 = 3325, B = 1915282, arrivals 83/83. -/
theorem cell1_arrivals :
    iter 83 1915282 = 1 ∧ iter 83 17237537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1915282 ↔ P 17237537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 60, value 344. -/
theorem cell1_meet : iter 60 1915282 = iter 60 17237537 := by
  decide +kernel
/-- Cell 2 at j = 831: u = 7 + 831*8 = 6655, B = 3833362, arrivals 160/84. -/
theorem cell2_arrivals :
    iter 160 3833362 = 1 ∧ iter 84 34500257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3833362 ↔ P 34500257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 159, value 2. -/
theorem cell2_meet : iter 159 3833362 = iter 159 34500257 := by
  decide +kernel
/-- Cell 3 at j = 831: u = 11 + 831*16 = 13307, B = 7664914, arrivals 169/142. -/
theorem cell3_arrivals :
    iter 169 7664914 = 1 ∧ iter 142 68984225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7664914 ↔ P 68984225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7664914 ≠ iter k 68984225 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 831: u = 19 + 831*32 = 26611, B = 15328018, arrivals 124/162. -/
theorem cell4_arrivals :
    iter 124 15328018 = 1 ∧ iter 162 137952161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15328018 ↔ P 137952161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 15328018 = iter 161 137952161 := by
  decide +kernel
/-- Cell 5 at j = 831: u = 3 + 831*64 = 53187, B = 30635794, arrivals 87/125. -/
theorem cell5_arrivals :
    iter 87 30635794 = 1 ∧ iter 125 275722145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30635794 ↔ P 275722145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 124, value 2. -/
theorem cell5_meet : iter 124 30635794 = iter 124 275722145 := by
  decide +kernel
/-- Cell 6 at j = 831: u = 99 + 831*128 = 106467, B = 61325074, arrivals 126/80. -/
theorem cell6_arrivals :
    iter 126 61325074 = 1 ∧ iter 80 551925665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61325074 ↔ P 551925665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 125, value 2. -/
theorem cell6_meet : iter 125 61325074 = iter 125 551925665 := by
  decide +kernel
/-- Cell 7 at j = 831: u = 35 + 831*256 = 212771, B = 122556178, arrivals 89/89. -/
theorem cell7_arrivals :
    iter 89 122556178 = 1 ∧ iter 89 1103005601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122556178 ↔ P 1103005601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 27606278. -/
theorem cell7_meet : iter 18 122556178 = iter 18 1103005601 := by
  decide +kernel
/-- Cell 8 at j = 831: u = 419 + 831*512 = 425891, B = 245313298, arrivals 93/166. -/
theorem cell8_arrivals :
    iter 93 245313298 = 1 ∧ iter 166 2207819681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245313298 ↔ P 2207819681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 245313298 ≠ iter k 2207819681 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 831: u = 675 + 831*1024 = 851619, B = 490532626, arrivals 129/129. -/
theorem cell9_arrivals :
    iter 129 490532626 = 1 ∧ iter 129 4414793633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490532626 ↔ P 4414793633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 36, value 8296445. -/
theorem cell9_meet : iter 36 490532626 = iter 36 4414793633 := by
  decide +kernel
/-- Cell 10 at j = 831: u = 163 + 831*2048 = 1702051, B = 980381458, arrivals 84/84. -/
theorem cell10_arrivals :
    iter 84 980381458 = 1 ∧ iter 84 8823433121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 980381458 ↔ P 8823433121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 46, value 437204. -/
theorem cell10_meet : iter 46 980381458 = iter 46 8823433121 := by
  decide +kernel
/-- Cell 11 at j = 831: u = 1187 + 831*4096 = 3404963, B = 1961258770, arrivals 93/123. -/
theorem cell11_arrivals :
    iter 93 1961258770 = 1 ∧ iter 123 17651328929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1961258770 ↔ P 17651328929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 122, value 2. -/
theorem cell11_meet : iter 122 1961258770 = iter 122 17651328929 := by
  decide +kernel
/-- Cell 12 at j = 831: u = 7331 + 831*8192 = 6814883, B = 3925372690, arrivals 162/162. -/
theorem cell12_arrivals :
    iter 162 3925372690 = 1 ∧ iter 162 35328354209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3925372690 ↔ P 35328354209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 71, value 249527. -/
theorem cell12_meet : iter 71 3925372690 = iter 71 35328354209 := by
  decide +kernel
/-- Cell 13 at j = 831: u = 3235 + 831*16384 = 13618339, B = 7844163346, arrivals 152/217. -/
theorem cell13_arrivals :
    iter 152 7844163346 = 1 ∧ iter 217 70597470113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7844163346 ↔ P 70597470113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7844163346 ≠ iter k 70597470113 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 831: u = 11427 + 831*32768 = 27241635, B = 15691181842, arrivals 99/164. -/
theorem cell14_arrivals :
    iter 99 15691181842 = 1 ∧ iter 164 141220636577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15691181842 ↔ P 141220636577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 15691181842 ≠ iter k 141220636577 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 831: u = 27811 + 831*131072 = 108948643, B = 62754418450, arrivals 128/128. -/
theorem cell16_arrivals :
    iter 128 62754418450 = 1 ∧ iter 128 564789766049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62754418450 ↔ P 564789766049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 80, value 23375. -/
theorem cell16_meet : iter 80 62754418450 = iter 80 564789766049 := by
  decide +kernel
/-- Cell 17 at j = 831: u = 224419 + 831*262144 = 218066083, B = 125606063890, arrivals 175/213. -/
theorem cell17_arrivals :
    iter 175 125606063890 = 1 ∧ iter 213 1130454575009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125606063890 ↔ P 1130454575009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 212, value 2. -/
theorem cell17_meet : iter 212 125606063890 = iter 212 1130454575009 := by
  decide +kernel
/-- Cell 18 at j = 831: u = 93347 + 831*524288 = 435776675, B = 251007364882, arrivals 152/233. -/
theorem cell18_arrivals :
    iter 152 251007364882 = 1 ∧ iter 233 2259066283937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251007364882 ↔ P 2259066283937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 251007364882 ≠ iter k 2259066283937 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 831: u = 409824419 + 831*452984832 = 376840219811, B = 217059966611218, arrivals 227/173. -/
theorem cell28_arrivals :
    iter 227 217059966611218 = 1 ∧ iter 173 1953539699500961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217059966611218 ↔ P 1953539699500961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 226, value 2. -/
theorem cell28_meet : iter 226 217059966611218 = iter 226 1953539699500961 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 831: [3, 8, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7664914 ≠ iter k 68984225 ∧
    iter k 245313298 ≠ iter k 2207819681 ∧
    iter k 7844163346 ≠ iter k 70597470113 ∧
    iter k 15691181842 ≠ iter k 141220636577 ∧
    iter k 251007364882 ≠ iter k 2259066283937 :=
  ⟨cell3_never_meet k, cell8_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ831
