set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2658.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2658, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2658 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2658.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2658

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










/-- Cell 0 at j = 2658: u = 0 + 2658*2 = 5316, B = 3062098, arrivals 82/82. -/
theorem cell0_arrivals :
    iter 82 3062098 = 1 ∧ iter 82 27558881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3062098 ↔ P 27558881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 61, value 821. -/
theorem cell0_meet : iter 61 3062098 = iter 61 27558881 := by
  decide +kernel
/-- Cell 1 at j = 2658: u = 1 + 2658*4 = 10633, B = 6124690, arrivals 72/110. -/
theorem cell1_arrivals :
    iter 72 6124690 = 1 ∧ iter 110 55122209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6124690 ↔ P 55122209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 109, value 2. -/
theorem cell1_meet : iter 109 6124690 = iter 109 55122209 := by
  decide +kernel
/-- Cell 2 at j = 2658: u = 7 + 2658*8 = 21271, B = 12252178, arrivals 76/111. -/
theorem cell2_arrivals :
    iter 76 12252178 = 1 ∧ iter 111 110269601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12252178 ↔ P 110269601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 12252178 ≠ iter k 110269601 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2658: u = 11 + 2658*16 = 42539, B = 24502546, arrivals 215/131. -/
theorem cell3_arrivals :
    iter 215 24502546 = 1 ∧ iter 131 220522913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24502546 ↔ P 220522913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 214, value 2. -/
theorem cell3_meet : iter 214 24502546 = iter 214 220522913 := by
  decide +kernel
/-- Cell 4 at j = 2658: u = 19 + 2658*32 = 85075, B = 49003282, arrivals 86/78. -/
theorem cell4_arrivals :
    iter 86 49003282 = 1 ∧ iter 78 441029537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49003282 ↔ P 441029537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 85, value 2. -/
theorem cell4_meet : iter 85 49003282 = iter 85 441029537 := by
  decide +kernel
/-- Cell 5 at j = 2658: u = 3 + 2658*64 = 170115, B = 97986322, arrivals 125/152. -/
theorem cell5_arrivals :
    iter 125 97986322 = 1 ∧ iter 152 881876897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 97986322 ↔ P 881876897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 97986322 ≠ iter k 881876897 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2658: u = 99 + 2658*128 = 340323, B = 196026130, arrivals 237/99. -/
theorem cell6_arrivals :
    iter 237 196026130 = 1 ∧ iter 99 1764235169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 196026130 ↔ P 1764235169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 236, value 2. -/
theorem cell6_meet : iter 236 196026130 = iter 236 1764235169 := by
  decide +kernel
/-- Cell 7 at j = 2658: u = 35 + 2658*256 = 680483, B = 391958290, arrivals 135/116. -/
theorem cell7_arrivals :
    iter 135 391958290 = 1 ∧ iter 116 3527624609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391958290 ↔ P 3527624609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 391958290 ≠ iter k 3527624609 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2658: u = 419 + 2658*512 = 1361315, B = 784117522, arrivals 82/193. -/
theorem cell8_arrivals :
    iter 82 784117522 = 1 ∧ iter 193 7057057697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 784117522 ↔ P 7057057697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 784117522 ≠ iter k 7057057697 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2658: u = 675 + 2658*1024 = 2722467, B = 1568141074, arrivals 137/221. -/
theorem cell9_arrivals :
    iter 137 1568141074 = 1 ∧ iter 221 14113269665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1568141074 ↔ P 14113269665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 220, value 2. -/
theorem cell9_meet : iter 220 1568141074 = iter 220 14113269665 := by
  decide +kernel
/-- Cell 10 at j = 2658: u = 163 + 2658*2048 = 5443747, B = 3135598354, arrivals 195/203. -/
theorem cell10_arrivals :
    iter 195 3135598354 = 1 ∧ iter 203 28220385185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3135598354 ↔ P 28220385185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 202, value 2. -/
theorem cell10_meet : iter 202 3135598354 = iter 202 28220385185 := by
  decide +kernel
/-- Cell 11 at j = 2658: u = 1187 + 2658*4096 = 10888355, B = 6271692562, arrivals 93/242. -/
theorem cell11_arrivals :
    iter 93 6271692562 = 1 ∧ iter 242 56445233057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6271692562 ↔ P 56445233057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6271692562 ≠ iter k 56445233057 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2658: u = 7331 + 2658*8192 = 21781667, B = 12546240274, arrivals 94/140. -/
theorem cell12_arrivals :
    iter 94 12546240274 = 1 ∧ iter 140 112916162465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12546240274 ↔ P 112916162465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 139, value 2. -/
theorem cell12_meet : iter 139 12546240274 = iter 139 112916162465 := by
  decide +kernel
/-- Cell 13 at j = 2658: u = 3235 + 2658*16384 = 43551907, B = 25085898514, arrivals 122/171. -/
theorem cell13_arrivals :
    iter 122 25085898514 = 1 ∧ iter 171 225773086625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25085898514 ↔ P 225773086625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25085898514 ≠ iter k 225773086625 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2658: u = 11427 + 2658*32768 = 87108771, B = 50174652178, arrivals 96/123. -/
theorem cell14_arrivals :
    iter 96 50174652178 = 1 ∧ iter 123 451571869601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50174652178 ↔ P 451571869601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 50174652178 ≠ iter k 451571869601 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2658: u = 27811 + 2658*131072 = 348417187, B = 200688299794, arrivals 125/201. -/
theorem cell16_arrivals :
    iter 125 200688299794 = 1 ∧ iter 201 1806194698145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 200688299794 ↔ P 1806194698145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 200, value 2. -/
theorem cell16_meet : iter 200 200688299794 = iter 200 1806194698145 := by
  decide +kernel
/-- Cell 17 at j = 2658: u = 224419 + 2658*262144 = 697003171, B = 401473826578, arrivals 229/183. -/
theorem cell17_arrivals :
    iter 229 401473826578 = 1 ∧ iter 183 3613264439201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 401473826578 ↔ P 3613264439201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 228, value 2. -/
theorem cell17_meet : iter 228 401473826578 = iter 228 3613264439201 := by
  decide +kernel
/-- Cell 18 at j = 2658: u = 93347 + 2658*524288 = 1393650851, B = 802742890258, arrivals 211/211. -/
theorem cell18_arrivals :
    iter 211 802742890258 = 1 ∧ iter 211 7224686012321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 802742890258 ↔ P 7224686012321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 145, value 295589. -/
theorem cell18_meet : iter 145 802742890258 = iter 145 7224686012321 := by
  decide +kernel
/-- Cell 28 at j = 2658: u = 409824419 + 2658*452984832 = 1204443507875, B = 693759460536082, arrivals 170/170. -/
theorem cell28_arrivals :
    iter 170 693759460536082 = 1 ∧ iter 170 6243835144824737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 693759460536082 ↔ P 6243835144824737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 80, value 775205678. -/
theorem cell28_meet : iter 80 693759460536082 = iter 80 6243835144824737 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2658: [2, 5, 7, 8, 11, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 12252178 ≠ iter k 110269601 ∧
    iter k 97986322 ≠ iter k 881876897 ∧
    iter k 391958290 ≠ iter k 3527624609 ∧
    iter k 784117522 ≠ iter k 7057057697 ∧
    iter k 6271692562 ≠ iter k 56445233057 ∧
    iter k 25085898514 ≠ iter k 225773086625 ∧
    iter k 50174652178 ≠ iter k 451571869601 :=
  ⟨cell2_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ2658
