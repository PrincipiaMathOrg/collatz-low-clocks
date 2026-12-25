set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1649.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1649, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1649 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1649.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1649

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










/-- Cell 0 at j = 1649: u = 0 + 1649*2 = 3298, B = 1899730, arrivals 70/159. -/
theorem cell0_arrivals :
    iter 70 1899730 = 1 ∧ iter 159 17097569 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1899730 ↔ P 17097569 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1899730 ≠ iter k 17097569 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1649: u = 1 + 1649*4 = 6597, B = 3799954, arrivals 60/103. -/
theorem cell1_arrivals :
    iter 60 3799954 = 1 ∧ iter 103 34199585 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3799954 ↔ P 34199585 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3799954 ≠ iter k 34199585 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1649: u = 7 + 1649*8 = 13199, B = 7602706, arrivals 199/88. -/
theorem cell2_arrivals :
    iter 199 7602706 = 1 ∧ iter 88 68424353 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7602706 ↔ P 68424353 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7602706 ≠ iter k 68424353 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1649: u = 11 + 1649*16 = 26395, B = 15203602, arrivals 73/89. -/
theorem cell3_arrivals :
    iter 73 15203602 = 1 ∧ iter 89 136832417 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15203602 ↔ P 136832417 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 88, value 2. -/
theorem cell3_meet : iter 88 15203602 = iter 88 136832417 := by
  decide +kernel
/-- Cell 4 at j = 1649: u = 19 + 1649*32 = 52787, B = 30405394, arrivals 163/155. -/
theorem cell4_arrivals :
    iter 163 30405394 = 1 ∧ iter 155 273648545 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30405394 ↔ P 273648545 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 162, value 2. -/
theorem cell4_meet : iter 162 30405394 = iter 162 273648545 := by
  decide +kernel
/-- Cell 5 at j = 1649: u = 3 + 1649*64 = 105539, B = 60790546, arrivals 191/191. -/
theorem cell5_arrivals :
    iter 191 60790546 = 1 ∧ iter 191 547114913 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60790546 ↔ P 547114913 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 26, value 12997955. -/
theorem cell5_meet : iter 26 60790546 = iter 26 547114913 := by
  decide +kernel
/-- Cell 6 at j = 1649: u = 99 + 1649*128 = 211171, B = 121634578, arrivals 146/157. -/
theorem cell6_arrivals :
    iter 146 121634578 = 1 ∧ iter 157 1094711201 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 121634578 ↔ P 1094711201 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 121634578 ≠ iter k 1094711201 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1649: u = 35 + 1649*256 = 422179, B = 243175186, arrivals 101/101. -/
theorem cell7_arrivals :
    iter 101 243175186 = 1 ∧ iter 101 2188576673 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243175186 ↔ P 2188576673 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 36517466. -/
theorem cell7_meet : iter 17 243175186 = iter 17 2188576673 := by
  decide +kernel
/-- Cell 8 at j = 1649: u = 419 + 1649*512 = 844707, B = 486551314, arrivals 205/205. -/
theorem cell8_arrivals :
    iter 205 486551314 = 1 ∧ iter 205 4378961825 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486551314 ↔ P 4378961825 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 41099123. -/
theorem cell8_meet : iter 21 486551314 = iter 21 4378961825 := by
  decide +kernel
/-- Cell 9 at j = 1649: u = 675 + 1649*1024 = 1689251, B = 973008658, arrivals 168/168. -/
theorem cell9_arrivals :
    iter 168 973008658 = 1 ∧ iter 168 8757077921 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 973008658 ↔ P 8757077921 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 41095154. -/
theorem cell9_meet : iter 22 973008658 = iter 22 8757077921 := by
  decide +kernel
/-- Cell 10 at j = 1649: u = 163 + 1649*2048 = 3377315, B = 1945333522, arrivals 164/112. -/
theorem cell10_arrivals :
    iter 164 1945333522 = 1 ∧ iter 112 17508001697 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1945333522 ↔ P 17508001697 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 163, value 2. -/
theorem cell10_meet : iter 163 1945333522 = iter 163 17508001697 := by
  decide +kernel
/-- Cell 11 at j = 1649: u = 1187 + 1649*4096 = 6755491, B = 3891162898, arrivals 197/197. -/
theorem cell11_arrivals :
    iter 197 3891162898 = 1 ∧ iter 197 35020466081 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3891162898 ↔ P 35020466081 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 95, value 23510. -/
theorem cell11_meet : iter 95 3891162898 = iter 95 35020466081 := by
  decide +kernel
/-- Cell 12 at j = 1649: u = 7331 + 1649*8192 = 13515939, B = 7785180946, arrivals 209/152. -/
theorem cell12_arrivals :
    iter 209 7785180946 = 1 ∧ iter 152 70066628513 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7785180946 ↔ P 70066628513 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 7785180946 ≠ iter k 70066628513 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1649: u = 3235 + 1649*16384 = 27020451, B = 15563779858, arrivals 137/172. -/
theorem cell13_arrivals :
    iter 137 15563779858 = 1 ∧ iter 172 140074018721 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15563779858 ↔ P 140074018721 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 15563779858 ≠ iter k 140074018721 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1649: u = 11427 + 1649*32768 = 54045859, B = 31130414866, arrivals 200/138. -/
theorem cell14_arrivals :
    iter 200 31130414866 = 1 ∧ iter 138 280173733793 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31130414866 ↔ P 280173733793 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 199, value 2. -/
theorem cell14_meet : iter 199 31130414866 = iter 199 280173733793 := by
  decide +kernel
/-- Cell 16 at j = 1649: u = 27811 + 1649*131072 = 216165539, B = 124511350546, arrivals 118/170. -/
theorem cell16_arrivals :
    iter 118 124511350546 = 1 ∧ iter 170 1120602154913 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124511350546 ↔ P 1120602154913 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 169, value 2. -/
theorem cell16_meet : iter 169 124511350546 = iter 169 1120602154913 := by
  decide +kernel
/-- Cell 17 at j = 1649: u = 224419 + 1649*262144 = 432499875, B = 249119928082, arrivals 103/119. -/
theorem cell17_arrivals :
    iter 103 249119928082 = 1 ∧ iter 119 2242079352737 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 249119928082 ↔ P 2242079352737 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 118, value 2. -/
theorem cell17_meet : iter 118 249119928082 = iter 118 2242079352737 := by
  decide +kernel
/-- Cell 18 at j = 1649: u = 93347 + 1649*524288 = 864644259, B = 498035093266, arrivals 142/204. -/
theorem cell18_arrivals :
    iter 142 498035093266 = 1 ∧ iter 204 4482315839393 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 498035093266 ↔ P 4482315839393 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 203, value 2. -/
theorem cell18_meet : iter 203 498035093266 = iter 203 4482315839393 := by
  decide +kernel
/-- Cell 28 at j = 1649: u = 409824419 + 1649*452984832 = 747381812387, B = 430491923934994, arrivals 193/193. -/
theorem cell28_arrivals :
    iter 193 430491923934994 = 1 ∧ iter 193 3874427315414945 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 430491923934994 ↔ P 3874427315414945 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 67416352040. -/
theorem cell28_meet : iter 38 430491923934994 = iter 38 3874427315414945 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 1649: [0, 1, 2, 6, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1899730 ≠ iter k 17097569 ∧
    iter k 3799954 ≠ iter k 34199585 ∧
    iter k 7602706 ≠ iter k 68424353 ∧
    iter k 121634578 ≠ iter k 1094711201 ∧
    iter k 7785180946 ≠ iter k 70066628513 ∧
    iter k 15563779858 ≠ iter k 140074018721 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell6_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ1649
