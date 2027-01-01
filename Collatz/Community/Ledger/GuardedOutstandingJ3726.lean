set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3726.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3726, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3726 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3726.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3726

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










/-- Cell 0 at j = 3726: u = 0 + 3726*2 = 7452, B = 4292434, arrivals 103/103. -/
theorem cell0_arrivals :
    iter 103 4292434 = 1 ∧ iter 103 38631905 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4292434 ↔ P 38631905 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 33, value 580790. -/
theorem cell0_meet : iter 33 4292434 = iter 33 38631905 := by
  decide +kernel
/-- Cell 1 at j = 3726: u = 1 + 3726*4 = 14905, B = 8585362, arrivals 158/85. -/
theorem cell1_arrivals :
    iter 158 8585362 = 1 ∧ iter 85 77268257 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8585362 ↔ P 77268257 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8585362 ≠ iter k 77268257 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3726: u = 7 + 3726*8 = 29815, B = 17173522, arrivals 105/140. -/
theorem cell2_arrivals :
    iter 105 17173522 = 1 ∧ iter 140 154561697 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17173522 ↔ P 154561697 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17173522 ≠ iter k 154561697 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3726: u = 11 + 3726*16 = 59627, B = 34345234, arrivals 179/160. -/
theorem cell3_arrivals :
    iter 179 34345234 = 1 ∧ iter 160 309107105 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34345234 ↔ P 309107105 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 34345234 ≠ iter k 309107105 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3726: u = 19 + 3726*32 = 119251, B = 68688658, arrivals 107/199. -/
theorem cell4_arrivals :
    iter 107 68688658 = 1 ∧ iter 199 618197921 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 68688658 ↔ P 618197921 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 198, value 2. -/
theorem cell4_meet : iter 198 68688658 = iter 198 618197921 := by
  decide +kernel
/-- Cell 5 at j = 3726: u = 3 + 3726*64 = 238467, B = 137357074, arrivals 116/108. -/
theorem cell5_arrivals :
    iter 116 137357074 = 1 ∧ iter 108 1236213665 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 137357074 ↔ P 1236213665 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 115, value 2. -/
theorem cell5_meet : iter 115 137357074 = iter 115 1236213665 := by
  decide +kernel
/-- Cell 6 at j = 3726: u = 99 + 3726*128 = 477027, B = 274767634, arrivals 106/144. -/
theorem cell6_arrivals :
    iter 106 274767634 = 1 ∧ iter 144 2472908705 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 274767634 ↔ P 2472908705 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 143, value 2. -/
theorem cell6_meet : iter 143 274767634 = iter 143 2472908705 := by
  decide +kernel
/-- Cell 7 at j = 3726: u = 35 + 3726*256 = 953891, B = 549441298, arrivals 91/91. -/
theorem cell7_arrivals :
    iter 91 549441298 = 1 ∧ iter 91 4944971681 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 549441298 ↔ P 4944971681 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 23, value 11602865. -/
theorem cell7_meet : iter 23 549441298 = iter 23 4944971681 := by
  decide +kernel
/-- Cell 8 at j = 3726: u = 419 + 3726*512 = 1908131, B = 1099083538, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 1099083538 = 1 ∧ iter 157 9891751841 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1099083538 ↔ P 9891751841 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 123786515. -/
theorem cell8_meet : iter 19 1099083538 = iter 19 9891751841 := by
  decide +kernel
/-- Cell 9 at j = 3726: u = 675 + 3726*1024 = 3816099, B = 2198073106, arrivals 223/223. -/
theorem cell9_arrivals :
    iter 223 2198073106 = 1 ∧ iter 223 19782657953 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2198073106 ↔ P 19782657953 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 70, value 7545212. -/
theorem cell9_meet : iter 70 2198073106 = iter 70 19782657953 := by
  decide +kernel
/-- Cell 10 at j = 3726: u = 163 + 3726*2048 = 7631011, B = 4395462418, arrivals 94/205. -/
theorem cell10_arrivals :
    iter 94 4395462418 = 1 ∧ iter 205 39559161761 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4395462418 ↔ P 39559161761 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4395462418 ≠ iter k 39559161761 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3726: u = 1187 + 3726*4096 = 15262883, B = 8791420690, arrivals 149/214. -/
theorem cell11_arrivals :
    iter 149 8791420690 = 1 ∧ iter 214 79122786209 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8791420690 ↔ P 79122786209 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8791420690 ≠ iter k 79122786209 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3726: u = 7331 + 3726*8192 = 30530723, B = 17585696530, arrivals 115/150. -/
theorem cell12_arrivals :
    iter 115 17585696530 = 1 ∧ iter 150 158271268769 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17585696530 ↔ P 158271268769 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17585696530 ≠ iter k 158271268769 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3726: u = 3235 + 3726*16384 = 61050019, B = 35164811026, arrivals 113/178. -/
theorem cell13_arrivals :
    iter 113 35164811026 = 1 ∧ iter 178 316483299233 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35164811026 ↔ P 316483299233 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 35164811026 ≠ iter k 316483299233 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3726: u = 11427 + 3726*32768 = 122104995, B = 70332477202, arrivals 171/209. -/
theorem cell14_arrivals :
    iter 171 70332477202 = 1 ∧ iter 209 632992294817 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70332477202 ↔ P 632992294817 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 70332477202 = iter 208 632992294817 := by
  decide +kernel
/-- Cell 16 at j = 3726: u = 27811 + 3726*131072 = 488402083, B = 281319599890, arrivals 157/165. -/
theorem cell16_arrivals :
    iter 157 281319599890 = 1 ∧ iter 165 2531876399009 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 281319599890 ↔ P 2531876399009 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 164, value 2. -/
theorem cell16_meet : iter 164 281319599890 = iter 164 2531876399009 := by
  decide +kernel
/-- Cell 17 at j = 3726: u = 224419 + 3726*262144 = 976972963, B = 562736426770, arrivals 166/155. -/
theorem cell17_arrivals :
    iter 166 562736426770 = 1 ∧ iter 155 5064627840929 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 562736426770 ↔ P 5064627840929 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 562736426770 ≠ iter k 5064627840929 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3726: u = 93347 + 3726*524288 = 1953590435, B = 1125268090642, arrivals 121/167. -/
theorem cell18_arrivals :
    iter 121 1125268090642 = 1 ∧ iter 167 10127412815777 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1125268090642 ↔ P 10127412815777 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 166, value 2. -/
theorem cell18_meet : iter 166 1125268090642 = iter 166 10127412815777 := by
  decide +kernel
/-- Cell 28 at j = 3726: u = 409824419 + 3726*452984832 = 1688231308451, B = 972421233667858, arrivals 199/264. -/
theorem cell28_arrivals :
    iter 199 972421233667858 = 1 ∧ iter 264 8751791103010721 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 972421233667858 ↔ P 8751791103010721 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 972421233667858 ≠ iter k 8751791103010721 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3726: [1, 2, 3, 10, 11, 12, 13, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8585362 ≠ iter k 77268257 ∧
    iter k 17173522 ≠ iter k 154561697 ∧
    iter k 34345234 ≠ iter k 309107105 ∧
    iter k 4395462418 ≠ iter k 39559161761 ∧
    iter k 8791420690 ≠ iter k 79122786209 ∧
    iter k 17585696530 ≠ iter k 158271268769 ∧
    iter k 35164811026 ≠ iter k 316483299233 ∧
    iter k 562736426770 ≠ iter k 5064627840929 ∧
    iter k 972421233667858 ≠ iter k 8751791103010721 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3726
