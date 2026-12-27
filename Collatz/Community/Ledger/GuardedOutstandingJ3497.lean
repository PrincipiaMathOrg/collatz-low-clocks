set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3497.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3497, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3497 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3497.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3497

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










/-- Cell 0 at j = 3497: u = 0 + 3497*2 = 6994, B = 4028626, arrivals 149/141. -/
theorem cell0_arrivals :
    iter 149 4028626 = 1 ∧ iter 141 36257633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4028626 ↔ P 36257633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 148, value 2. -/
theorem cell0_meet : iter 148 4028626 = iter 148 36257633 := by
  decide +kernel
/-- Cell 1 at j = 3497: u = 1 + 3497*4 = 13989, B = 8057746, arrivals 66/69. -/
theorem cell1_arrivals :
    iter 66 8057746 = 1 ∧ iter 69 72519713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8057746 ↔ P 72519713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8057746 ≠ iter k 72519713 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3497: u = 7 + 3497*8 = 27983, B = 16118290, arrivals 143/143. -/
theorem cell2_arrivals :
    iter 143 16118290 = 1 ∧ iter 143 145064609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16118290 ↔ P 145064609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 36, value 272612. -/
theorem cell2_meet : iter 36 16118290 = iter 36 145064609 := by
  decide +kernel
/-- Cell 3 at j = 3497: u = 11 + 3497*16 = 55963, B = 32234770, arrivals 144/68. -/
theorem cell3_arrivals :
    iter 144 32234770 = 1 ∧ iter 68 290112929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32234770 ↔ P 290112929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 32234770 = iter 143 290112929 := by
  decide +kernel
/-- Cell 4 at j = 3497: u = 19 + 3497*32 = 111923, B = 64467730, arrivals 99/134. -/
theorem cell4_arrivals :
    iter 99 64467730 = 1 ∧ iter 134 580209569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64467730 ↔ P 580209569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 64467730 ≠ iter k 580209569 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3497: u = 3 + 3497*64 = 223811, B = 128915218, arrivals 211/211. -/
theorem cell5_arrivals :
    iter 211 128915218 = 1 ∧ iter 211 1160236961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128915218 ↔ P 1160236961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 51, value 11787239. -/
theorem cell5_meet : iter 51 128915218 = iter 51 1160236961 := by
  decide +kernel
/-- Cell 6 at j = 3497: u = 99 + 3497*128 = 447715, B = 257883922, arrivals 109/109. -/
theorem cell6_arrivals :
    iter 109 257883922 = 1 ∧ iter 109 2320955297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257883922 ↔ P 2320955297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 21, value 65350577. -/
theorem cell6_meet : iter 21 257883922 = iter 21 2320955297 := by
  decide +kernel
/-- Cell 7 at j = 3497: u = 35 + 3497*256 = 895267, B = 515673874, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 515673874 = 1 ∧ iter 137 4641064865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515673874 ↔ P 4641064865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 77438423. -/
theorem cell7_meet : iter 17 515673874 = iter 17 4641064865 := by
  decide +kernel
/-- Cell 8 at j = 3497: u = 419 + 3497*512 = 1790883, B = 1031548690, arrivals 195/195. -/
theorem cell8_arrivals :
    iter 195 1031548690 = 1 ∧ iter 195 9283938209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1031548690 ↔ P 9283938209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 58090133. -/
theorem cell8_meet : iter 20 1031548690 = iter 20 9283938209 := by
  decide +kernel
/-- Cell 9 at j = 3497: u = 675 + 3497*1024 = 3581603, B = 2063003410, arrivals 215/215. -/
theorem cell9_arrivals :
    iter 215 2063003410 = 1 ∧ iter 215 18567030689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2063003410 ↔ P 18567030689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 58087487. -/
theorem cell9_meet : iter 21 2063003410 = iter 21 18567030689 := by
  decide +kernel
/-- Cell 10 at j = 3497: u = 163 + 3497*2048 = 7162019, B = 4125323026, arrivals 113/178. -/
theorem cell10_arrivals :
    iter 113 4125323026 = 1 ∧ iter 178 37127907233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4125323026 ↔ P 37127907233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4125323026 ≠ iter k 37127907233 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3497: u = 1187 + 3497*4096 = 14324899, B = 8251141906, arrivals 141/141. -/
theorem cell11_arrivals :
    iter 141 8251141906 = 1 ∧ iter 141 74260277153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8251141906 ↔ P 74260277153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 98012279. -/
theorem cell11_meet : iter 27 8251141906 = iter 27 74260277153 := by
  decide +kernel
/-- Cell 12 at j = 3497: u = 7331 + 3497*8192 = 28654755, B = 16505138962, arrivals 161/142. -/
theorem cell12_arrivals :
    iter 161 16505138962 = 1 ∧ iter 142 148546250657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16505138962 ↔ P 148546250657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16505138962 ≠ iter k 148546250657 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3497: u = 3235 + 3497*16384 = 57298083, B = 33003695890, arrivals 81/127. -/
theorem cell13_arrivals :
    iter 81 33003695890 = 1 ∧ iter 127 297033263009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33003695890 ↔ P 297033263009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 126, value 2. -/
theorem cell13_meet : iter 126 33003695890 = iter 126 297033263009 := by
  decide +kernel
/-- Cell 14 at j = 3497: u = 11427 + 3497*32768 = 114601123, B = 66010246930, arrivals 155/155. -/
theorem cell14_arrivals :
    iter 155 66010246930 = 1 ∧ iter 155 594092222369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66010246930 ↔ P 594092222369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 37, value 186073319. -/
theorem cell14_meet : iter 37 66010246930 = iter 37 594092222369 := by
  decide +kernel
/-- Cell 16 at j = 3497: u = 27811 + 3497*131072 = 458386595, B = 264030678802, arrivals 222/222. -/
theorem cell16_arrivals :
    iter 222 264030678802 = 1 ∧ iter 222 2376276109217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264030678802 ↔ P 2376276109217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 7359059. -/
theorem cell16_meet : iter 50 264030678802 = iter 50 2376276109217 := by
  decide +kernel
/-- Cell 17 at j = 3497: u = 224419 + 3497*262144 = 916941987, B = 528158584594, arrivals 185/147. -/
theorem cell17_arrivals :
    iter 185 528158584594 = 1 ∧ iter 147 4753427261345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528158584594 ↔ P 4753427261345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 184, value 2. -/
theorem cell17_meet : iter 184 528158584594 = iter 184 4753427261345 := by
  decide +kernel
/-- Cell 18 at j = 3497: u = 93347 + 3497*524288 = 1833528483, B = 1056112406290, arrivals 197/270. -/
theorem cell18_arrivals :
    iter 197 1056112406290 = 1 ∧ iter 270 9505011656609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1056112406290 ↔ P 9505011656609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1056112406290 ≠ iter k 9505011656609 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3497: u = 409824419 + 3497*452984832 = 1584497781923, B = 912670722387730, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 912670722387730 = 1 ∧ iter 199 8214036501489569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 912670722387730 ↔ P 8214036501489569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 37, value 285854053448. -/
theorem cell28_meet : iter 37 912670722387730 = iter 37 8214036501489569 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3497: [1, 4, 10, 12, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8057746 ≠ iter k 72519713 ∧
    iter k 64467730 ≠ iter k 580209569 ∧
    iter k 4125323026 ≠ iter k 37127907233 ∧
    iter k 16505138962 ≠ iter k 148546250657 ∧
    iter k 1056112406290 ≠ iter k 9505011656609 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell10_never_meet k, cell12_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3497
