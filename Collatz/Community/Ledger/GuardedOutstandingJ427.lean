set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 427.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 427, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 427 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 427.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ427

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










/-- Cell 0 at j = 427: u = 0 + 427*2 = 854, B = 491986, arrivals 92/95. -/
theorem cell0_arrivals :
    iter 92 491986 = 1 ∧ iter 95 4427873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491986 ↔ P 4427873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 491986 ≠ iter k 4427873 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 427: u = 1 + 427*4 = 1709, B = 984466, arrivals 120/120. -/
theorem cell1_arrivals :
    iter 120 984466 = 1 ∧ iter 120 8860193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 984466 ↔ P 8860193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 44, value 587. -/
theorem cell1_meet : iter 44 984466 = iter 44 8860193 := by
  decide +kernel
/-- Cell 2 at j = 427: u = 7 + 427*8 = 3423, B = 1971730, arrivals 140/140. -/
theorem cell2_arrivals :
    iter 140 1971730 = 1 ∧ iter 140 17745569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1971730 ↔ P 17745569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 46, value 2639. -/
theorem cell2_meet : iter 46 1971730 = iter 46 17745569 := by
  decide +kernel
/-- Cell 3 at j = 427: u = 11 + 427*16 = 6843, B = 3941650, arrivals 122/76. -/
theorem cell3_arrivals :
    iter 122 3941650 = 1 ∧ iter 76 35474849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3941650 ↔ P 35474849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 121, value 2. -/
theorem cell3_meet : iter 121 3941650 = iter 121 35474849 := by
  decide +kernel
/-- Cell 4 at j = 427: u = 19 + 427*32 = 13683, B = 7881490, arrivals 99/183. -/
theorem cell4_arrivals :
    iter 99 7881490 = 1 ∧ iter 183 70933409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7881490 ↔ P 70933409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 182, value 2. -/
theorem cell4_meet : iter 182 7881490 = iter 182 70933409 := by
  decide +kernel
/-- Cell 5 at j = 427: u = 3 + 427*64 = 27331, B = 15742738, arrivals 100/78. -/
theorem cell5_arrivals :
    iter 100 15742738 = 1 ∧ iter 78 141684641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15742738 ↔ P 141684641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 99, value 2. -/
theorem cell5_meet : iter 99 15742738 = iter 99 141684641 := by
  decide +kernel
/-- Cell 6 at j = 427: u = 99 + 427*128 = 54755, B = 31538962, arrivals 117/144. -/
theorem cell6_arrivals :
    iter 117 31538962 = 1 ∧ iter 144 283850657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31538962 ↔ P 283850657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 31538962 ≠ iter k 283850657 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 427: u = 35 + 427*256 = 109347, B = 62983954, arrivals 88/88. -/
theorem cell7_arrivals :
    iter 88 62983954 = 1 ∧ iter 88 566855585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62983954 ↔ P 566855585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 20, value 31921634. -/
theorem cell7_meet : iter 20 62983954 = iter 20 566855585 := by
  decide +kernel
/-- Cell 8 at j = 427: u = 419 + 427*512 = 219043, B = 126168850, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 126168850 = 1 ∧ iter 103 1135519649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126168850 ↔ P 1135519649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 49, value 63299. -/
theorem cell8_meet : iter 49 126168850 = iter 49 1135519649 := by
  decide +kernel
/-- Cell 9 at j = 427: u = 675 + 427*1024 = 437923, B = 252243730, arrivals 82/128. -/
theorem cell9_arrivals :
    iter 82 252243730 = 1 ∧ iter 128 2270193569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252243730 ↔ P 2270193569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 127, value 2. -/
theorem cell9_meet : iter 127 252243730 = iter 127 2270193569 := by
  decide +kernel
/-- Cell 10 at j = 427: u = 163 + 427*2048 = 874659, B = 503803666, arrivals 175/83. -/
theorem cell10_arrivals :
    iter 175 503803666 = 1 ∧ iter 83 4534232993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503803666 ↔ P 4534232993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 174, value 2. -/
theorem cell10_meet : iter 174 503803666 = iter 174 4534232993 := by
  decide +kernel
/-- Cell 11 at j = 427: u = 1187 + 427*4096 = 1750179, B = 1008103186, arrivals 176/138. -/
theorem cell11_arrivals :
    iter 176 1008103186 = 1 ∧ iter 138 9072928673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1008103186 ↔ P 9072928673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 175, value 2. -/
theorem cell11_meet : iter 175 1008103186 = iter 175 9072928673 := by
  decide +kernel
/-- Cell 12 at j = 427: u = 7331 + 427*8192 = 3505315, B = 2019061522, arrivals 169/223. -/
theorem cell12_arrivals :
    iter 169 2019061522 = 1 ∧ iter 223 18171553697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2019061522 ↔ P 18171553697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 222, value 2. -/
theorem cell12_meet : iter 222 2019061522 = iter 222 18171553697 := by
  decide +kernel
/-- Cell 13 at j = 427: u = 3235 + 427*16384 = 6999203, B = 4031541010, arrivals 189/86. -/
theorem cell13_arrivals :
    iter 189 4031541010 = 1 ∧ iter 86 36283869089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4031541010 ↔ P 36283869089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 4031541010 ≠ iter k 36283869089 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 427: u = 11427 + 427*32768 = 14003363, B = 8065937170, arrivals 114/125. -/
theorem cell14_arrivals :
    iter 114 8065937170 = 1 ∧ iter 125 72593434529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8065937170 ↔ P 72593434529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 8065937170 ≠ iter k 72593434529 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 427: u = 27811 + 427*131072 = 55995555, B = 32253439762, arrivals 143/143. -/
theorem cell16_arrivals :
    iter 143 32253439762 = 1 ∧ iter 143 290280957857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32253439762 ↔ P 290280957857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 68, value 1822466. -/
theorem cell16_meet : iter 68 32253439762 = iter 68 290280957857 := by
  decide +kernel
/-- Cell 17 at j = 427: u = 224419 + 427*262144 = 112159907, B = 64604106514, arrivals 128/144. -/
theorem cell17_arrivals :
    iter 128 64604106514 = 1 ∧ iter 144 581436958625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64604106514 ↔ P 581436958625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 143, value 2. -/
theorem cell17_meet : iter 143 64604106514 = iter 143 581436958625 := by
  decide +kernel
/-- Cell 18 at j = 427: u = 93347 + 427*524288 = 223964323, B = 129003450130, arrivals 99/113. -/
theorem cell18_arrivals :
    iter 99 129003450130 = 1 ∧ iter 113 1161031051169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129003450130 ↔ P 1161031051169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 112, value 2. -/
theorem cell18_meet : iter 112 129003450130 = iter 112 1161031051169 := by
  decide +kernel
/-- Cell 28 at j = 427: u = 409824419 + 427*452984832 = 193834347683, B = 111648584265490, arrivals 180/180. -/
theorem cell28_arrivals :
    iter 180 111648584265490 = 1 ∧ iter 180 1004837258389409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111648584265490 ↔ P 1004837258389409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 39, value 26226764696. -/
theorem cell28_meet : iter 39 111648584265490 = iter 39 1004837258389409 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 427: [0, 6, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 491986 ≠ iter k 4427873 ∧
    iter k 31538962 ≠ iter k 283850657 ∧
    iter k 4031541010 ≠ iter k 36283869089 ∧
    iter k 8065937170 ≠ iter k 72593434529 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ427
