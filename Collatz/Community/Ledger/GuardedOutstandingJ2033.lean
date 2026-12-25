set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2033.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2033, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2033 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2033.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2033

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










/-- Cell 0 at j = 2033: u = 0 + 2033*2 = 4066, B = 2342098, arrivals 118/88. -/
theorem cell0_arrivals :
    iter 118 2342098 = 1 ∧ iter 88 21078881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2342098 ↔ P 21078881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 117, value 2. -/
theorem cell0_meet : iter 117 2342098 = iter 117 21078881 := by
  decide +kernel
/-- Cell 1 at j = 2033: u = 1 + 2033*4 = 8133, B = 4684690, arrivals 127/127. -/
theorem cell1_arrivals :
    iter 127 4684690 = 1 ∧ iter 127 42162209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4684690 ↔ P 42162209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 61, value 47. -/
theorem cell1_meet : iter 61 4684690 = iter 61 42162209 := by
  decide +kernel
/-- Cell 2 at j = 2033: u = 7 + 2033*8 = 16271, B = 9372178, arrivals 71/71. -/
theorem cell2_arrivals :
    iter 71 9372178 = 1 ∧ iter 71 84349601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9372178 ↔ P 84349601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 26, value 667973. -/
theorem cell2_meet : iter 26 9372178 = iter 26 84349601 := by
  decide +kernel
/-- Cell 3 at j = 2033: u = 11 + 2033*16 = 32539, B = 18742546, arrivals 72/105. -/
theorem cell3_arrivals :
    iter 72 18742546 = 1 ∧ iter 105 168682913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18742546 ↔ P 168682913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18742546 ≠ iter k 168682913 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2033: u = 19 + 2033*32 = 65075, B = 37483282, arrivals 138/138. -/
theorem cell4_arrivals :
    iter 138 37483282 = 1 ∧ iter 138 337349537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37483282 ↔ P 337349537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 52, value 5140874. -/
theorem cell4_meet : iter 52 37483282 = iter 52 337349537 := by
  decide +kernel
/-- Cell 5 at j = 2033: u = 3 + 2033*64 = 130115, B = 74946322, arrivals 234/139. -/
theorem cell5_arrivals :
    iter 234 74946322 = 1 ∧ iter 139 674516897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74946322 ↔ P 674516897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 74946322 ≠ iter k 674516897 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2033: u = 99 + 2033*128 = 260323, B = 149946130, arrivals 113/216. -/
theorem cell6_arrivals :
    iter 113 149946130 = 1 ∧ iter 216 1349515169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149946130 ↔ P 1349515169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 149946130 ≠ iter k 1349515169 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2033: u = 35 + 2033*256 = 520483, B = 299798290, arrivals 133/133. -/
theorem cell7_arrivals :
    iter 133 299798290 = 1 ∧ iter 133 2698184609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299798290 ↔ P 2698184609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 45020522. -/
theorem cell7_meet : iter 17 299798290 = iter 17 2698184609 := by
  decide +kernel
/-- Cell 8 at j = 2033: u = 419 + 2033*512 = 1041315, B = 599797522, arrivals 110/110. -/
theorem cell8_arrivals :
    iter 110 599797522 = 1 ∧ iter 110 5398177697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 599797522 ↔ P 5398177697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 50665061. -/
theorem cell8_meet : iter 21 599797522 = iter 21 5398177697 := by
  decide +kernel
/-- Cell 9 at j = 2033: u = 675 + 2033*1024 = 2082467, B = 1199501074, arrivals 111/111. -/
theorem cell9_arrivals :
    iter 111 1199501074 = 1 ∧ iter 111 10795509665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1199501074 ↔ P 10795509665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 50661092. -/
theorem cell9_meet : iter 22 1199501074 = iter 22 10795509665 := by
  decide +kernel
/-- Cell 10 at j = 2033: u = 163 + 2033*2048 = 4163747, B = 2398318354, arrivals 128/239. -/
theorem cell10_arrivals :
    iter 128 2398318354 = 1 ∧ iter 239 21584865185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2398318354 ↔ P 21584865185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2398318354 ≠ iter k 21584865185 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2033: u = 1187 + 2033*4096 = 8328355, B = 4797132562, arrivals 164/113. -/
theorem cell11_arrivals :
    iter 164 4797132562 = 1 ∧ iter 113 43174193057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4797132562 ↔ P 43174193057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4797132562 ≠ iter k 43174193057 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2033: u = 7331 + 2033*8192 = 16661667, B = 9597120274, arrivals 176/114. -/
theorem cell12_arrivals :
    iter 176 9597120274 = 1 ∧ iter 114 86374082465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9597120274 ↔ P 86374082465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 175, value 2. -/
theorem cell12_meet : iter 175 9597120274 = iter 175 86374082465 := by
  decide +kernel
/-- Cell 13 at j = 2033: u = 3235 + 2033*16384 = 33311907, B = 19187658514, arrivals 177/104. -/
theorem cell13_arrivals :
    iter 177 19187658514 = 1 ∧ iter 104 172688926625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19187658514 ↔ P 172688926625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 19187658514 ≠ iter k 172688926625 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2033: u = 11427 + 2033*32768 = 66628771, B = 38378172178, arrivals 116/205. -/
theorem cell14_arrivals :
    iter 116 38378172178 = 1 ∧ iter 205 345403549601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38378172178 ↔ P 345403549601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 38378172178 ≠ iter k 345403549601 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2033: u = 27811 + 2033*131072 = 266497187, B = 153502379794, arrivals 150/180. -/
theorem cell16_arrivals :
    iter 150 153502379794 = 1 ∧ iter 180 1381521418145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153502379794 ↔ P 1381521418145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 179, value 2. -/
theorem cell16_meet : iter 179 153502379794 = iter 179 1381521418145 := by
  decide +kernel
/-- Cell 17 at j = 2033: u = 224419 + 2033*262144 = 533163171, B = 307101986578, arrivals 119/119. -/
theorem cell17_arrivals :
    iter 119 307101986578 = 1 ∧ iter 119 2763917879201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307101986578 ↔ P 2763917879201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 69, value 321347. -/
theorem cell17_meet : iter 69 307101986578 = iter 69 2763917879201 := by
  decide +kernel
/-- Cell 18 at j = 2033: u = 93347 + 2033*524288 = 1065970851, B = 613999210258, arrivals 190/209. -/
theorem cell18_arrivals :
    iter 190 613999210258 = 1 ∧ iter 209 5525992892321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 613999210258 ↔ P 5525992892321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 613999210258 ≠ iter k 5525992892321 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2033: u = 409824419 + 2033*452984832 = 921327987875, B = 530684921016082, arrivals 214/125. -/
theorem cell28_arrivals :
    iter 214 530684921016082 = 1 ∧ iter 125 4776164289144737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530684921016082 ↔ P 4776164289144737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 530684921016082 ≠ iter k 4776164289144737 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 2033: [3, 5, 6, 10, 11, 13, 14, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18742546 ≠ iter k 168682913 ∧
    iter k 74946322 ≠ iter k 674516897 ∧
    iter k 149946130 ≠ iter k 1349515169 ∧
    iter k 2398318354 ≠ iter k 21584865185 ∧
    iter k 4797132562 ≠ iter k 43174193057 ∧
    iter k 19187658514 ≠ iter k 172688926625 ∧
    iter k 38378172178 ≠ iter k 345403549601 ∧
    iter k 613999210258 ≠ iter k 5525992892321 ∧
    iter k 530684921016082 ≠ iter k 4776164289144737 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2033
