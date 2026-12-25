set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2611.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2611, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2611 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2611.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2611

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










/-- Cell 0 at j = 2611: u = 0 + 2611*2 = 5222, B = 3007954, arrivals 77/120. -/
theorem cell0_arrivals :
    iter 77 3007954 = 1 ∧ iter 120 27071585 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3007954 ↔ P 27071585 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3007954 ≠ iter k 27071585 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2611: u = 1 + 2611*4 = 10445, B = 6016402, arrivals 64/94. -/
theorem cell1_arrivals :
    iter 64 6016402 = 1 ∧ iter 94 54147617 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6016402 ↔ P 54147617 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 93, value 2. -/
theorem cell1_meet : iter 93 6016402 = iter 93 54147617 := by
  decide +kernel
/-- Cell 2 at j = 2611: u = 7 + 2611*8 = 20895, B = 12035602, arrivals 111/149. -/
theorem cell2_arrivals :
    iter 111 12035602 = 1 ∧ iter 149 108320417 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12035602 ↔ P 108320417 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 148, value 2. -/
theorem cell2_meet : iter 148 12035602 = iter 148 108320417 := by
  decide +kernel
/-- Cell 3 at j = 2611: u = 11 + 2611*16 = 41787, B = 24069394, arrivals 112/134. -/
theorem cell3_arrivals :
    iter 112 24069394 = 1 ∧ iter 134 216624545 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24069394 ↔ P 216624545 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 133, value 2. -/
theorem cell3_meet : iter 133 24069394 = iter 133 216624545 := by
  decide +kernel
/-- Cell 4 at j = 2611: u = 19 + 2611*32 = 83571, B = 48136978, arrivals 81/151. -/
theorem cell4_arrivals :
    iter 81 48136978 = 1 ∧ iter 151 433232801 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48136978 ↔ P 433232801 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 150, value 2. -/
theorem cell4_meet : iter 150 48136978 = iter 150 433232801 := by
  decide +kernel
/-- Cell 5 at j = 2611: u = 3 + 2611*64 = 167107, B = 96253714, arrivals 82/179. -/
theorem cell5_arrivals :
    iter 82 96253714 = 1 ∧ iter 179 866283425 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96253714 ↔ P 866283425 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 96253714 ≠ iter k 866283425 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2611: u = 99 + 2611*128 = 334307, B = 192560914, arrivals 99/107. -/
theorem cell6_arrivals :
    iter 99 192560914 = 1 ∧ iter 107 1733048225 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192560914 ↔ P 1733048225 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 106, value 2. -/
theorem cell6_meet : iter 106 192560914 = iter 106 1733048225 := by
  decide +kernel
/-- Cell 7 at j = 2611: u = 35 + 2611*256 = 668451, B = 385027858, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 385027858 = 1 ∧ iter 84 3465250721 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 385027858 ↔ P 3465250721 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 130093634. -/
theorem cell7_meet : iter 19 385027858 = iter 19 3465250721 := by
  decide +kernel
/-- Cell 8 at j = 2611: u = 419 + 2611*512 = 1337251, B = 770256658, arrivals 101/193. -/
theorem cell8_arrivals :
    iter 101 770256658 = 1 ∧ iter 193 6932309921 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 770256658 ↔ P 6932309921 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 192, value 2. -/
theorem cell8_meet : iter 192 770256658 = iter 192 6932309921 := by
  decide +kernel
/-- Cell 9 at j = 2611: u = 675 + 2611*1024 = 2674339, B = 1540419346, arrivals 118/156. -/
theorem cell9_arrivals :
    iter 118 1540419346 = 1 ∧ iter 156 13863774113 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1540419346 ↔ P 13863774113 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 155, value 2. -/
theorem cell9_meet : iter 155 1540419346 = iter 155 13863774113 := by
  decide +kernel
/-- Cell 10 at j = 2611: u = 163 + 2611*2048 = 5347491, B = 3080154898, arrivals 130/176. -/
theorem cell10_arrivals :
    iter 130 3080154898 = 1 ∧ iter 176 27721394081 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3080154898 ↔ P 27721394081 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 175, value 2. -/
theorem cell10_meet : iter 175 3080154898 = iter 175 27721394081 := by
  decide +kernel
/-- Cell 11 at j = 2611: u = 1187 + 2611*4096 = 10695843, B = 6160805650, arrivals 104/177. -/
theorem cell11_arrivals :
    iter 104 6160805650 = 1 ∧ iter 177 55447250849 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6160805650 ↔ P 55447250849 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6160805650 ≠ iter k 55447250849 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2611: u = 7331 + 2611*8192 = 21396643, B = 12324466450, arrivals 197/197. -/
theorem cell12_arrivals :
    iter 197 12324466450 = 1 ∧ iter 197 110920198049 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12324466450 ↔ P 110920198049 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 69, value 3133748. -/
theorem cell12_meet : iter 69 12324466450 = iter 69 110920198049 := by
  decide +kernel
/-- Cell 13 at j = 2611: u = 3235 + 2611*16384 = 42781859, B = 24642350866, arrivals 225/125. -/
theorem cell13_arrivals :
    iter 225 24642350866 = 1 ∧ iter 125 221781157793 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24642350866 ↔ P 221781157793 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 224, value 2. -/
theorem cell13_meet : iter 224 24642350866 = iter 224 221781157793 := by
  decide +kernel
/-- Cell 14 at j = 2611: u = 11427 + 2611*32768 = 85568675, B = 49287556882, arrivals 123/91. -/
theorem cell14_arrivals :
    iter 123 49287556882 = 1 ∧ iter 91 443588011937 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49287556882 ↔ P 443588011937 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 122, value 2. -/
theorem cell14_meet : iter 122 49287556882 = iter 122 443588011937 := by
  decide +kernel
/-- Cell 16 at j = 2611: u = 27811 + 2611*131072 = 342256803, B = 197139918610, arrivals 220/209. -/
theorem cell16_arrivals :
    iter 220 197139918610 = 1 ∧ iter 209 1774259267489 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 197139918610 ↔ P 1774259267489 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 197139918610 ≠ iter k 1774259267489 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2611: u = 224419 + 2611*262144 = 684682403, B = 394377064210, arrivals 202/164. -/
theorem cell17_arrivals :
    iter 202 394377064210 = 1 ∧ iter 164 3549393577889 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 394377064210 ↔ P 3549393577889 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 201, value 2. -/
theorem cell17_meet : iter 201 394377064210 = iter 201 3549393577889 := by
  decide +kernel
/-- Cell 18 at j = 2611: u = 93347 + 2611*524288 = 1369009315, B = 788549365522, arrivals 95/165. -/
theorem cell18_arrivals :
    iter 95 788549365522 = 1 ∧ iter 165 7096944289697 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 788549365522 ↔ P 7096944289697 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 164, value 2. -/
theorem cell18_meet : iter 164 788549365522 = iter 164 7096944289697 := by
  decide +kernel
/-- Cell 28 at j = 2611: u = 409824419 + 2611*452984832 = 1183153220771, B = 681496255164178, arrivals 200/208. -/
theorem cell28_arrivals :
    iter 200 681496255164178 = 1 ∧ iter 208 6133466296477601 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 681496255164178 ↔ P 6133466296477601 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 207, value 2. -/
theorem cell28_meet : iter 207 681496255164178 = iter 207 6133466296477601 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 2611: [0, 5, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3007954 ≠ iter k 27071585 ∧
    iter k 96253714 ≠ iter k 866283425 ∧
    iter k 6160805650 ≠ iter k 55447250849 ∧
    iter k 197139918610 ≠ iter k 1774259267489 :=
  ⟨cell0_never_meet k, cell5_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2611
