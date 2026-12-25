set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1800.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1800, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1800 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1800.  For the 2 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1800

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










/-- Cell 0 at j = 1800: u = 0 + 1800*2 = 3600, B = 2073682, arrivals 91/91. -/
theorem cell0_arrivals :
    iter 91 2073682 = 1 ∧ iter 91 18663137 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2073682 ↔ P 18663137 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 23, value 394121. -/
theorem cell0_meet : iter 23 2073682 = iter 23 18663137 := by
  decide +kernel
/-- Cell 1 at j = 1800: u = 1 + 1800*4 = 7201, B = 4147858, arrivals 176/130. -/
theorem cell1_arrivals :
    iter 176 4147858 = 1 ∧ iter 130 37330721 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4147858 ↔ P 37330721 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 175, value 2. -/
theorem cell1_meet : iter 175 4147858 = iter 175 37330721 := by
  decide +kernel
/-- Cell 2 at j = 1800: u = 7 + 1800*8 = 14407, B = 8298514, arrivals 177/191. -/
theorem cell2_arrivals :
    iter 177 8298514 = 1 ∧ iter 191 74686625 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8298514 ↔ P 74686625 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 190, value 2. -/
theorem cell2_meet : iter 190 8298514 = iter 190 74686625 := by
  decide +kernel
/-- Cell 3 at j = 1800: u = 11 + 1800*16 = 28811, B = 16595218, arrivals 113/124. -/
theorem cell3_arrivals :
    iter 113 16595218 = 1 ∧ iter 124 149356961 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16595218 ↔ P 149356961 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16595218 ≠ iter k 149356961 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1800: u = 19 + 1800*32 = 57619, B = 33188626, arrivals 109/95. -/
theorem cell4_arrivals :
    iter 109 33188626 = 1 ∧ iter 95 298697633 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33188626 ↔ P 298697633 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 108, value 2. -/
theorem cell4_meet : iter 108 33188626 = iter 108 298697633 := by
  decide +kernel
/-- Cell 5 at j = 1800: u = 3 + 1800*64 = 115203, B = 66357010, arrivals 96/88. -/
theorem cell5_arrivals :
    iter 96 66357010 = 1 ∧ iter 88 597213089 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66357010 ↔ P 597213089 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 95, value 2. -/
theorem cell5_meet : iter 95 66357010 = iter 95 597213089 := by
  decide +kernel
/-- Cell 6 at j = 1800: u = 99 + 1800*128 = 230499, B = 132767506, arrivals 127/97. -/
theorem cell6_arrivals :
    iter 127 132767506 = 1 ∧ iter 97 1194907553 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132767506 ↔ P 1194907553 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 126, value 2. -/
theorem cell6_meet : iter 126 132767506 = iter 126 1194907553 := by
  decide +kernel
/-- Cell 7 at j = 1800: u = 35 + 1800*256 = 460835, B = 265441042, arrivals 112/112. -/
theorem cell7_arrivals :
    iter 112 265441042 = 1 ∧ iter 112 2388969377 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 265441042 ↔ P 2388969377 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 26574077. -/
theorem cell7_meet : iter 16 265441042 = iter 16 2388969377 := by
  decide +kernel
/-- Cell 8 at j = 1800: u = 419 + 1800*512 = 922019, B = 531083026, arrivals 99/99. -/
theorem cell8_arrivals :
    iter 99 531083026 = 1 ∧ iter 99 4779747233 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 531083026 ↔ P 4779747233 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 39876203. -/
theorem cell8_meet : iter 18 531083026 = iter 18 4779747233 := by
  decide +kernel
/-- Cell 9 at j = 1800: u = 675 + 1800*1024 = 1843875, B = 1062072082, arrivals 157/157. -/
theorem cell9_arrivals :
    iter 157 1062072082 = 1 ∧ iter 157 9558648737 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1062072082 ↔ P 9558648737 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 23, value 22428380. -/
theorem cell9_meet : iter 23 1062072082 = iter 23 9558648737 := by
  decide +kernel
/-- Cell 10 at j = 1800: u = 163 + 1800*2048 = 3686563, B = 2123460370, arrivals 115/115. -/
theorem cell10_arrivals :
    iter 115 2123460370 = 1 ∧ iter 115 19111143329 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2123460370 ↔ P 19111143329 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 60, value 1137638. -/
theorem cell10_meet : iter 60 2123460370 = iter 60 19111143329 := by
  decide +kernel
/-- Cell 11 at j = 1800: u = 1187 + 1800*4096 = 7373987, B = 4247416594, arrivals 140/148. -/
theorem cell11_arrivals :
    iter 140 4247416594 = 1 ∧ iter 148 38226749345 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4247416594 ↔ P 38226749345 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 147, value 2. -/
theorem cell11_meet : iter 147 4247416594 = iter 147 38226749345 := by
  decide +kernel
/-- Cell 12 at j = 1800: u = 7331 + 1800*8192 = 14752931, B = 8497688338, arrivals 187/217. -/
theorem cell12_arrivals :
    iter 187 8497688338 = 1 ∧ iter 217 76479195041 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8497688338 ↔ P 76479195041 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 216, value 2. -/
theorem cell12_meet : iter 216 8497688338 = iter 216 76479195041 := by
  decide +kernel
/-- Cell 13 at j = 1800: u = 3235 + 1800*16384 = 29494435, B = 16988794642, arrivals 118/118. -/
theorem cell13_arrivals :
    iter 118 16988794642 = 1 ∧ iter 118 152899151777 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16988794642 ↔ P 152899151777 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 106, value 452. -/
theorem cell13_meet : iter 106 16988794642 = iter 106 152899151777 := by
  decide +kernel
/-- Cell 14 at j = 1800: u = 11427 + 1800*32768 = 58993827, B = 33980444434, arrivals 151/151. -/
theorem cell14_arrivals :
    iter 151 33980444434 = 1 ∧ iter 151 305823999905 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33980444434 ↔ P 305823999905 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 30, value 151365449. -/
theorem cell14_meet : iter 30 33980444434 = iter 30 305823999905 := by
  decide +kernel
/-- Cell 16 at j = 1800: u = 27811 + 1800*131072 = 235957411, B = 135911468818, arrivals 205/221. -/
theorem cell16_arrivals :
    iter 205 135911468818 = 1 ∧ iter 221 1223203219361 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135911468818 ↔ P 1223203219361 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 220, value 2. -/
theorem cell16_meet : iter 220 135911468818 = iter 220 1223203219361 := by
  decide +kernel
/-- Cell 17 at j = 1800: u = 224419 + 1800*262144 = 472083619, B = 271920164626, arrivals 127/127. -/
theorem cell17_arrivals :
    iter 127 271920164626 = 1 ∧ iter 127 2447281481633 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271920164626 ↔ P 2447281481633 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 58, value 194240288. -/
theorem cell17_meet : iter 58 271920164626 = iter 58 2447281481633 := by
  decide +kernel
/-- Cell 18 at j = 1800: u = 93347 + 1800*524288 = 943811747, B = 543635566354, arrivals 231/139. -/
theorem cell18_arrivals :
    iter 231 543635566354 = 1 ∧ iter 139 4892720097185 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 543635566354 ↔ P 4892720097185 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 230, value 2. -/
theorem cell18_meet : iter 230 543635566354 = iter 230 4892720097185 := by
  decide +kernel
/-- Cell 28 at j = 1800: u = 409824419 + 1800*452984832 = 815782522019, B = 469890732683026, arrivals 160/301. -/
theorem cell28_arrivals :
    iter 160 469890732683026 = 1 ∧ iter 301 4229016594147233 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 469890732683026 ↔ P 4229016594147233 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 469890732683026 ≠ iter k 4229016594147233 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 2 opposite-parity cells at j = 1800: [3, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16595218 ≠ iter k 149356961 ∧
    iter k 469890732683026 ≠ iter k 4229016594147233 :=
  ⟨cell3_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1800
