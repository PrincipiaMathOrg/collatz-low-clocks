set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 319.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 319, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 319 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 319.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ319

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










/-- Cell 0 at j = 319: u = 0 + 319*2 = 638, B = 367570, arrivals 109/63. -/
theorem cell0_arrivals :
    iter 109 367570 = 1 ∧ iter 63 3308129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367570 ↔ P 3308129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 108, value 2. -/
theorem cell0_meet : iter 108 367570 = iter 108 3308129 := by
  decide +kernel
/-- Cell 1 at j = 319: u = 1 + 319*4 = 1277, B = 735634, arrivals 53/99. -/
theorem cell1_arrivals :
    iter 53 735634 = 1 ∧ iter 99 6620705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 735634 ↔ P 6620705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 98, value 2. -/
theorem cell1_meet : iter 98 735634 = iter 98 6620705 := by
  decide +kernel
/-- Cell 2 at j = 319: u = 7 + 319*8 = 2559, B = 1474066, arrivals 81/81. -/
theorem cell2_arrivals :
    iter 81 1474066 = 1 ∧ iter 81 13266593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1474066 ↔ P 13266593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 44, value 2630. -/
theorem cell2_meet : iter 44 1474066 = iter 44 13266593 := by
  decide +kernel
/-- Cell 3 at j = 319: u = 11 + 319*16 = 5115, B = 2946322, arrivals 128/82. -/
theorem cell3_arrivals :
    iter 128 2946322 = 1 ∧ iter 82 26516897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2946322 ↔ P 26516897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 127, value 2. -/
theorem cell3_meet : iter 127 2946322 = iter 127 26516897 := by
  decide +kernel
/-- Cell 4 at j = 319: u = 19 + 319*32 = 10227, B = 5890834, arrivals 140/121. -/
theorem cell4_arrivals :
    iter 140 5890834 = 1 ∧ iter 121 53017505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5890834 ↔ P 53017505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 5890834 ≠ iter k 53017505 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 319: u = 3 + 319*64 = 20419, B = 11761426, arrivals 84/106. -/
theorem cell5_arrivals :
    iter 84 11761426 = 1 ∧ iter 106 105852833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11761426 ↔ P 105852833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 105, value 2. -/
theorem cell5_meet : iter 105 11761426 = iter 105 105852833 := by
  decide +kernel
/-- Cell 6 at j = 319: u = 99 + 319*128 = 40931, B = 23576338, arrivals 104/104. -/
theorem cell6_arrivals :
    iter 104 23576338 = 1 ∧ iter 104 212187041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23576338 ↔ P 212187041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 75, value 2531. -/
theorem cell6_meet : iter 75 23576338 = iter 75 212187041 := by
  decide +kernel
/-- Cell 7 at j = 319: u = 35 + 319*256 = 81699, B = 47058706, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 47058706 = 1 ∧ iter 105 423528353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47058706 ↔ P 423528353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 10600166. -/
theorem cell7_meet : iter 18 47058706 = iter 18 423528353 := by
  decide +kernel
/-- Cell 8 at j = 319: u = 419 + 319*512 = 163747, B = 94318354, arrivals 106/125. -/
theorem cell8_arrivals :
    iter 106 94318354 = 1 ∧ iter 125 848865185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94318354 ↔ P 848865185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 94318354 ≠ iter k 848865185 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 319: u = 675 + 319*1024 = 327331, B = 188542738, arrivals 72/72. -/
theorem cell9_arrivals :
    iter 72 188542738 = 1 ∧ iter 72 1696884641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188542738 ↔ P 1696884641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 33, value 2834534. -/
theorem cell9_meet : iter 33 188542738 = iter 33 1696884641 := by
  decide +kernel
/-- Cell 10 at j = 319: u = 163 + 319*2048 = 653475, B = 376401682, arrivals 146/165. -/
theorem cell10_arrivals :
    iter 146 376401682 = 1 ∧ iter 165 3387615137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376401682 ↔ P 3387615137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 376401682 ≠ iter k 3387615137 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 319: u = 1187 + 319*4096 = 1307811, B = 753299218, arrivals 109/136. -/
theorem cell11_arrivals :
    iter 109 753299218 = 1 ∧ iter 136 6779692961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 753299218 ↔ P 6779692961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 753299218 ≠ iter k 6779692961 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 319: u = 7331 + 319*8192 = 2620579, B = 1509453586, arrivals 140/175. -/
theorem cell12_arrivals :
    iter 140 1509453586 = 1 ∧ iter 175 13585082273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1509453586 ↔ P 13585082273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 1509453586 ≠ iter k 13585082273 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 319: u = 3235 + 319*16384 = 5229731, B = 3012325138, arrivals 122/176. -/
theorem cell13_arrivals :
    iter 122 3012325138 = 1 ∧ iter 176 27110926241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3012325138 ↔ P 27110926241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 175, value 2. -/
theorem cell13_meet : iter 175 3012325138 = iter 175 27110926241 := by
  decide +kernel
/-- Cell 14 at j = 319: u = 11427 + 319*32768 = 10464419, B = 6027505426, arrivals 196/215. -/
theorem cell14_arrivals :
    iter 196 6027505426 = 1 ∧ iter 215 54247548833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6027505426 ↔ P 54247548833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 6027505426 ≠ iter k 54247548833 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 319: u = 27811 + 319*131072 = 41839779, B = 24099712786, arrivals 179/179. -/
theorem cell16_arrivals :
    iter 179 24099712786 = 1 ∧ iter 179 216897415073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24099712786 ↔ P 216897415073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 88, value 230060. -/
theorem cell16_meet : iter 88 24099712786 = iter 88 216897415073 := by
  decide +kernel
/-- Cell 17 at j = 319: u = 224419 + 319*262144 = 83848355, B = 48296652562, arrivals 115/115. -/
theorem cell17_arrivals :
    iter 115 48296652562 = 1 ∧ iter 115 434669873057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48296652562 ↔ P 434669873057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 81, value 26984. -/
theorem cell17_meet : iter 81 48296652562 = iter 81 434669873057 := by
  decide +kernel
/-- Cell 18 at j = 319: u = 93347 + 319*524288 = 167341219, B = 96388542226, arrivals 127/97. -/
theorem cell18_arrivals :
    iter 127 96388542226 = 1 ∧ iter 97 867496880033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96388542226 ↔ P 867496880033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 126, value 2. -/
theorem cell18_meet : iter 126 96388542226 = iter 126 867496880033 := by
  decide +kernel
/-- Cell 28 at j = 319: u = 409824419 + 319*452984832 = 144911985827, B = 83469303836434, arrivals 178/121. -/
theorem cell28_arrivals :
    iter 178 83469303836434 = 1 ∧ iter 121 751223734527905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83469303836434 ↔ P 751223734527905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 83469303836434 ≠ iter k 751223734527905 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 319: [4, 8, 10, 11, 12, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5890834 ≠ iter k 53017505 ∧
    iter k 94318354 ≠ iter k 848865185 ∧
    iter k 376401682 ≠ iter k 3387615137 ∧
    iter k 753299218 ≠ iter k 6779692961 ∧
    iter k 1509453586 ≠ iter k 13585082273 ∧
    iter k 6027505426 ≠ iter k 54247548833 ∧
    iter k 83469303836434 ≠ iter k 751223734527905 :=
  ⟨cell4_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ319
