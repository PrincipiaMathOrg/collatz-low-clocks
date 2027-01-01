set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 306.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 306, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 306 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 306.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ306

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










/-- Cell 0 at j = 306: u = 0 + 306*2 = 612, B = 352594, arrivals 52/117. -/
theorem cell0_arrivals :
    iter 52 352594 = 1 ∧ iter 117 3173345 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352594 ↔ P 3173345 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 352594 ≠ iter k 3173345 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 306: u = 1 + 306*4 = 1225, B = 705682, arrivals 129/99. -/
theorem cell1_arrivals :
    iter 129 705682 = 1 ∧ iter 99 6351137 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 705682 ↔ P 6351137 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 128, value 2. -/
theorem cell1_meet : iter 128 705682 = iter 128 6351137 := by
  decide +kernel
/-- Cell 2 at j = 306: u = 7 + 306*8 = 2455, B = 1414162, arrivals 84/241. -/
theorem cell2_arrivals :
    iter 84 1414162 = 1 ∧ iter 241 12727457 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1414162 ↔ P 12727457 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 1414162 ≠ iter k 12727457 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 306: u = 11 + 306*16 = 4907, B = 2826514, arrivals 131/101. -/
theorem cell3_arrivals :
    iter 131 2826514 = 1 ∧ iter 101 25438625 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2826514 ↔ P 25438625 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 130, value 2. -/
theorem cell3_meet : iter 130 2826514 = iter 130 25438625 := by
  decide +kernel
/-- Cell 4 at j = 306: u = 19 + 306*32 = 9811, B = 5651218, arrivals 75/197. -/
theorem cell4_arrivals :
    iter 75 5651218 = 1 ∧ iter 197 50860961 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5651218 ↔ P 50860961 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 196, value 2. -/
theorem cell4_meet : iter 196 5651218 = iter 196 50860961 := by
  decide +kernel
/-- Cell 5 at j = 306: u = 3 + 306*64 = 19587, B = 11282194, arrivals 122/76. -/
theorem cell5_arrivals :
    iter 122 11282194 = 1 ∧ iter 76 101539745 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11282194 ↔ P 101539745 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 121, value 2. -/
theorem cell5_meet : iter 121 11282194 = iter 121 101539745 := by
  decide +kernel
/-- Cell 6 at j = 306: u = 99 + 306*128 = 39267, B = 22617874, arrivals 188/77. -/
theorem cell6_arrivals :
    iter 188 22617874 = 1 ∧ iter 77 203560865 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22617874 ↔ P 203560865 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 22617874 ≠ iter k 203560865 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 306: u = 35 + 306*256 = 78371, B = 45141778, arrivals 78/92. -/
theorem cell7_arrivals :
    iter 78 45141778 = 1 ∧ iter 92 406276001 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45141778 ↔ P 406276001 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 91, value 2. -/
theorem cell7_meet : iter 91 45141778 = iter 91 406276001 := by
  decide +kernel
/-- Cell 8 at j = 306: u = 419 + 306*512 = 157091, B = 90484498, arrivals 136/136. -/
theorem cell8_arrivals :
    iter 136 90484498 = 1 ∧ iter 136 814360481 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 90484498 ↔ P 814360481 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 15286502. -/
theorem cell8_meet : iter 20 90484498 = iter 20 814360481 := by
  decide +kernel
/-- Cell 9 at j = 306: u = 675 + 306*1024 = 314019, B = 180875026, arrivals 107/80. -/
theorem cell9_arrivals :
    iter 107 180875026 = 1 ∧ iter 80 1627875233 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180875026 ↔ P 1627875233 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 180875026 ≠ iter k 1627875233 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 306: u = 163 + 306*2048 = 626851, B = 361066258, arrivals 127/127. -/
theorem cell10_arrivals :
    iter 127 361066258 = 1 ∧ iter 127 3249596321 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361066258 ↔ P 3249596321 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 76, value 2153. -/
theorem cell10_meet : iter 76 361066258 = iter 76 3249596321 := by
  decide +kernel
/-- Cell 11 at j = 306: u = 1187 + 306*4096 = 1254563, B = 722628370, arrivals 112/112. -/
theorem cell11_arrivals :
    iter 112 722628370 = 1 ∧ iter 112 6503655329 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 722628370 ↔ P 6503655329 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 83, value 911. -/
theorem cell11_meet : iter 83 722628370 = iter 83 6503655329 := by
  decide +kernel
/-- Cell 12 at j = 306: u = 7331 + 306*8192 = 2514083, B = 1448111890, arrivals 159/159. -/
theorem cell12_arrivals :
    iter 159 1448111890 = 1 ∧ iter 159 13033007009 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1448111890 ↔ P 13033007009 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 53, value 408665. -/
theorem cell12_meet : iter 53 1448111890 = iter 53 13033007009 := by
  decide +kernel
/-- Cell 13 at j = 306: u = 3235 + 306*16384 = 5016739, B = 2889641746, arrivals 187/168. -/
theorem cell13_arrivals :
    iter 187 2889641746 = 1 ∧ iter 168 26006775713 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2889641746 ↔ P 26006775713 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 2889641746 ≠ iter k 26006775713 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 306: u = 11427 + 306*32768 = 10038435, B = 5782138642, arrivals 226/169. -/
theorem cell14_arrivals :
    iter 226 5782138642 = 1 ∧ iter 169 52039247777 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5782138642 ↔ P 52039247777 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 5782138642 ≠ iter k 52039247777 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 306: u = 27811 + 306*131072 = 40135843, B = 23118245650, arrivals 133/152. -/
theorem cell16_arrivals :
    iter 133 23118245650 = 1 ∧ iter 152 208064210849 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23118245650 ↔ P 208064210849 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 23118245650 ≠ iter k 208064210849 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 306: u = 224419 + 306*262144 = 80440483, B = 46333718290, arrivals 118/210. -/
theorem cell17_arrivals :
    iter 118 46333718290 = 1 ∧ iter 210 417003464609 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46333718290 ↔ P 417003464609 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 209, value 2. -/
theorem cell17_meet : iter 209 46333718290 = iter 209 417003464609 := by
  decide +kernel
/-- Cell 18 at j = 306: u = 93347 + 306*524288 = 160525475, B = 92462673682, arrivals 192/192. -/
theorem cell18_arrivals :
    iter 192 92462673682 = 1 ∧ iter 192 832164063137 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92462673682 ↔ P 832164063137 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 64, value 9288101. -/
theorem cell18_meet : iter 64 92462673682 = iter 64 832164063137 := by
  decide +kernel
/-- Cell 28 at j = 306: u = 409824419 + 306*452984832 = 139023183011, B = 80077353414418, arrivals 205/281. -/
theorem cell28_arrivals :
    iter 205 80077353414418 = 1 ∧ iter 281 720696180729761 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 80077353414418 ↔ P 720696180729761 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 280, value 2. -/
theorem cell28_meet : iter 280 80077353414418 = iter 280 720696180729761 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 306: [0, 2, 6, 9, 13, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 352594 ≠ iter k 3173345 ∧
    iter k 1414162 ≠ iter k 12727457 ∧
    iter k 22617874 ≠ iter k 203560865 ∧
    iter k 180875026 ≠ iter k 1627875233 ∧
    iter k 2889641746 ≠ iter k 26006775713 ∧
    iter k 5782138642 ≠ iter k 52039247777 ∧
    iter k 23118245650 ≠ iter k 208064210849 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell6_never_meet k, cell9_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ306
