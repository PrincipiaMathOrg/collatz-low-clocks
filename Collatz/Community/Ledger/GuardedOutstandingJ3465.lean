set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3465.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3465, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3465 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3465.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3465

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










/-- Cell 0 at j = 3465: u = 0 + 3465*2 = 6930, B = 3991762, arrivals 95/122. -/
theorem cell0_arrivals :
    iter 95 3991762 = 1 ∧ iter 122 35925857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3991762 ↔ P 35925857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3991762 ≠ iter k 35925857 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3465: u = 1 + 3465*4 = 13861, B = 7984018, arrivals 96/96. -/
theorem cell1_arrivals :
    iter 96 7984018 = 1 ∧ iter 96 71856161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7984018 ↔ P 71856161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 75, value 857. -/
theorem cell1_meet : iter 75 7984018 = iter 75 71856161 := by
  decide +kernel
/-- Cell 2 at j = 3465: u = 7 + 3465*8 = 27727, B = 15970834, arrivals 67/151. -/
theorem cell2_arrivals :
    iter 67 15970834 = 1 ∧ iter 151 143737505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15970834 ↔ P 143737505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 150, value 2. -/
theorem cell2_meet : iter 150 15970834 = iter 150 143737505 := by
  decide +kernel
/-- Cell 3 at j = 3465: u = 11 + 3465*16 = 55451, B = 31939858, arrivals 106/106. -/
theorem cell3_arrivals :
    iter 106 31939858 = 1 ∧ iter 106 287458721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31939858 ↔ P 287458721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 30, value 3841445. -/
theorem cell3_meet : iter 30 31939858 = iter 30 287458721 := by
  decide +kernel
/-- Cell 4 at j = 3465: u = 19 + 3465*32 = 110899, B = 63877906, arrivals 172/99. -/
theorem cell4_arrivals :
    iter 172 63877906 = 1 ∧ iter 99 574901153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63877906 ↔ P 574901153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 63877906 ≠ iter k 574901153 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3465: u = 3 + 3465*64 = 221763, B = 127735570, arrivals 127/84. -/
theorem cell5_arrivals :
    iter 127 127735570 = 1 ∧ iter 84 1149620129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127735570 ↔ P 1149620129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 127735570 ≠ iter k 1149620129 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3465: u = 99 + 3465*128 = 443619, B = 255524626, arrivals 204/101. -/
theorem cell6_arrivals :
    iter 204 255524626 = 1 ∧ iter 101 2299721633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 255524626 ↔ P 2299721633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 255524626 ≠ iter k 2299721633 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3465: u = 35 + 3465*256 = 887075, B = 510955282, arrivals 170/170. -/
theorem cell7_arrivals :
    iter 170 510955282 = 1 ∧ iter 170 4598597537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 510955282 ↔ P 4598597537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 76729835. -/
theorem cell7_meet : iter 17 510955282 = iter 17 4598597537 := by
  decide +kernel
/-- Cell 8 at j = 3465: u = 419 + 3465*512 = 1774499, B = 1022111506, arrivals 119/119. -/
theorem cell8_arrivals :
    iter 119 1022111506 = 1 ∧ iter 119 9199003553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1022111506 ↔ P 9199003553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 57558692. -/
theorem cell8_meet : iter 20 1022111506 = iter 20 9199003553 := by
  decide +kernel
/-- Cell 9 at j = 3465: u = 675 + 3465*1024 = 3548835, B = 2044129042, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 2044129042 = 1 ∧ iter 104 18397161377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2044129042 ↔ P 18397161377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 57556046. -/
theorem cell9_meet : iter 21 2044129042 = iter 21 18397161377 := by
  decide +kernel
/-- Cell 10 at j = 3465: u = 163 + 3465*2048 = 7096483, B = 4087574290, arrivals 132/189. -/
theorem cell10_arrivals :
    iter 132 4087574290 = 1 ∧ iter 189 36788168609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4087574290 ↔ P 36788168609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4087574290 ≠ iter k 36788168609 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3465: u = 1187 + 3465*4096 = 14193827, B = 8175644434, arrivals 106/258. -/
theorem cell11_arrivals :
    iter 106 8175644434 = 1 ∧ iter 258 73580799905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8175644434 ↔ P 73580799905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 257, value 2. -/
theorem cell11_meet : iter 257 8175644434 = iter 257 73580799905 := by
  decide +kernel
/-- Cell 12 at j = 3465: u = 7331 + 3465*8192 = 28392611, B = 16354144018, arrivals 107/123. -/
theorem cell12_arrivals :
    iter 107 16354144018 = 1 ∧ iter 123 147187296161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16354144018 ↔ P 147187296161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 122, value 2. -/
theorem cell12_meet : iter 122 16354144018 = iter 122 147187296161 := by
  decide +kernel
/-- Cell 13 at j = 3465: u = 3235 + 3465*16384 = 56773795, B = 32701706002, arrivals 108/265. -/
theorem cell13_arrivals :
    iter 108 32701706002 = 1 ∧ iter 265 294315354017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32701706002 ↔ P 294315354017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32701706002 ≠ iter k 294315354017 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3465: u = 11427 + 3465*32768 = 113552547, B = 65406267154, arrivals 193/266. -/
theorem cell14_arrivals :
    iter 193 65406267154 = 1 ∧ iter 266 588656404385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65406267154 ↔ P 588656404385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 65406267154 ≠ iter k 588656404385 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3465: u = 27811 + 3465*131072 = 454192291, B = 261614759698, arrivals 100/195. -/
theorem cell16_arrivals :
    iter 100 261614759698 = 1 ∧ iter 195 2354532837281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261614759698 ↔ P 2354532837281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 261614759698 ≠ iter k 2354532837281 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3465: u = 224419 + 3465*262144 = 908553379, B = 523326746386, arrivals 112/242. -/
theorem cell17_arrivals :
    iter 112 523326746386 = 1 ∧ iter 242 4709940717473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 523326746386 ↔ P 4709940717473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 241, value 2. -/
theorem cell17_meet : iter 241 523326746386 = iter 241 4709940717473 := by
  decide +kernel
/-- Cell 18 at j = 3465: u = 93347 + 3465*524288 = 1816751267, B = 1046448729874, arrivals 140/205. -/
theorem cell18_arrivals :
    iter 140 1046448729874 = 1 ∧ iter 205 9418038568865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1046448729874 ↔ P 9418038568865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1046448729874 ≠ iter k 9418038568865 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3465: u = 409824419 + 3465*452984832 = 1570002267299, B = 904321305964306, arrivals 270/270. -/
theorem cell28_arrivals :
    iter 270 904321305964306 = 1 ∧ iter 270 8138891753678753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 904321305964306 ↔ P 8138891753678753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 38, value 424858447721. -/
theorem cell28_meet : iter 38 904321305964306 = iter 38 8138891753678753 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3465: [0, 4, 5, 6, 10, 13, 14, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3991762 ≠ iter k 35925857 ∧
    iter k 63877906 ≠ iter k 574901153 ∧
    iter k 127735570 ≠ iter k 1149620129 ∧
    iter k 255524626 ≠ iter k 2299721633 ∧
    iter k 4087574290 ≠ iter k 36788168609 ∧
    iter k 32701706002 ≠ iter k 294315354017 ∧
    iter k 65406267154 ≠ iter k 588656404385 ∧
    iter k 261614759698 ≠ iter k 2354532837281 ∧
    iter k 1046448729874 ≠ iter k 9418038568865 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3465
