set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1682.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1682, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1682 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1682.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1682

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










/-- Cell 0 at j = 1682: u = 0 + 1682*2 = 3364, B = 1937746, arrivals 178/67. -/
theorem cell0_arrivals :
    iter 178 1937746 = 1 ∧ iter 67 17439713 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1937746 ↔ P 17439713 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1937746 ≠ iter k 17439713 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1682: u = 1 + 1682*4 = 6729, B = 3875986, arrivals 114/68. -/
theorem cell1_arrivals :
    iter 114 3875986 = 1 ∧ iter 68 34883873 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3875986 ↔ P 34883873 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 113, value 2. -/
theorem cell1_meet : iter 113 3875986 = iter 113 34883873 := by
  decide +kernel
/-- Cell 2 at j = 1682: u = 7 + 1682*8 = 13463, B = 7754770, arrivals 104/88. -/
theorem cell2_arrivals :
    iter 104 7754770 = 1 ∧ iter 88 69792929 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7754770 ↔ P 69792929 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 103, value 2. -/
theorem cell2_meet : iter 103 7754770 = iter 103 69792929 := by
  decide +kernel
/-- Cell 3 at j = 1682: u = 11 + 1682*16 = 26923, B = 15507730, arrivals 105/78. -/
theorem cell3_arrivals :
    iter 105 15507730 = 1 ∧ iter 78 139569569 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15507730 ↔ P 139569569 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15507730 ≠ iter k 139569569 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1682: u = 19 + 1682*32 = 53843, B = 31013650, arrivals 144/106. -/
theorem cell4_arrivals :
    iter 144 31013650 = 1 ∧ iter 106 279122849 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31013650 ↔ P 279122849 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 143, value 2. -/
theorem cell4_meet : iter 143 31013650 = iter 143 279122849 := by
  decide +kernel
/-- Cell 5 at j = 1682: u = 3 + 1682*64 = 107651, B = 62007058, arrivals 118/145. -/
theorem cell5_arrivals :
    iter 118 62007058 = 1 ∧ iter 145 558063521 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62007058 ↔ P 558063521 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 62007058 ≠ iter k 558063521 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1682: u = 99 + 1682*128 = 215395, B = 124067602, arrivals 81/184. -/
theorem cell6_arrivals :
    iter 81 124067602 = 1 ∧ iter 184 1116608417 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 124067602 ↔ P 1116608417 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 124067602 ≠ iter k 1116608417 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1682: u = 35 + 1682*256 = 430627, B = 248041234, arrivals 212/109. -/
theorem cell7_arrivals :
    iter 212 248041234 = 1 ∧ iter 109 2232371105 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248041234 ↔ P 2232371105 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 248041234 ≠ iter k 2232371105 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1682: u = 419 + 1682*512 = 861603, B = 496283410, arrivals 129/129. -/
theorem cell8_arrivals :
    iter 129 496283410 = 1 ∧ iter 129 4466550689 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 496283410 ↔ P 4466550689 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 83842391. -/
theorem cell8_meet : iter 20 496283410 = iter 20 4466550689 := by
  decide +kernel
/-- Cell 9 at j = 1682: u = 675 + 1682*1024 = 1723043, B = 992472850, arrivals 122/122. -/
theorem cell9_arrivals :
    iter 122 992472850 = 1 ∧ iter 122 8932255649 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 992472850 ↔ P 8932255649 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 24, value 31437920. -/
theorem cell9_meet : iter 24 992472850 = iter 24 8932255649 := by
  decide +kernel
/-- Cell 10 at j = 1682: u = 163 + 1682*2048 = 3444899, B = 1984261906, arrivals 131/150. -/
theorem cell10_arrivals :
    iter 131 1984261906 = 1 ∧ iter 150 17858357153 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1984261906 ↔ P 17858357153 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1984261906 ≠ iter k 17858357153 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1682: u = 1187 + 1682*4096 = 6890659, B = 3969019666, arrivals 132/292. -/
theorem cell11_arrivals :
    iter 132 3969019666 = 1 ∧ iter 292 35721176993 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3969019666 ↔ P 35721176993 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 291, value 2. -/
theorem cell11_meet : iter 291 3969019666 = iter 291 35721176993 := by
  decide +kernel
/-- Cell 12 at j = 1682: u = 7331 + 1682*8192 = 13786275, B = 7940894482, arrivals 160/160. -/
theorem cell12_arrivals :
    iter 160 7940894482 = 1 ∧ iter 160 71468050337 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7940894482 ↔ P 71468050337 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 69, value 2019134. -/
theorem cell12_meet : iter 69 7940894482 = iter 69 71468050337 := by
  decide +kernel
/-- Cell 13 at j = 1682: u = 3235 + 1682*16384 = 27561123, B = 15875206930, arrivals 153/153. -/
theorem cell13_arrivals :
    iter 153 15875206930 = 1 ∧ iter 153 142876862369 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15875206930 ↔ P 142876862369 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 41, value 2038917683. -/
theorem cell13_meet : iter 41 15875206930 = iter 41 142876862369 := by
  decide +kernel
/-- Cell 14 at j = 1682: u = 11427 + 1682*32768 = 55127203, B = 31753269010, arrivals 173/200. -/
theorem cell14_arrivals :
    iter 173 31753269010 = 1 ∧ iter 200 285779421089 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31753269010 ↔ P 285779421089 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 31753269010 ≠ iter k 285779421089 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1682: u = 27811 + 1682*131072 = 220490915, B = 127002767122, arrivals 232/194. -/
theorem cell16_arrivals :
    iter 232 127002767122 = 1 ∧ iter 194 1143024904097 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 127002767122 ↔ P 1143024904097 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 231, value 2. -/
theorem cell16_meet : iter 231 127002767122 = iter 231 1143024904097 := by
  decide +kernel
/-- Cell 17 at j = 1682: u = 224419 + 1682*262144 = 441150627, B = 254102761234, arrivals 157/138. -/
theorem cell17_arrivals :
    iter 157 254102761234 = 1 ∧ iter 138 2286924851105 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 254102761234 ↔ P 2286924851105 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 254102761234 ≠ iter k 2286924851105 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1682: u = 93347 + 1682*524288 = 881945763, B = 508000759570, arrivals 242/223. -/
theorem cell18_arrivals :
    iter 242 508000759570 = 1 ∧ iter 223 4572006836129 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 508000759570 ↔ P 4572006836129 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 508000759570 ≠ iter k 4572006836129 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1682: u = 409824419 + 1682*452984832 = 762330311843, B = 439102259621650, arrivals 247/247. -/
theorem cell28_arrivals :
    iter 247 439102259621650 = 1 ∧ iter 247 3951920336594849 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 439102259621650 ↔ P 3951920336594849 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 53, value 13768480541. -/
theorem cell28_meet : iter 53 439102259621650 = iter 53 3951920336594849 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 1682: [0, 3, 5, 6, 7, 10, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1937746 ≠ iter k 17439713 ∧
    iter k 15507730 ≠ iter k 139569569 ∧
    iter k 62007058 ≠ iter k 558063521 ∧
    iter k 124067602 ≠ iter k 1116608417 ∧
    iter k 248041234 ≠ iter k 2232371105 ∧
    iter k 1984261906 ≠ iter k 17858357153 ∧
    iter k 31753269010 ≠ iter k 285779421089 ∧
    iter k 254102761234 ≠ iter k 2286924851105 ∧
    iter k 508000759570 ≠ iter k 4572006836129 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1682
