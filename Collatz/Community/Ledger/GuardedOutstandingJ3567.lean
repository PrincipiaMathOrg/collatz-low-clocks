set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3567.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3567, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3567 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3567.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3567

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










/-- Cell 0 at j = 3567: u = 0 + 3567*2 = 7134, B = 4109266, arrivals 111/111. -/
theorem cell0_arrivals :
    iter 111 4109266 = 1 ∧ iter 111 36983393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4109266 ↔ P 36983393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 87, value 236. -/
theorem cell0_meet : iter 87 4109266 = iter 87 36983393 := by
  decide +kernel
/-- Cell 1 at j = 3567: u = 1 + 3567*4 = 14269, B = 8219026, arrivals 131/74. -/
theorem cell1_arrivals :
    iter 131 8219026 = 1 ∧ iter 74 73971233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8219026 ↔ P 73971233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8219026 ≠ iter k 73971233 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3567: u = 7 + 3567*8 = 28543, B = 16440850, arrivals 143/143. -/
theorem cell2_arrivals :
    iter 143 16440850 = 1 ∧ iter 143 147967649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16440850 ↔ P 147967649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 29, value 1318241. -/
theorem cell2_meet : iter 29 16440850 = iter 29 147967649 := by
  decide +kernel
/-- Cell 3 at j = 3567: u = 11 + 3567*16 = 57083, B = 32879890, arrivals 144/76. -/
theorem cell3_arrivals :
    iter 144 32879890 = 1 ∧ iter 76 295919009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32879890 ↔ P 295919009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 143, value 2. -/
theorem cell3_meet : iter 143 32879890 = iter 143 295919009 := by
  decide +kernel
/-- Cell 4 at j = 3567: u = 19 + 3567*32 = 114163, B = 65757970, arrivals 80/115. -/
theorem cell4_arrivals :
    iter 80 65757970 = 1 ∧ iter 115 591821729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65757970 ↔ P 591821729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65757970 ≠ iter k 591821729 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3567: u = 3 + 3567*64 = 228291, B = 131495698, arrivals 162/135. -/
theorem cell5_arrivals :
    iter 162 131495698 = 1 ∧ iter 135 1183461281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131495698 ↔ P 1183461281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 131495698 ≠ iter k 1183461281 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3567: u = 99 + 3567*128 = 456675, B = 263044882, arrivals 117/117. -/
theorem cell6_arrivals :
    iter 117 263044882 = 1 ∧ iter 117 2367403937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263044882 ↔ P 2367403937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 30, value 10545572. -/
theorem cell6_meet : iter 30 263044882 = iter 30 2367403937 := by
  decide +kernel
/-- Cell 7 at j = 3567: u = 35 + 3567*256 = 913187, B = 525995794, arrivals 99/99. -/
theorem cell7_arrivals :
    iter 99 525995794 = 1 ∧ iter 99 4733962145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525995794 ↔ P 4733962145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 118482689. -/
theorem cell7_meet : iter 18 525995794 = iter 18 4733962145 := by
  decide +kernel
/-- Cell 8 at j = 3567: u = 419 + 3567*512 = 1826723, B = 1052192530, arrivals 157/203. -/
theorem cell8_arrivals :
    iter 157 1052192530 = 1 ∧ iter 203 9469732769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1052192530 ↔ P 9469732769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 202, value 2. -/
theorem cell8_meet : iter 202 1052192530 = iter 202 9469732769 := by
  decide +kernel
/-- Cell 9 at j = 3567: u = 675 + 3567*1024 = 3653283, B = 2104291090, arrivals 150/150. -/
theorem cell9_arrivals :
    iter 150 2104291090 = 1 ∧ iter 150 18938619809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2104291090 ↔ P 18938619809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 81, value 31745. -/
theorem cell9_meet : iter 81 2104291090 = iter 81 18938619809 := by
  decide +kernel
/-- Cell 10 at j = 3567: u = 163 + 3567*2048 = 7305379, B = 4207898386, arrivals 121/197. -/
theorem cell10_arrivals :
    iter 121 4207898386 = 1 ∧ iter 197 37871085473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4207898386 ↔ P 37871085473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 4207898386 = iter 196 37871085473 := by
  decide +kernel
/-- Cell 11 at j = 3567: u = 1187 + 3567*4096 = 14611619, B = 8416292626, arrivals 152/87. -/
theorem cell11_arrivals :
    iter 152 8416292626 = 1 ∧ iter 87 75746633633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8416292626 ↔ P 75746633633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8416292626 ≠ iter k 75746633633 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3567: u = 7331 + 3567*8192 = 29228195, B = 16835440402, arrivals 123/226. -/
theorem cell12_arrivals :
    iter 123 16835440402 = 1 ∧ iter 226 151518963617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16835440402 ↔ P 151518963617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16835440402 ≠ iter k 151518963617 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3567: u = 3235 + 3567*16384 = 58444963, B = 33664298770, arrivals 105/143. -/
theorem cell13_arrivals :
    iter 105 33664298770 = 1 ∧ iter 143 302978688929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33664298770 ↔ P 302978688929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 142, value 2. -/
theorem cell13_meet : iter 142 33664298770 = iter 142 302978688929 := by
  decide +kernel
/-- Cell 14 at j = 3567: u = 11427 + 3567*32768 = 116894883, B = 67331452690, arrivals 125/236. -/
theorem cell14_arrivals :
    iter 125 67331452690 = 1 ∧ iter 236 605983074209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67331452690 ↔ P 605983074209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 67331452690 ≠ iter k 605983074209 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3567: u = 27811 + 3567*131072 = 467561635, B = 269315501842, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 269315501842 = 1 ∧ iter 146 2423839516577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269315501842 ↔ P 2423839516577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 57, value 14250350. -/
theorem cell16_meet : iter 57 269315501842 = iter 57 2423839516577 := by
  decide +kernel
/-- Cell 17 at j = 3567: u = 224419 + 3567*262144 = 935292067, B = 538728230674, arrivals 166/174. -/
theorem cell17_arrivals :
    iter 166 538728230674 = 1 ∧ iter 174 4848554076065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 538728230674 ↔ P 4848554076065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 538728230674 = iter 173 4848554076065 := by
  decide +kernel
/-- Cell 18 at j = 3567: u = 93347 + 3567*524288 = 1870228643, B = 1077251698450, arrivals 175/278. -/
theorem cell18_arrivals :
    iter 175 1077251698450 = 1 ∧ iter 278 9695265286049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1077251698450 ↔ P 9695265286049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1077251698450 ≠ iter k 9695265286049 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3567: u = 409824419 + 3567*452984832 = 1616206720163, B = 930935070813970, arrivals 237/283. -/
theorem cell28_arrivals :
    iter 237 930935070813970 = 1 ∧ iter 283 8378415637325729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 930935070813970 ↔ P 8378415637325729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 282, value 2. -/
theorem cell28_meet : iter 282 930935070813970 = iter 282 8378415637325729 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3567: [1, 4, 5, 11, 12, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8219026 ≠ iter k 73971233 ∧
    iter k 65757970 ≠ iter k 591821729 ∧
    iter k 131495698 ≠ iter k 1183461281 ∧
    iter k 8416292626 ≠ iter k 75746633633 ∧
    iter k 16835440402 ≠ iter k 151518963617 ∧
    iter k 67331452690 ≠ iter k 605983074209 ∧
    iter k 1077251698450 ≠ iter k 9695265286049 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell5_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3567
