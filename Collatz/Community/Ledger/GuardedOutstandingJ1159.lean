set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1159.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1159, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1159 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1159.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1159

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










/-- Cell 0 at j = 1159: u = 0 + 1159*2 = 2318, B = 1335250, arrivals 111/130. -/
theorem cell0_arrivals :
    iter 111 1335250 = 1 ∧ iter 130 12017249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1335250 ↔ P 12017249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 1335250 ≠ iter k 12017249 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1159: u = 1 + 1159*4 = 4637, B = 2670994, arrivals 104/112. -/
theorem cell1_arrivals :
    iter 104 2670994 = 1 ∧ iter 112 24038945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2670994 ↔ P 24038945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 111, value 2. -/
theorem cell1_meet : iter 111 2670994 = iter 111 24038945 := by
  decide +kernel
/-- Cell 2 at j = 1159: u = 7 + 1159*8 = 9279, B = 5344786, arrivals 113/81. -/
theorem cell2_arrivals :
    iter 113 5344786 = 1 ∧ iter 81 48103073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5344786 ↔ P 48103073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 5344786 = iter 112 48103073 := by
  decide +kernel
/-- Cell 3 at j = 1159: u = 11 + 1159*16 = 18555, B = 10687762, arrivals 87/114. -/
theorem cell3_arrivals :
    iter 87 10687762 = 1 ∧ iter 114 96189857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10687762 ↔ P 96189857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 10687762 ≠ iter k 96189857 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1159: u = 19 + 1159*32 = 37107, B = 21373714, arrivals 83/191. -/
theorem cell4_arrivals :
    iter 83 21373714 = 1 ∧ iter 191 192363425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21373714 ↔ P 192363425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 190, value 2. -/
theorem cell4_meet : iter 190 21373714 = iter 190 192363425 := by
  decide +kernel
/-- Cell 5 at j = 1159: u = 3 + 1159*64 = 74179, B = 42727186, arrivals 135/135. -/
theorem cell5_arrivals :
    iter 135 42727186 = 1 ∧ iter 135 384544673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42727186 ↔ P 384544673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 30, value 5138849. -/
theorem cell5_meet : iter 30 42727186 = iter 30 384544673 := by
  decide +kernel
/-- Cell 6 at j = 1159: u = 99 + 1159*128 = 148451, B = 85507858, arrivals 71/71. -/
theorem cell6_arrivals :
    iter 71 85507858 = 1 ∧ iter 71 769570721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85507858 ↔ P 769570721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 27, value 3047150. -/
theorem cell6_meet : iter 27 85507858 = iter 27 769570721 := by
  decide +kernel
/-- Cell 7 at j = 1159: u = 35 + 1159*256 = 296739, B = 170921746, arrivals 118/72. -/
theorem cell7_arrivals :
    iter 118 170921746 = 1 ∧ iter 72 1538295713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170921746 ↔ P 1538295713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 117, value 2. -/
theorem cell7_meet : iter 117 170921746 = iter 117 1538295713 := by
  decide +kernel
/-- Cell 8 at j = 1159: u = 419 + 1159*512 = 593827, B = 342044434, arrivals 138/119. -/
theorem cell8_arrivals :
    iter 138 342044434 = 1 ∧ iter 119 3078399905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 342044434 ↔ P 3078399905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 342044434 ≠ iter k 3078399905 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1159: u = 675 + 1159*1024 = 1187491, B = 683994898, arrivals 74/74. -/
theorem cell9_arrivals :
    iter 74 683994898 = 1 ∧ iter 74 6155954081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 683994898 ↔ P 6155954081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 30, value 1015616. -/
theorem cell9_meet : iter 30 683994898 = iter 30 6155954081 := by
  decide +kernel
/-- Cell 10 at j = 1159: u = 163 + 1159*2048 = 2373795, B = 1367306002, arrivals 105/140. -/
theorem cell10_arrivals :
    iter 105 1367306002 = 1 ∧ iter 140 12305754017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1367306002 ↔ P 12305754017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1367306002 ≠ iter k 12305754017 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1159: u = 1187 + 1159*4096 = 4748451, B = 2735107858, arrivals 160/160. -/
theorem cell11_arrivals :
    iter 160 2735107858 = 1 ∧ iter 160 24615970721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2735107858 ↔ P 24615970721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 80, value 247556. -/
theorem cell11_meet : iter 80 2735107858 = iter 80 24615970721 := by
  decide +kernel
/-- Cell 12 at j = 1159: u = 7331 + 1159*8192 = 9501859, B = 5473070866, arrivals 180/264. -/
theorem cell12_arrivals :
    iter 180 5473070866 = 1 ∧ iter 264 49257637793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5473070866 ↔ P 49257637793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 263, value 2. -/
theorem cell12_meet : iter 263 5473070866 = iter 263 49257637793 := by
  decide +kernel
/-- Cell 13 at j = 1159: u = 3235 + 1159*16384 = 18992291, B = 10939559698, arrivals 124/146. -/
theorem cell13_arrivals :
    iter 124 10939559698 = 1 ∧ iter 146 98456037281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10939559698 ↔ P 98456037281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 145, value 2. -/
theorem cell13_meet : iter 145 10939559698 = iter 145 98456037281 := by
  decide +kernel
/-- Cell 14 at j = 1159: u = 11427 + 1159*32768 = 37989539, B = 21881974546, arrivals 125/147. -/
theorem cell14_arrivals :
    iter 125 21881974546 = 1 ∧ iter 147 196937770913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21881974546 ↔ P 196937770913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 146, value 2. -/
theorem cell14_meet : iter 146 21881974546 = iter 146 196937770913 := by
  decide +kernel
/-- Cell 16 at j = 1159: u = 27811 + 1159*131072 = 151940259, B = 87517589266, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 87517589266 = 1 ∧ iter 192 787658303393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87517589266 ↔ P 787658303393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 194922983. -/
theorem cell16_meet : iter 31 87517589266 = iter 31 787658303393 := by
  decide +kernel
/-- Cell 17 at j = 1159: u = 224419 + 1159*262144 = 304049315, B = 175132405522, arrivals 147/147. -/
theorem cell17_arrivals :
    iter 147 175132405522 = 1 ∧ iter 147 1576191649697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 175132405522 ↔ P 1576191649697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 84, value 8916248. -/
theorem cell17_meet : iter 84 175132405522 = iter 84 1576191649697 := by
  decide +kernel
/-- Cell 18 at j = 1159: u = 93347 + 1159*524288 = 607743139, B = 350060048146, arrivals 148/151. -/
theorem cell18_arrivals :
    iter 148 350060048146 = 1 ∧ iter 151 3150540433313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 350060048146 ↔ P 3150540433313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 350060048146 ≠ iter k 3150540433313 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1159: u = 409824419 + 1159*452984832 = 525419244707, B = 302641484951314, arrivals 275/275. -/
theorem cell28_arrivals :
    iter 275 302641484951314 = 1 ∧ iter 275 2723773364561825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 302641484951314 ↔ P 2723773364561825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 209, value 47. -/
theorem cell28_meet : iter 209 302641484951314 = iter 209 2723773364561825 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 1159: [0, 3, 8, 10, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1335250 ≠ iter k 12017249 ∧
    iter k 10687762 ≠ iter k 96189857 ∧
    iter k 342044434 ≠ iter k 3078399905 ∧
    iter k 1367306002 ≠ iter k 12305754017 ∧
    iter k 350060048146 ≠ iter k 3150540433313 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1159
