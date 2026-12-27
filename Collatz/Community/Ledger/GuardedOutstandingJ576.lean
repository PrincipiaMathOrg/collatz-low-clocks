set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 576.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 576, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 576 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 576.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ576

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










/-- Cell 0 at j = 576: u = 0 + 576*2 = 1152, B = 663634, arrivals 102/140. -/
theorem cell0_arrivals :
    iter 102 663634 = 1 ∧ iter 140 5972705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 663634 ↔ P 5972705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 139, value 2. -/
theorem cell0_meet : iter 139 663634 = iter 139 5972705 := by
  decide +kernel
/-- Cell 1 at j = 576: u = 1 + 576*4 = 2305, B = 1327762, arrivals 65/49. -/
theorem cell1_arrivals :
    iter 65 1327762 = 1 ∧ iter 49 11949857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1327762 ↔ P 11949857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 64, value 2. -/
theorem cell1_meet : iter 64 1327762 = iter 64 11949857 := by
  decide +kernel
/-- Cell 2 at j = 576: u = 7 + 576*8 = 4615, B = 2658322, arrivals 150/164. -/
theorem cell2_arrivals :
    iter 150 2658322 = 1 ∧ iter 164 23924897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2658322 ↔ P 23924897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 163, value 2. -/
theorem cell2_meet : iter 163 2658322 = iter 163 23924897 := by
  decide +kernel
/-- Cell 3 at j = 576: u = 11 + 576*16 = 9227, B = 5314834, arrivals 116/143. -/
theorem cell3_arrivals :
    iter 116 5314834 = 1 ∧ iter 143 47833505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5314834 ↔ P 47833505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5314834 ≠ iter k 47833505 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 576: u = 19 + 576*32 = 18451, B = 10627858, arrivals 144/87. -/
theorem cell4_arrivals :
    iter 144 10627858 = 1 ∧ iter 87 95650721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10627858 ↔ P 95650721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 10627858 ≠ iter k 95650721 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 576: u = 3 + 576*64 = 36867, B = 21235474, arrivals 107/107. -/
theorem cell5_arrivals :
    iter 107 21235474 = 1 ∧ iter 107 191119265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21235474 ↔ P 191119265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 19, value 2391689. -/
theorem cell5_meet : iter 19 21235474 = iter 19 191119265 := by
  decide +kernel
/-- Cell 6 at j = 576: u = 99 + 576*128 = 73827, B = 42524434, arrivals 192/146. -/
theorem cell6_arrivals :
    iter 192 42524434 = 1 ∧ iter 146 382719905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42524434 ↔ P 382719905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 191, value 2. -/
theorem cell6_meet : iter 191 42524434 = iter 191 382719905 := by
  decide +kernel
/-- Cell 7 at j = 576: u = 35 + 576*256 = 147491, B = 84954898, arrivals 117/117. -/
theorem cell7_arrivals :
    iter 117 84954898 = 1 ∧ iter 117 764594081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84954898 ↔ P 764594081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 8505083. -/
theorem cell7_meet : iter 16 84954898 = iter 16 764594081 := by
  decide +kernel
/-- Cell 8 at j = 576: u = 419 + 576*512 = 295331, B = 170110738, arrivals 72/72. -/
theorem cell8_arrivals :
    iter 72 170110738 = 1 ∧ iter 72 1530996641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170110738 ↔ P 1530996641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 12772712. -/
theorem cell8_meet : iter 18 170110738 = iter 18 1530996641 := by
  decide +kernel
/-- Cell 9 at j = 576: u = 675 + 576*1024 = 590499, B = 340127506, arrivals 149/119. -/
theorem cell9_arrivals :
    iter 149 340127506 = 1 ∧ iter 119 3061147553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 340127506 ↔ P 3061147553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 148, value 2. -/
theorem cell9_meet : iter 148 340127506 = iter 148 3061147553 := by
  decide +kernel
/-- Cell 10 at j = 576: u = 163 + 576*2048 = 1179811, B = 679571218, arrivals 93/177. -/
theorem cell10_arrivals :
    iter 93 679571218 = 1 ∧ iter 177 6116140961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 679571218 ↔ P 6116140961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 176, value 2. -/
theorem cell10_meet : iter 176 679571218 = iter 176 6116140961 := by
  decide +kernel
/-- Cell 11 at j = 576: u = 1187 + 576*4096 = 2360483, B = 1359638290, arrivals 94/197. -/
theorem cell11_arrivals :
    iter 94 1359638290 = 1 ∧ iter 197 12236744609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1359638290 ↔ P 12236744609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1359638290 ≠ iter k 12236744609 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 576: u = 7331 + 576*8192 = 4725923, B = 2722131730, arrivals 179/190. -/
theorem cell12_arrivals :
    iter 179 2722131730 = 1 ∧ iter 190 24499185569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2722131730 ↔ P 24499185569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2722131730 ≠ iter k 24499185569 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 576: u = 3235 + 576*16384 = 9440419, B = 5437681426, arrivals 153/126. -/
theorem cell13_arrivals :
    iter 153 5437681426 = 1 ∧ iter 126 48939132833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5437681426 ↔ P 48939132833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5437681426 ≠ iter k 48939132833 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 576: u = 11427 + 576*32768 = 18885795, B = 10878218002, arrivals 154/162. -/
theorem cell14_arrivals :
    iter 154 10878218002 = 1 ∧ iter 162 97903962017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10878218002 ↔ P 97903962017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 161, value 2. -/
theorem cell14_meet : iter 161 10878218002 = iter 161 97903962017 := by
  decide +kernel
/-- Cell 16 at j = 576: u = 27811 + 576*131072 = 75525283, B = 43502563090, arrivals 118/248. -/
theorem cell16_arrivals :
    iter 118 43502563090 = 1 ∧ iter 248 391523067809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43502563090 ↔ P 391523067809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 247, value 2. -/
theorem cell16_meet : iter 247 43502563090 = iter 247 391523067809 := by
  decide +kernel
/-- Cell 17 at j = 576: u = 224419 + 576*262144 = 151219363, B = 87102353170, arrivals 111/157. -/
theorem cell17_arrivals :
    iter 111 87102353170 = 1 ∧ iter 157 783921178529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 87102353170 ↔ P 783921178529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 156, value 2. -/
theorem cell17_meet : iter 156 87102353170 = iter 156 783921178529 := by
  decide +kernel
/-- Cell 18 at j = 576: u = 93347 + 576*524288 = 302083235, B = 173999943442, arrivals 128/185. -/
theorem cell18_arrivals :
    iter 128 173999943442 = 1 ∧ iter 185 1565999490977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173999943442 ↔ P 1565999490977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 173999943442 ≠ iter k 1565999490977 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 576: u = 409824419 + 576*452984832 = 261329087651, B = 150525554487058, arrivals 201/201. -/
theorem cell28_arrivals :
    iter 201 150525554487058 = 1 ∧ iter 201 1354729990383521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150525554487058 ↔ P 1354729990383521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 85, value 15768470. -/
theorem cell28_meet : iter 85 150525554487058 = iter 85 1354729990383521 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 576: [3, 4, 11, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5314834 ≠ iter k 47833505 ∧
    iter k 10627858 ≠ iter k 95650721 ∧
    iter k 1359638290 ≠ iter k 12236744609 ∧
    iter k 2722131730 ≠ iter k 24499185569 ∧
    iter k 5437681426 ≠ iter k 48939132833 ∧
    iter k 173999943442 ≠ iter k 1565999490977 :=
  ⟨cell3_never_meet k, cell4_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ576
