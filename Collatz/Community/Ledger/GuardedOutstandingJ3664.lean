set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3664.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3664, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3664 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3664.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3664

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










/-- Cell 0 at j = 3664: u = 0 + 3664*2 = 7328, B = 4221010, arrivals 73/287. -/
theorem cell0_arrivals :
    iter 73 4221010 = 1 ∧ iter 287 37989089 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4221010 ↔ P 37989089 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 286, value 2. -/
theorem cell0_meet : iter 286 4221010 = iter 286 37989089 := by
  decide +kernel
/-- Cell 1 at j = 3664: u = 1 + 3664*4 = 14657, B = 8442514, arrivals 104/74. -/
theorem cell1_arrivals :
    iter 104 8442514 = 1 ∧ iter 74 75982625 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8442514 ↔ P 75982625 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 103, value 2. -/
theorem cell1_meet : iter 103 8442514 = iter 103 75982625 := by
  decide +kernel
/-- Cell 2 at j = 3664: u = 7 + 3664*8 = 29319, B = 16887826, arrivals 75/270. -/
theorem cell2_arrivals :
    iter 75 16887826 = 1 ∧ iter 270 151990433 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16887826 ↔ P 151990433 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16887826 ≠ iter k 151990433 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3664: u = 11 + 3664*16 = 58635, B = 33773842, arrivals 90/106. -/
theorem cell3_arrivals :
    iter 90 33773842 = 1 ∧ iter 106 303964577 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33773842 ↔ P 303964577 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 105, value 2. -/
theorem cell3_meet : iter 105 33773842 = iter 105 303964577 := by
  decide +kernel
/-- Cell 4 at j = 3664: u = 19 + 3664*32 = 117267, B = 67545874, arrivals 153/180. -/
theorem cell4_arrivals :
    iter 153 67545874 = 1 ∧ iter 180 607912865 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67545874 ↔ P 607912865 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67545874 ≠ iter k 607912865 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3664: u = 3 + 3664*64 = 234499, B = 135071506, arrivals 78/181. -/
theorem cell5_arrivals :
    iter 78 135071506 = 1 ∧ iter 181 1215643553 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135071506 ↔ P 1215643553 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 135071506 ≠ iter k 1215643553 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3664: u = 99 + 3664*128 = 469091, B = 270196498, arrivals 201/182. -/
theorem cell6_arrivals :
    iter 201 270196498 = 1 ∧ iter 182 2431768481 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270196498 ↔ P 2431768481 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 270196498 ≠ iter k 2431768481 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3664: u = 35 + 3664*256 = 938019, B = 540299026, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 540299026 = 1 ∧ iter 110 4862691233 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 540299026 ↔ P 4862691233 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 54090911. -/
theorem cell7_meet : iter 16 540299026 = iter 16 4862691233 := by
  decide +kernel
/-- Cell 8 at j = 3664: u = 419 + 3664*512 = 1876387, B = 1080798994, arrivals 165/165. -/
theorem cell8_arrivals :
    iter 165 1080798994 = 1 ∧ iter 165 9727190945 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1080798994 ↔ P 9727190945 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 81151454. -/
theorem cell8_meet : iter 18 1080798994 = iter 18 9727190945 := by
  decide +kernel
/-- Cell 9 at j = 3664: u = 675 + 3664*1024 = 3752611, B = 2161504018, arrivals 112/96. -/
theorem cell9_arrivals :
    iter 112 2161504018 = 1 ∧ iter 96 19453536161 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2161504018 ↔ P 19453536161 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 111, value 2. -/
theorem cell9_meet : iter 111 2161504018 = iter 111 19453536161 := by
  decide +kernel
/-- Cell 10 at j = 3664: u = 163 + 3664*2048 = 7504035, B = 4322324242, arrivals 83/167. -/
theorem cell10_arrivals :
    iter 83 4322324242 = 1 ∧ iter 167 38900918177 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4322324242 ↔ P 38900918177 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 4322324242 = iter 166 38900918177 := by
  decide +kernel
/-- Cell 11 at j = 3664: u = 1187 + 3664*4096 = 15008931, B = 8645144338, arrivals 114/149. -/
theorem cell11_arrivals :
    iter 114 8645144338 = 1 ∧ iter 149 77806299041 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8645144338 ↔ P 77806299041 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8645144338 ≠ iter k 77806299041 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3664: u = 7331 + 3664*8192 = 30022819, B = 17293143826, arrivals 207/199. -/
theorem cell12_arrivals :
    iter 207 17293143826 = 1 ∧ iter 199 155638294433 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17293143826 ↔ P 155638294433 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 206, value 2. -/
theorem cell12_meet : iter 206 17293143826 = iter 206 155638294433 := by
  decide +kernel
/-- Cell 13 at j = 3664: u = 3235 + 3664*16384 = 60034211, B = 34579705618, arrivals 132/116. -/
theorem cell13_arrivals :
    iter 132 34579705618 = 1 ∧ iter 116 311217350561 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34579705618 ↔ P 311217350561 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 131, value 2. -/
theorem cell13_meet : iter 131 34579705618 = iter 131 311217350561 := by
  decide +kernel
/-- Cell 14 at j = 3664: u = 11427 + 3664*32768 = 120073379, B = 69162266386, arrivals 163/209. -/
theorem cell14_arrivals :
    iter 163 69162266386 = 1 ∧ iter 209 622460397473 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69162266386 ↔ P 622460397473 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 208, value 2. -/
theorem cell14_meet : iter 208 69162266386 = iter 208 622460397473 := by
  decide +kernel
/-- Cell 16 at j = 3664: u = 27811 + 3664*131072 = 480275619, B = 276638756626, arrivals 173/192. -/
theorem cell16_arrivals :
    iter 173 276638756626 = 1 ∧ iter 192 2489748809633 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276638756626 ↔ P 2489748809633 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 276638756626 ≠ iter k 2489748809633 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3664: u = 224419 + 3664*262144 = 960720035, B = 553374740242, arrivals 201/174. -/
theorem cell17_arrivals :
    iter 201 553374740242 = 1 ∧ iter 174 4980372662177 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 553374740242 ↔ P 4980372662177 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 553374740242 ≠ iter k 4980372662177 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3664: u = 93347 + 3664*524288 = 1921084579, B = 1106544717586, arrivals 137/175. -/
theorem cell18_arrivals :
    iter 137 1106544717586 = 1 ∧ iter 175 9958902458273 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1106544717586 ↔ P 9958902458273 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 174, value 2. -/
theorem cell18_meet : iter 174 1106544717586 = iter 174 9958902458273 := by
  decide +kernel
/-- Cell 28 at j = 3664: u = 409824419 + 3664*452984832 = 1660146248867, B = 956244239347474, arrivals 210/210. -/
theorem cell28_arrivals :
    iter 210 956244239347474 = 1 ∧ iter 210 8606198154127265 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 956244239347474 ↔ P 8606198154127265 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 53, value 29983972781. -/
theorem cell28_meet : iter 53 956244239347474 = iter 53 8606198154127265 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 3664: [2, 4, 5, 6, 11, 16, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16887826 ≠ iter k 151990433 ∧
    iter k 67545874 ≠ iter k 607912865 ∧
    iter k 135071506 ≠ iter k 1215643553 ∧
    iter k 270196498 ≠ iter k 2431768481 ∧
    iter k 8645144338 ≠ iter k 77806299041 ∧
    iter k 276638756626 ≠ iter k 2489748809633 ∧
    iter k 553374740242 ≠ iter k 4980372662177 :=
  ⟨cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell16_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ3664
