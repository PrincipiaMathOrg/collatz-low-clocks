set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 587.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 587, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 587 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 587.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ587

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










/-- Cell 0 at j = 587: u = 0 + 587*2 = 1174, B = 676306, arrivals 59/167. -/
theorem cell0_arrivals :
    iter 59 676306 = 1 ∧ iter 167 6086753 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 676306 ↔ P 6086753 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 166, value 2. -/
theorem cell0_meet : iter 166 676306 = iter 166 6086753 := by
  decide +kernel
/-- Cell 1 at j = 587: u = 1 + 587*4 = 2349, B = 1353106, arrivals 149/111. -/
theorem cell1_arrivals :
    iter 149 1353106 = 1 ∧ iter 111 12177953 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1353106 ↔ P 12177953 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 148, value 2. -/
theorem cell1_meet : iter 148 1353106 = iter 148 12177953 := by
  decide +kernel
/-- Cell 2 at j = 587: u = 7 + 587*8 = 4703, B = 2709010, arrivals 131/234. -/
theorem cell2_arrivals :
    iter 131 2709010 = 1 ∧ iter 234 24381089 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2709010 ↔ P 24381089 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2709010 ≠ iter k 24381089 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 587: u = 11 + 587*16 = 9403, B = 5416210, arrivals 124/159. -/
theorem cell3_arrivals :
    iter 124 5416210 = 1 ∧ iter 159 48745889 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5416210 ↔ P 48745889 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 5416210 ≠ iter k 48745889 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 587: u = 19 + 587*32 = 18803, B = 10830610, arrivals 95/114. -/
theorem cell4_arrivals :
    iter 95 10830610 = 1 ∧ iter 114 97475489 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10830610 ↔ P 97475489 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 10830610 ≠ iter k 97475489 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 587: u = 3 + 587*64 = 37571, B = 21640978, arrivals 148/118. -/
theorem cell5_arrivals :
    iter 148 21640978 = 1 ∧ iter 118 194768801 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21640978 ↔ P 194768801 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 147, value 2. -/
theorem cell5_meet : iter 147 21640978 = iter 147 194768801 := by
  decide +kernel
/-- Cell 6 at j = 587: u = 99 + 587*128 = 75235, B = 43335442, arrivals 173/192. -/
theorem cell6_arrivals :
    iter 173 43335442 = 1 ∧ iter 192 390018977 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43335442 ↔ P 390018977 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 43335442 ≠ iter k 390018977 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 587: u = 35 + 587*256 = 150307, B = 86576914, arrivals 174/55. -/
theorem cell7_arrivals :
    iter 174 86576914 = 1 ∧ iter 55 779192225 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86576914 ↔ P 779192225 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 86576914 ≠ iter k 779192225 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 587: u = 419 + 587*512 = 300963, B = 173354770, arrivals 99/164. -/
theorem cell8_arrivals :
    iter 99 173354770 = 1 ∧ iter 164 1560192929 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 173354770 ↔ P 1560192929 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 173354770 ≠ iter k 1560192929 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 587: u = 675 + 587*1024 = 601763, B = 346615570, arrivals 68/119. -/
theorem cell9_arrivals :
    iter 68 346615570 = 1 ∧ iter 119 3119540129 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 346615570 ↔ P 3119540129 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 346615570 ≠ iter k 3119540129 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 587: u = 163 + 587*2048 = 1202339, B = 692547346, arrivals 158/123. -/
theorem cell10_arrivals :
    iter 158 692547346 = 1 ∧ iter 123 6232926113 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 692547346 ↔ P 6232926113 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 692547346 ≠ iter k 6232926113 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 587: u = 1187 + 587*4096 = 2405539, B = 1385590546, arrivals 140/170. -/
theorem cell11_arrivals :
    iter 140 1385590546 = 1 ∧ iter 170 12470314913 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1385590546 ↔ P 12470314913 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 169, value 2. -/
theorem cell11_meet : iter 169 1385590546 = iter 169 12470314913 := by
  decide +kernel
/-- Cell 12 at j = 587: u = 7331 + 587*8192 = 4816035, B = 2774036242, arrivals 187/168. -/
theorem cell12_arrivals :
    iter 187 2774036242 = 1 ∧ iter 168 24966326177 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2774036242 ↔ P 24966326177 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2774036242 ≠ iter k 24966326177 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 587: u = 3235 + 587*16384 = 9620643, B = 5541490450, arrivals 126/142. -/
theorem cell13_arrivals :
    iter 126 5541490450 = 1 ∧ iter 142 49873414049 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5541490450 ↔ P 49873414049 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 141, value 2. -/
theorem cell13_meet : iter 141 5541490450 = iter 141 49873414049 := by
  decide +kernel
/-- Cell 14 at j = 587: u = 11427 + 587*32768 = 19246243, B = 11085836050, arrivals 170/349. -/
theorem cell14_arrivals :
    iter 170 11085836050 = 1 ∧ iter 349 99772524449 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11085836050 ↔ P 99772524449 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 11085836050 ≠ iter k 99772524449 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 587: u = 27811 + 587*131072 = 76967075, B = 44333035282, arrivals 129/91. -/
theorem cell16_arrivals :
    iter 129 44333035282 = 1 ∧ iter 91 398997317537 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44333035282 ↔ P 398997317537 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 128, value 2. -/
theorem cell16_meet : iter 128 44333035282 = iter 128 398997317537 := by
  decide +kernel
/-- Cell 17 at j = 587: u = 224419 + 587*262144 = 154102947, B = 88763297554, arrivals 146/176. -/
theorem cell17_arrivals :
    iter 146 88763297554 = 1 ∧ iter 176 798869677985 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88763297554 ↔ P 798869677985 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 175, value 2. -/
theorem cell17_meet : iter 175 88763297554 = iter 175 798869677985 := by
  decide +kernel
/-- Cell 18 at j = 587: u = 93347 + 587*524288 = 307850403, B = 177321832210, arrivals 166/204. -/
theorem cell18_arrivals :
    iter 166 177321832210 = 1 ∧ iter 204 1595896489889 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 177321832210 ↔ P 1595896489889 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 203, value 2. -/
theorem cell18_meet : iter 203 177321832210 = iter 203 1595896489889 := by
  decide +kernel
/-- Cell 28 at j = 587: u = 409824419 + 587*452984832 = 266311920803, B = 153395666382610, arrivals 266/266. -/
theorem cell28_arrivals :
    iter 266 153395666382610 = 1 ∧ iter 266 1380560997443489 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153395666382610 ↔ P 1380560997443489 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 96, value 1389940607. -/
theorem cell28_meet : iter 96 153395666382610 = iter 96 1380560997443489 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 587: [2, 3, 4, 6, 7, 8, 9, 10, 12, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2709010 ≠ iter k 24381089 ∧
    iter k 5416210 ≠ iter k 48745889 ∧
    iter k 10830610 ≠ iter k 97475489 ∧
    iter k 43335442 ≠ iter k 390018977 ∧
    iter k 86576914 ≠ iter k 779192225 ∧
    iter k 173354770 ≠ iter k 1560192929 ∧
    iter k 346615570 ≠ iter k 3119540129 ∧
    iter k 692547346 ≠ iter k 6232926113 ∧
    iter k 2774036242 ≠ iter k 24966326177 ∧
    iter k 11085836050 ≠ iter k 99772524449 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ587
