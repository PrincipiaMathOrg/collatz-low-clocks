set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 158.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 158, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 158 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 158.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ158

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










/-- Cell 0 at j = 158: u = 0 + 158*2 = 316, B = 182098, arrivals 62/116. -/
theorem cell0_arrivals :
    iter 62 182098 = 1 ∧ iter 116 1638881 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 182098 ↔ P 1638881 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 115, value 2. -/
theorem cell0_meet : iter 115 182098 = iter 115 1638881 := by
  decide +kernel
/-- Cell 1 at j = 158: u = 1 + 158*4 = 633, B = 364690, arrivals 98/117. -/
theorem cell1_arrivals :
    iter 98 364690 = 1 ∧ iter 117 3282209 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 364690 ↔ P 3282209 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 364690 ≠ iter k 3282209 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 158: u = 7 + 158*8 = 1271, B = 732178, arrivals 156/83. -/
theorem cell2_arrivals :
    iter 156 732178 = 1 ∧ iter 83 6589601 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 732178 ↔ P 6589601 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 732178 ≠ iter k 6589601 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 158: u = 11 + 158*16 = 2539, B = 1462546, arrivals 81/100. -/
theorem cell3_arrivals :
    iter 81 1462546 = 1 ∧ iter 100 13162913 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1462546 ↔ P 13162913 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 1462546 ≠ iter k 13162913 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 158: u = 19 + 158*32 = 5075, B = 2923282, arrivals 66/101. -/
theorem cell4_arrivals :
    iter 66 2923282 = 1 ∧ iter 101 26309537 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2923282 ↔ P 26309537 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 2923282 ≠ iter k 26309537 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 158: u = 3 + 158*64 = 10115, B = 5826322, arrivals 140/140. -/
theorem cell5_arrivals :
    iter 140 5826322 = 1 ∧ iter 140 52436897 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5826322 ↔ P 52436897 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 33, value 29198. -/
theorem cell5_meet : iter 33 5826322 = iter 33 52436897 := by
  decide +kernel
/-- Cell 6 at j = 158: u = 99 + 158*128 = 20323, B = 11706130, arrivals 133/133. -/
theorem cell6_arrivals :
    iter 133 11706130 = 1 ∧ iter 133 105355169 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11706130 ↔ P 105355169 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 57, value 150518. -/
theorem cell6_meet : iter 57 11706130 = iter 57 105355169 := by
  decide +kernel
/-- Cell 7 at j = 158: u = 35 + 158*256 = 40483, B = 23318290, arrivals 104/69. -/
theorem cell7_arrivals :
    iter 104 23318290 = 1 ∧ iter 69 209864609 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23318290 ↔ P 209864609 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 23318290 ≠ iter k 209864609 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 158: u = 419 + 158*512 = 81315, B = 46837522, arrivals 227/227. -/
theorem cell8_arrivals :
    iter 227 46837522 = 1 ∧ iter 227 421537697 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46837522 ↔ P 421537697 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 5275172. -/
theorem cell8_meet : iter 19 46837522 = iter 19 421537697 := by
  decide +kernel
/-- Cell 9 at j = 158: u = 675 + 158*1024 = 162467, B = 93581074, arrivals 144/144. -/
theorem cell9_arrivals :
    iter 144 93581074 = 1 ∧ iter 144 842229665 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 93581074 ↔ P 842229665 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 78, value 47. -/
theorem cell9_meet : iter 78 93581074 = iter 78 842229665 := by
  decide +kernel
/-- Cell 10 at j = 158: u = 163 + 158*2048 = 323747, B = 186478354, arrivals 145/121. -/
theorem cell10_arrivals :
    iter 145 186478354 = 1 ∧ iter 121 1678305185 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186478354 ↔ P 1678305185 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 144, value 2. -/
theorem cell10_meet : iter 144 186478354 = iter 144 1678305185 := by
  decide +kernel
/-- Cell 11 at j = 158: u = 1187 + 158*4096 = 648355, B = 373452562, arrivals 119/119. -/
theorem cell11_arrivals :
    iter 119 373452562 = 1 ∧ iter 119 3361073057 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 373452562 ↔ P 3361073057 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 33, value 623828. -/
theorem cell11_meet : iter 33 373452562 = iter 33 3361073057 := by
  decide +kernel
/-- Cell 12 at j = 158: u = 7331 + 158*8192 = 1301667, B = 749760274, arrivals 71/109. -/
theorem cell12_arrivals :
    iter 71 749760274 = 1 ∧ iter 109 6747842465 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 749760274 ↔ P 6747842465 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 108, value 2. -/
theorem cell12_meet : iter 108 749760274 = iter 108 6747842465 := by
  decide +kernel
/-- Cell 13 at j = 158: u = 3235 + 158*16384 = 2591907, B = 1492938514, arrivals 197/175. -/
theorem cell13_arrivals :
    iter 197 1492938514 = 1 ∧ iter 175 13436446625 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1492938514 ↔ P 13436446625 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 196, value 2. -/
theorem cell13_meet : iter 196 1492938514 = iter 196 13436446625 := by
  decide +kernel
/-- Cell 14 at j = 158: u = 11427 + 158*32768 = 5188771, B = 2988732178, arrivals 214/149. -/
theorem cell14_arrivals :
    iter 214 2988732178 = 1 ∧ iter 149 26898589601 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2988732178 ↔ P 26898589601 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 2988732178 ≠ iter k 26898589601 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 158: u = 27811 + 158*131072 = 20737187, B = 11944619794, arrivals 105/127. -/
theorem cell16_arrivals :
    iter 105 11944619794 = 1 ∧ iter 127 107501578145 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11944619794 ↔ P 107501578145 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 126, value 2. -/
theorem cell16_meet : iter 126 11944619794 = iter 126 107501578145 := by
  decide +kernel
/-- Cell 17 at j = 158: u = 224419 + 158*262144 = 41643171, B = 23986466578, arrivals 133/128. -/
theorem cell17_arrivals :
    iter 133 23986466578 = 1 ∧ iter 128 215878199201 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23986466578 ↔ P 215878199201 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 23986466578 ≠ iter k 215878199201 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 158: u = 93347 + 158*524288 = 82930851, B = 47768170258, arrivals 129/199. -/
theorem cell18_arrivals :
    iter 129 47768170258 = 1 ∧ iter 199 429913532321 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47768170258 ↔ P 429913532321 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 198, value 2. -/
theorem cell18_meet : iter 198 47768170258 = iter 198 429913532321 := by
  decide +kernel
/-- Cell 28 at j = 158: u = 409824419 + 158*452984832 = 71981427875, B = 41461302456082, arrivals 204/204. -/
theorem cell28_arrivals :
    iter 204 41461302456082 = 1 ∧ iter 204 373151722104737 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41461302456082 ↔ P 373151722104737 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 76, value 741260657. -/
theorem cell28_meet : iter 76 41461302456082 = iter 76 373151722104737 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 158: [1, 2, 3, 4, 7, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 364690 ≠ iter k 3282209 ∧
    iter k 732178 ≠ iter k 6589601 ∧
    iter k 1462546 ≠ iter k 13162913 ∧
    iter k 2923282 ≠ iter k 26309537 ∧
    iter k 23318290 ≠ iter k 209864609 ∧
    iter k 2988732178 ≠ iter k 26898589601 ∧
    iter k 23986466578 ≠ iter k 215878199201 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell7_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ158
