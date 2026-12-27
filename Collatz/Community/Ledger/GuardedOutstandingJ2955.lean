set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2955.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2955, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2955 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2955.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2955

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










/-- Cell 0 at j = 2955: u = 0 + 2955*2 = 5910, B = 3404242, arrivals 87/79. -/
theorem cell0_arrivals :
    iter 87 3404242 = 1 ∧ iter 79 30638177 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3404242 ↔ P 30638177 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 86, value 2. -/
theorem cell0_meet : iter 86 3404242 = iter 86 30638177 := by
  decide +kernel
/-- Cell 1 at j = 2955: u = 1 + 2955*4 = 11821, B = 6808978, arrivals 145/88. -/
theorem cell1_arrivals :
    iter 145 6808978 = 1 ∧ iter 88 61280801 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6808978 ↔ P 61280801 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6808978 ≠ iter k 61280801 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2955: u = 7 + 2955*8 = 23647, B = 13620754, arrivals 119/249. -/
theorem cell2_arrivals :
    iter 119 13620754 = 1 ∧ iter 249 122586785 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13620754 ↔ P 122586785 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 248, value 2. -/
theorem cell2_meet : iter 248 13620754 = iter 248 122586785 := by
  decide +kernel
/-- Cell 3 at j = 2955: u = 11 + 2955*16 = 47291, B = 27239698, arrivals 90/166. -/
theorem cell3_arrivals :
    iter 90 27239698 = 1 ∧ iter 166 245157281 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27239698 ↔ P 245157281 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 165, value 2. -/
theorem cell3_meet : iter 165 27239698 = iter 165 245157281 := by
  decide +kernel
/-- Cell 4 at j = 2955: u = 19 + 2955*32 = 94579, B = 54477586, arrivals 91/178. -/
theorem cell4_arrivals :
    iter 91 54477586 = 1 ∧ iter 178 490298273 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54477586 ↔ P 490298273 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 54477586 ≠ iter k 490298273 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2955: u = 3 + 2955*64 = 189123, B = 108934930, arrivals 144/84. -/
theorem cell5_arrivals :
    iter 144 108934930 = 1 ∧ iter 84 980414369 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108934930 ↔ P 980414369 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 143, value 2. -/
theorem cell5_meet : iter 143 108934930 = iter 143 980414369 := by
  decide +kernel
/-- Cell 6 at j = 2955: u = 99 + 2955*128 = 378339, B = 217923346, arrivals 169/169. -/
theorem cell6_arrivals :
    iter 169 217923346 = 1 ∧ iter 169 1961310113 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217923346 ↔ P 1961310113 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 65, value 10946. -/
theorem cell6_meet : iter 65 217923346 = iter 65 1961310113 := by
  decide +kernel
/-- Cell 7 at j = 2955: u = 35 + 2955*256 = 756515, B = 435752722, arrivals 216/124. -/
theorem cell7_arrivals :
    iter 216 435752722 = 1 ∧ iter 124 3921774497 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 435752722 ↔ P 3921774497 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 215, value 2. -/
theorem cell7_meet : iter 215 435752722 = iter 215 3921774497 := by
  decide +kernel
/-- Cell 8 at j = 2955: u = 419 + 2955*512 = 1513379, B = 871706386, arrivals 152/125. -/
theorem cell8_arrivals :
    iter 152 871706386 = 1 ∧ iter 125 7845357473 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 871706386 ↔ P 7845357473 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 871706386 ≠ iter k 7845357473 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2955: u = 675 + 2955*1024 = 3026595, B = 1743318802, arrivals 164/148. -/
theorem cell9_arrivals :
    iter 164 1743318802 = 1 ∧ iter 148 15689869217 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1743318802 ↔ P 15689869217 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 163, value 2. -/
theorem cell9_meet : iter 163 1743318802 = iter 163 15689869217 := by
  decide +kernel
/-- Cell 10 at j = 2955: u = 163 + 2955*2048 = 6052003, B = 3485953810, arrivals 97/97. -/
theorem cell10_arrivals :
    iter 97 3485953810 = 1 ∧ iter 97 31373584289 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3485953810 ↔ P 31373584289 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 36, value 2183645. -/
theorem cell10_meet : iter 36 3485953810 = iter 36 31373584289 := by
  decide +kernel
/-- Cell 11 at j = 2955: u = 1187 + 2955*4096 = 12104867, B = 6972403474, arrivals 150/150. -/
theorem cell11_arrivals :
    iter 150 6972403474 = 1 ∧ iter 150 62751631265 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6972403474 ↔ P 62751631265 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 54, value 2951459. -/
theorem cell11_meet : iter 54 6972403474 = iter 54 62751631265 := by
  decide +kernel
/-- Cell 12 at j = 2955: u = 7331 + 2955*8192 = 24214691, B = 13947662098, arrivals 99/137. -/
theorem cell12_arrivals :
    iter 99 13947662098 = 1 ∧ iter 137 125528958881 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13947662098 ↔ P 125528958881 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 136, value 2. -/
theorem cell12_meet : iter 136 13947662098 = iter 136 125528958881 := by
  decide +kernel
/-- Cell 13 at j = 2955: u = 3235 + 2955*16384 = 48417955, B = 27888742162, arrivals 130/130. -/
theorem cell13_arrivals :
    iter 130 27888742162 = 1 ∧ iter 130 250998679457 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27888742162 ↔ P 250998679457 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 39, value 19653581. -/
theorem cell13_meet : iter 39 27888742162 = iter 39 250998679457 := by
  decide +kernel
/-- Cell 14 at j = 2955: u = 11427 + 2955*32768 = 96840867, B = 55780339474, arrivals 169/131. -/
theorem cell14_arrivals :
    iter 169 55780339474 = 1 ∧ iter 131 502023055265 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55780339474 ↔ P 502023055265 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 168, value 2. -/
theorem cell14_meet : iter 168 55780339474 = iter 168 502023055265 := by
  decide +kernel
/-- Cell 16 at j = 2955: u = 27811 + 2955*131072 = 387345571, B = 223111048978, arrivals 171/171. -/
theorem cell16_arrivals :
    iter 171 223111048978 = 1 ∧ iter 171 2007999440801 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223111048978 ↔ P 2007999440801 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 53, value 2331956. -/
theorem cell16_meet : iter 53 223111048978 = iter 53 2007999440801 := by
  decide +kernel
/-- Cell 17 at j = 2955: u = 224419 + 2955*262144 = 774859939, B = 446319324946, arrivals 237/226. -/
theorem cell17_arrivals :
    iter 237 446319324946 = 1 ∧ iter 226 4016873924513 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 446319324946 ↔ P 4016873924513 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 446319324946 ≠ iter k 4016873924513 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2955: u = 93347 + 2955*524288 = 1549364387, B = 892433886994, arrivals 135/219. -/
theorem cell18_arrivals :
    iter 135 892433886994 = 1 ∧ iter 219 8031904982945 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 892433886994 ↔ P 8031904982945 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 218, value 2. -/
theorem cell18_meet : iter 218 892433886994 = iter 218 8031904982945 := by
  decide +kernel
/-- Cell 28 at j = 2955: u = 409824419 + 2955*452984832 = 1338980002979, B = 771252481715986, arrivals 243/162. -/
theorem cell28_arrivals :
    iter 243 771252481715986 = 1 ∧ iter 162 6941272335443873 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 771252481715986 ↔ P 6941272335443873 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 771252481715986 ≠ iter k 6941272335443873 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 2955: [1, 4, 8, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6808978 ≠ iter k 61280801 ∧
    iter k 54477586 ≠ iter k 490298273 ∧
    iter k 871706386 ≠ iter k 7845357473 ∧
    iter k 446319324946 ≠ iter k 4016873924513 ∧
    iter k 771252481715986 ≠ iter k 6941272335443873 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell8_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2955
