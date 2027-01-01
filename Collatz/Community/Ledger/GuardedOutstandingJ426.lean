set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 426.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 426, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 426 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 426.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ426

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










/-- Cell 0 at j = 426: u = 0 + 426*2 = 852, B = 490834, arrivals 127/119. -/
theorem cell0_arrivals :
    iter 127 490834 = 1 ∧ iter 119 4417505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490834 ↔ P 4417505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 126, value 2. -/
theorem cell0_meet : iter 126 490834 = iter 126 4417505 := by
  decide +kernel
/-- Cell 1 at j = 426: u = 1 + 426*4 = 1705, B = 982162, arrivals 204/139. -/
theorem cell1_arrivals :
    iter 204 982162 = 1 ∧ iter 139 8839457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 982162 ↔ P 8839457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 982162 ≠ iter k 8839457 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 426: u = 7 + 426*8 = 3415, B = 1967122, arrivals 75/113. -/
theorem cell2_arrivals :
    iter 75 1967122 = 1 ∧ iter 113 17704097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1967122 ↔ P 17704097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 112, value 2. -/
theorem cell2_meet : iter 112 1967122 = iter 112 17704097 := by
  decide +kernel
/-- Cell 3 at j = 426: u = 11 + 426*16 = 6827, B = 3932434, arrivals 168/130. -/
theorem cell3_arrivals :
    iter 168 3932434 = 1 ∧ iter 130 35391905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3932434 ↔ P 35391905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 167, value 2. -/
theorem cell3_meet : iter 167 3932434 = iter 167 35391905 := by
  decide +kernel
/-- Cell 4 at j = 426: u = 19 + 426*32 = 13651, B = 7863058, arrivals 50/123. -/
theorem cell4_arrivals :
    iter 50 7863058 = 1 ∧ iter 123 70767521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7863058 ↔ P 70767521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 7863058 ≠ iter k 70767521 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 426: u = 3 + 426*64 = 27267, B = 15705874, arrivals 132/132. -/
theorem cell5_arrivals :
    iter 132 15705874 = 1 ∧ iter 132 141352865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15705874 ↔ P 141352865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 109, value 344. -/
theorem cell5_meet : iter 109 15705874 = iter 109 141352865 := by
  decide +kernel
/-- Cell 6 at j = 426: u = 99 + 426*128 = 54627, B = 31465234, arrivals 163/87. -/
theorem cell6_arrivals :
    iter 163 31465234 = 1 ∧ iter 87 283187105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31465234 ↔ P 283187105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 162, value 2. -/
theorem cell6_meet : iter 162 31465234 = iter 162 283187105 := by
  decide +kernel
/-- Cell 7 at j = 426: u = 35 + 426*256 = 109091, B = 62836498, arrivals 145/126. -/
theorem cell7_arrivals :
    iter 145 62836498 = 1 ∧ iter 126 565528481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62836498 ↔ P 565528481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 62836498 ≠ iter k 565528481 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 426: u = 419 + 426*512 = 218531, B = 125873938, arrivals 138/138. -/
theorem cell8_arrivals :
    iter 138 125873938 = 1 ∧ iter 138 1132865441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125873938 ↔ P 1132865441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 31897820. -/
theorem cell8_meet : iter 21 125873938 = iter 21 1132865441 := by
  decide +kernel
/-- Cell 9 at j = 426: u = 675 + 426*1024 = 436899, B = 251653906, arrivals 193/212. -/
theorem cell9_arrivals :
    iter 193 251653906 = 1 ∧ iter 212 2264885153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251653906 ↔ P 2264885153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 251653906 ≠ iter k 2264885153 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 426: u = 163 + 426*2048 = 872611, B = 502624018, arrivals 175/205. -/
theorem cell10_arrivals :
    iter 175 502624018 = 1 ∧ iter 205 4523616161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502624018 ↔ P 4523616161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 204, value 2. -/
theorem cell10_meet : iter 204 502624018 = iter 204 4523616161 := by
  decide +kernel
/-- Cell 11 at j = 426: u = 1187 + 426*4096 = 1746083, B = 1005743890, arrivals 168/168. -/
theorem cell11_arrivals :
    iter 168 1005743890 = 1 ∧ iter 168 9051695009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1005743890 ↔ P 9051695009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 43, value 10764317. -/
theorem cell11_meet : iter 43 1005743890 = iter 43 9051695009 := by
  decide +kernel
/-- Cell 12 at j = 426: u = 7331 + 426*8192 = 3497123, B = 2014342930, arrivals 112/169. -/
theorem cell12_arrivals :
    iter 112 2014342930 = 1 ∧ iter 169 18129086369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2014342930 ↔ P 18129086369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2014342930 ≠ iter k 18129086369 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 426: u = 3235 + 426*16384 = 6982819, B = 4022103826, arrivals 113/113. -/
theorem cell13_arrivals :
    iter 113 4022103826 = 1 ∧ iter 113 36198934433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4022103826 ↔ P 36198934433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 72, value 1150544. -/
theorem cell13_meet : iter 72 4022103826 = iter 72 36198934433 := by
  decide +kernel
/-- Cell 14 at j = 426: u = 11427 + 426*32768 = 13970595, B = 8047062802, arrivals 217/179. -/
theorem cell14_arrivals :
    iter 217 8047062802 = 1 ∧ iter 179 72423565217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8047062802 ↔ P 72423565217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 216, value 2. -/
theorem cell14_meet : iter 216 8047062802 = iter 216 72423565217 := by
  decide +kernel
/-- Cell 16 at j = 426: u = 27811 + 426*131072 = 55864483, B = 32177942290, arrivals 81/81. -/
theorem cell16_arrivals :
    iter 81 32177942290 = 1 ∧ iter 81 289601480609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32177942290 ↔ P 289601480609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 40313315. -/
theorem cell16_meet : iter 35 32177942290 = iter 35 289601480609 := by
  decide +kernel
/-- Cell 17 at j = 426: u = 224419 + 426*262144 = 111897763, B = 64453111570, arrivals 90/196. -/
theorem cell17_arrivals :
    iter 90 64453111570 = 1 ∧ iter 196 580078004129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64453111570 ↔ P 580078004129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 195, value 2. -/
theorem cell17_meet : iter 195 64453111570 = iter 195 580078004129 := by
  decide +kernel
/-- Cell 18 at j = 426: u = 93347 + 426*524288 = 223440035, B = 128701460242, arrivals 118/118. -/
theorem cell18_arrivals :
    iter 118 128701460242 = 1 ∧ iter 118 1158313142177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128701460242 ↔ P 1158313142177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 61, value 1276877. -/
theorem cell18_meet : iter 61 128701460242 = iter 61 1158313142177 := by
  decide +kernel
/-- Cell 28 at j = 426: u = 409824419 + 426*452984832 = 193381362851, B = 111387665002258, arrivals 207/202. -/
theorem cell28_arrivals :
    iter 207 111387665002258 = 1 ∧ iter 202 1002488985020321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111387665002258 ↔ P 1002488985020321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 111387665002258 ≠ iter k 1002488985020321 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 6 opposite-parity cells at j = 426: [1, 4, 7, 9, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 982162 ≠ iter k 8839457 ∧
    iter k 7863058 ≠ iter k 70767521 ∧
    iter k 62836498 ≠ iter k 565528481 ∧
    iter k 251653906 ≠ iter k 2264885153 ∧
    iter k 2014342930 ≠ iter k 18129086369 ∧
    iter k 111387665002258 ≠ iter k 1002488985020321 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ426
