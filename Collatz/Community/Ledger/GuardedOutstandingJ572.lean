set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 572.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 572, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 572 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 572.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ572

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










/-- Cell 0 at j = 572: u = 0 + 572*2 = 1144, B = 659026, arrivals 83/97. -/
theorem cell0_arrivals :
    iter 83 659026 = 1 ∧ iter 97 5931233 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 659026 ↔ P 5931233 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 96, value 2. -/
theorem cell0_meet : iter 96 659026 = iter 96 5931233 := by
  decide +kernel
/-- Cell 1 at j = 572: u = 1 + 572*4 = 2289, B = 1318546, arrivals 141/65. -/
theorem cell1_arrivals :
    iter 141 1318546 = 1 ∧ iter 65 11866913 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1318546 ↔ P 11866913 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 140, value 2. -/
theorem cell1_meet : iter 140 1318546 = iter 140 11866913 := by
  decide +kernel
/-- Cell 2 at j = 572: u = 7 + 572*8 = 4583, B = 2639890, arrivals 85/85. -/
theorem cell2_arrivals :
    iter 85 2639890 = 1 ∧ iter 85 23759009 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2639890 ↔ P 23759009 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 75, value 11. -/
theorem cell2_meet : iter 75 2639890 = iter 75 23759009 := by
  decide +kernel
/-- Cell 3 at j = 572: u = 11 + 572*16 = 9163, B = 5277970, arrivals 100/100. -/
theorem cell3_arrivals :
    iter 100 5277970 = 1 ∧ iter 100 47501729 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5277970 ↔ P 47501729 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 46, value 63551. -/
theorem cell3_meet : iter 46 5277970 = iter 46 47501729 := by
  decide +kernel
/-- Cell 4 at j = 572: u = 19 + 572*32 = 18323, B = 10554130, arrivals 71/71. -/
theorem cell4_arrivals :
    iter 71 10554130 = 1 ∧ iter 71 94987169 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10554130 ↔ P 94987169 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 26, value 752213. -/
theorem cell4_meet : iter 26 10554130 = iter 26 94987169 := by
  decide +kernel
/-- Cell 5 at j = 572: u = 3 + 572*64 = 36611, B = 21088018, arrivals 118/118. -/
theorem cell5_arrivals :
    iter 118 21088018 = 1 ∧ iter 118 189792161 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21088018 ↔ P 189792161 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 5072564. -/
theorem cell5_meet : iter 29 21088018 = iter 29 189792161 := by
  decide +kernel
/-- Cell 6 at j = 572: u = 99 + 572*128 = 73315, B = 42229522, arrivals 135/119. -/
theorem cell6_arrivals :
    iter 135 42229522 = 1 ∧ iter 119 380065697 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42229522 ↔ P 380065697 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 134, value 2. -/
theorem cell6_meet : iter 134 42229522 = iter 134 380065697 := by
  decide +kernel
/-- Cell 7 at j = 572: u = 35 + 572*256 = 146467, B = 84365074, arrivals 120/120. -/
theorem cell7_arrivals :
    iter 120 84365074 = 1 ∧ iter 120 759285665 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 84365074 ↔ P 759285665 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 8446034. -/
theorem cell7_meet : iter 16 84365074 = iter 16 759285665 := by
  decide +kernel
/-- Cell 8 at j = 572: u = 419 + 572*512 = 293283, B = 168931090, arrivals 75/137. -/
theorem cell8_arrivals :
    iter 75 168931090 = 1 ∧ iter 137 1520379809 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 168931090 ↔ P 1520379809 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 136, value 2. -/
theorem cell8_meet : iter 136 168931090 = iter 136 1520379809 := by
  decide +kernel
/-- Cell 9 at j = 572: u = 675 + 572*1024 = 586403, B = 337768210, arrivals 149/138. -/
theorem cell9_arrivals :
    iter 149 337768210 = 1 ∧ iter 138 3039913889 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 337768210 ↔ P 3039913889 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 337768210 ≠ iter k 3039913889 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 572: u = 163 + 572*2048 = 1171619, B = 674852626, arrivals 93/223. -/
theorem cell10_arrivals :
    iter 93 674852626 = 1 ∧ iter 223 6073673633 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 674852626 ↔ P 6073673633 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 222, value 2. -/
theorem cell10_meet : iter 222 674852626 = iter 222 6073673633 := by
  decide +kernel
/-- Cell 11 at j = 572: u = 1187 + 572*4096 = 2344099, B = 1350201106, arrivals 94/94. -/
theorem cell11_arrivals :
    iter 94 1350201106 = 1 ∧ iter 94 12151809953 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1350201106 ↔ P 12151809953 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 26, value 10692362. -/
theorem cell11_meet : iter 26 1350201106 = iter 26 12151809953 := by
  decide +kernel
/-- Cell 12 at j = 572: u = 7331 + 572*8192 = 4693155, B = 2703257362, arrivals 95/263. -/
theorem cell12_arrivals :
    iter 95 2703257362 = 1 ∧ iter 263 24329316257 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2703257362 ↔ P 24329316257 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 262, value 2. -/
theorem cell12_meet : iter 262 2703257362 = iter 262 24329316257 := by
  decide +kernel
/-- Cell 13 at j = 572: u = 3235 + 572*16384 = 9374883, B = 5399932690, arrivals 237/180. -/
theorem cell13_arrivals :
    iter 237 5399932690 = 1 ∧ iter 180 48599394209 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5399932690 ↔ P 48599394209 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5399932690 ≠ iter k 48599394209 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 572: u = 11427 + 572*32768 = 18754723, B = 10802720530, arrivals 127/127. -/
theorem cell14_arrivals :
    iter 127 10802720530 = 1 ∧ iter 127 97224484769 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10802720530 ↔ P 97224484769 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 41, value 5709620. -/
theorem cell14_meet : iter 41 10802720530 = iter 41 97224484769 := by
  decide +kernel
/-- Cell 16 at j = 572: u = 27811 + 572*131072 = 75000995, B = 43200573202, arrivals 183/145. -/
theorem cell16_arrivals :
    iter 183 43200573202 = 1 ∧ iter 145 388805158817 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43200573202 ↔ P 388805158817 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 182, value 2. -/
theorem cell16_meet : iter 182 43200573202 = iter 182 388805158817 := by
  decide +kernel
/-- Cell 17 at j = 572: u = 224419 + 572*262144 = 150170787, B = 86498373394, arrivals 203/146. -/
theorem cell17_arrivals :
    iter 203 86498373394 = 1 ∧ iter 146 778485360545 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 86498373394 ↔ P 778485360545 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 86498373394 ≠ iter k 778485360545 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 572: u = 93347 + 572*524288 = 299986083, B = 172791983890, arrivals 231/204. -/
theorem cell18_arrivals :
    iter 231 172791983890 = 1 ∧ iter 204 1555127855009 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 172791983890 ↔ P 1555127855009 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 172791983890 ≠ iter k 1555127855009 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 572: u = 409824419 + 572*452984832 = 259517148323, B = 149481877434130, arrivals 152/152. -/
theorem cell28_arrivals :
    iter 152 149481877434130 = 1 ∧ iter 152 1345336896907169 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 149481877434130 ↔ P 1345336896907169 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 102, value 87095. -/
theorem cell28_meet : iter 102 149481877434130 = iter 102 1345336896907169 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 572: [9, 13, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 337768210 ≠ iter k 3039913889 ∧
    iter k 5399932690 ≠ iter k 48599394209 ∧
    iter k 86498373394 ≠ iter k 778485360545 ∧
    iter k 172791983890 ≠ iter k 1555127855009 :=
  ⟨cell9_never_meet k, cell13_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ572
