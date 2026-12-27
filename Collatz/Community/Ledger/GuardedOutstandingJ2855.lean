set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2855.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2855, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2855 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2855.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2855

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










/-- Cell 0 at j = 2855: u = 0 + 2855*2 = 5710, B = 3289042, arrivals 101/79. -/
theorem cell0_arrivals :
    iter 101 3289042 = 1 ∧ iter 79 29601377 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3289042 ↔ P 29601377 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 3289042 = iter 100 29601377 := by
  decide +kernel
/-- Cell 1 at j = 2855: u = 1 + 2855*4 = 11421, B = 6578578, arrivals 64/99. -/
theorem cell1_arrivals :
    iter 64 6578578 = 1 ∧ iter 99 59207201 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6578578 ↔ P 59207201 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 6578578 ≠ iter k 59207201 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2855: u = 7 + 2855*8 = 22847, B = 13159954, arrivals 138/138. -/
theorem cell2_arrivals :
    iter 138 13159954 = 1 ∧ iter 138 118439585 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13159954 ↔ P 118439585 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 28, value 703451. -/
theorem cell2_meet : iter 28 13159954 = iter 28 118439585 := by
  decide +kernel
/-- Cell 3 at j = 2855: u = 11 + 2855*16 = 45691, B = 26318098, arrivals 147/131. -/
theorem cell3_arrivals :
    iter 147 26318098 = 1 ∧ iter 131 236862881 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26318098 ↔ P 236862881 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 146, value 2. -/
theorem cell3_meet : iter 146 26318098 = iter 146 236862881 := by
  decide +kernel
/-- Cell 4 at j = 2855: u = 19 + 2855*32 = 91379, B = 52634386, arrivals 140/102. -/
theorem cell4_arrivals :
    iter 140 52634386 = 1 ∧ iter 102 473709473 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52634386 ↔ P 473709473 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 139, value 2. -/
theorem cell4_meet : iter 139 52634386 = iter 139 473709473 := by
  decide +kernel
/-- Cell 5 at j = 2855: u = 3 + 2855*64 = 182723, B = 105248530, arrivals 103/117. -/
theorem cell5_arrivals :
    iter 103 105248530 = 1 ∧ iter 117 947236769 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105248530 ↔ P 947236769 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 116, value 2. -/
theorem cell5_meet : iter 116 105248530 = iter 116 947236769 := by
  decide +kernel
/-- Cell 6 at j = 2855: u = 99 + 2855*128 = 365539, B = 210550546, arrivals 118/118. -/
theorem cell6_arrivals :
    iter 118 210550546 = 1 ∧ iter 118 1894954913 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 210550546 ↔ P 1894954913 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 59, value 225605. -/
theorem cell6_meet : iter 59 210550546 = iter 59 1894954913 := by
  decide +kernel
/-- Cell 7 at j = 2855: u = 35 + 2855*256 = 730915, B = 421007122, arrivals 170/151. -/
theorem cell7_arrivals :
    iter 170 421007122 = 1 ∧ iter 151 3789064097 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 421007122 ↔ P 3789064097 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 421007122 ≠ iter k 3789064097 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2855: u = 419 + 2855*512 = 1462179, B = 842215186, arrivals 152/136. -/
theorem cell8_arrivals :
    iter 152 842215186 = 1 ∧ iter 136 7579936673 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 842215186 ↔ P 7579936673 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 151, value 2. -/
theorem cell8_meet : iter 151 842215186 = iter 151 7579936673 := by
  decide +kernel
/-- Cell 9 at j = 2855: u = 675 + 2855*1024 = 2924195, B = 1684336402, arrivals 153/210. -/
theorem cell9_arrivals :
    iter 153 1684336402 = 1 ∧ iter 210 15159027617 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1684336402 ↔ P 15159027617 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1684336402 ≠ iter k 15159027617 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2855: u = 163 + 2855*2048 = 5847203, B = 3367989010, arrivals 108/138. -/
theorem cell10_arrivals :
    iter 108 3367989010 = 1 ∧ iter 138 30311901089 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3367989010 ↔ P 30311901089 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 137, value 2. -/
theorem cell10_meet : iter 137 3367989010 = iter 137 30311901089 := by
  decide +kernel
/-- Cell 11 at j = 2855: u = 1187 + 2855*4096 = 11695267, B = 6736473874, arrivals 109/174. -/
theorem cell11_arrivals :
    iter 109 6736473874 = 1 ∧ iter 174 60628264865 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6736473874 ↔ P 60628264865 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 6736473874 ≠ iter k 60628264865 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2855: u = 7331 + 2855*8192 = 23395491, B = 13475802898, arrivals 156/178. -/
theorem cell12_arrivals :
    iter 156 13475802898 = 1 ∧ iter 178 121282226081 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13475802898 ↔ P 121282226081 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 177, value 2. -/
theorem cell12_meet : iter 177 13475802898 = iter 177 121282226081 := by
  decide +kernel
/-- Cell 13 at j = 2855: u = 3235 + 2855*16384 = 46779555, B = 26945023762, arrivals 214/176. -/
theorem cell13_arrivals :
    iter 214 26945023762 = 1 ∧ iter 176 242505213857 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26945023762 ↔ P 242505213857 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 213, value 2. -/
theorem cell13_meet : iter 213 26945023762 = iter 213 242505213857 := by
  decide +kernel
/-- Cell 14 at j = 2855: u = 11427 + 2855*32768 = 93564067, B = 53892902674, arrivals 150/223. -/
theorem cell14_arrivals :
    iter 150 53892902674 = 1 ∧ iter 223 485036124065 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53892902674 ↔ P 485036124065 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 53892902674 ≠ iter k 485036124065 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2855: u = 27811 + 2855*131072 = 374238371, B = 215561301778, arrivals 163/163. -/
theorem cell16_arrivals :
    iter 163 215561301778 = 1 ∧ iter 163 1940051716001 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215561301778 ↔ P 1940051716001 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 30, value 320071673. -/
theorem cell16_meet : iter 30 215561301778 = iter 30 1940051716001 := by
  decide +kernel
/-- Cell 17 at j = 2855: u = 224419 + 2855*262144 = 748645539, B = 431219830546, arrivals 226/145. -/
theorem cell17_arrivals :
    iter 226 431219830546 = 1 ∧ iter 145 3880978474913 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 431219830546 ↔ P 3880978474913 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 431219830546 ≠ iter k 3880978474913 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2855: u = 93347 + 2855*524288 = 1496935587, B = 862234898194, arrivals 200/162. -/
theorem cell18_arrivals :
    iter 200 862234898194 = 1 ∧ iter 162 7760114083745 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 862234898194 ↔ P 7760114083745 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 199, value 2. -/
theorem cell18_meet : iter 199 862234898194 = iter 199 7760114083745 := by
  decide +kernel
/-- Cell 28 at j = 2855: u = 409824419 + 2855*452984832 = 1293681519779, B = 745160555392786, arrivals 186/189. -/
theorem cell28_arrivals :
    iter 186 745160555392786 = 1 ∧ iter 189 6706444998535073 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 745160555392786 ↔ P 6706444998535073 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 745160555392786 ≠ iter k 6706444998535073 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2855: [1, 7, 9, 11, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 6578578 ≠ iter k 59207201 ∧
    iter k 421007122 ≠ iter k 3789064097 ∧
    iter k 1684336402 ≠ iter k 15159027617 ∧
    iter k 6736473874 ≠ iter k 60628264865 ∧
    iter k 53892902674 ≠ iter k 485036124065 ∧
    iter k 431219830546 ≠ iter k 3880978474913 ∧
    iter k 745160555392786 ≠ iter k 6706444998535073 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell9_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2855
