set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 854.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 854, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 854 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 854.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ854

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










/-- Cell 0 at j = 854: u = 0 + 854*2 = 1708, B = 983890, arrivals 74/74. -/
theorem cell0_arrivals :
    iter 74 983890 = 1 ∧ iter 74 8855009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 983890 ↔ P 8855009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 47, value 5924. -/
theorem cell0_meet : iter 47 983890 = iter 47 8855009 := by
  decide +kernel
/-- Cell 1 at j = 854: u = 1 + 854*4 = 3417, B = 1968274, arrivals 83/83. -/
theorem cell1_arrivals :
    iter 83 1968274 = 1 ∧ iter 83 17714465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1968274 ↔ P 17714465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 42, value 4682. -/
theorem cell1_meet : iter 42 1968274 = iter 42 17714465 := by
  decide +kernel
/-- Cell 2 at j = 854: u = 7 + 854*8 = 6839, B = 3939346, arrivals 122/168. -/
theorem cell2_arrivals :
    iter 122 3939346 = 1 ∧ iter 168 35454113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3939346 ↔ P 35454113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 167, value 2. -/
theorem cell2_meet : iter 167 3939346 = iter 167 35454113 := by
  decide +kernel
/-- Cell 3 at j = 854: u = 11 + 854*16 = 13675, B = 7876882, arrivals 123/104. -/
theorem cell3_arrivals :
    iter 123 7876882 = 1 ∧ iter 104 70891937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7876882 ↔ P 70891937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 7876882 ≠ iter k 70891937 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 854: u = 19 + 854*32 = 27347, B = 15751954, arrivals 124/162. -/
theorem cell4_arrivals :
    iter 124 15751954 = 1 ∧ iter 162 141767585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15751954 ↔ P 141767585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 161, value 2. -/
theorem cell4_meet : iter 161 15751954 = iter 161 141767585 := by
  decide +kernel
/-- Cell 5 at j = 854: u = 3 + 854*64 = 54659, B = 31483666, arrivals 209/209. -/
theorem cell5_arrivals :
    iter 209 31483666 = 1 ∧ iter 209 283352993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31483666 ↔ P 283352993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 664859. -/
theorem cell5_meet : iter 23 31483666 = iter 23 283352993 := by
  decide +kernel
/-- Cell 6 at j = 854: u = 99 + 854*128 = 109411, B = 63020818, arrivals 164/202. -/
theorem cell6_arrivals :
    iter 164 63020818 = 1 ∧ iter 202 567187361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63020818 ↔ P 567187361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 201, value 2. -/
theorem cell6_meet : iter 201 63020818 = iter 201 567187361 := by
  decide +kernel
/-- Cell 7 at j = 854: u = 35 + 854*256 = 218659, B = 125947666, arrivals 230/89. -/
theorem cell7_arrivals :
    iter 230 125947666 = 1 ∧ iter 89 1133528993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125947666 ↔ P 1133528993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 125947666 ≠ iter k 1133528993 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 854: u = 419 + 854*512 = 437667, B = 252096274, arrivals 166/128. -/
theorem cell8_arrivals :
    iter 166 252096274 = 1 ∧ iter 128 2268866465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252096274 ↔ P 2268866465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 165, value 2. -/
theorem cell8_meet : iter 165 252096274 = iter 165 2268866465 := by
  decide +kernel
/-- Cell 9 at j = 854: u = 675 + 854*1024 = 875171, B = 504098578, arrivals 175/224. -/
theorem cell9_arrivals :
    iter 175 504098578 = 1 ∧ iter 224 4536887201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 504098578 ↔ P 4536887201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 504098578 ≠ iter k 4536887201 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 854: u = 163 + 854*2048 = 1749155, B = 1007513362, arrivals 92/195. -/
theorem cell10_arrivals :
    iter 92 1007513362 = 1 ∧ iter 195 9067620257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1007513362 ↔ P 9067620257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1007513362 ≠ iter k 9067620257 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 854: u = 1187 + 854*4096 = 3499171, B = 2015522578, arrivals 107/107. -/
theorem cell11_arrivals :
    iter 107 2015522578 = 1 ∧ iter 107 18139703201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2015522578 ↔ P 18139703201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 45, value 1797653. -/
theorem cell11_meet : iter 45 2015522578 = iter 45 18139703201 := by
  decide +kernel
/-- Cell 12 at j = 854: u = 7331 + 854*8192 = 7003299, B = 4033900306, arrivals 178/178. -/
theorem cell12_arrivals :
    iter 178 4033900306 = 1 ∧ iter 178 36305102753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4033900306 ↔ P 36305102753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 11. -/
theorem cell12_meet : iter 168 4033900306 = iter 168 36305102753 := by
  decide +kernel
/-- Cell 13 at j = 854: u = 3235 + 854*16384 = 13995171, B = 8061218578, arrivals 225/133. -/
theorem cell13_arrivals :
    iter 225 8061218578 = 1 ∧ iter 133 72550967201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8061218578 ↔ P 72550967201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 224, value 2. -/
theorem cell13_meet : iter 224 8061218578 = iter 224 72550967201 := by
  decide +kernel
/-- Cell 14 at j = 854: u = 11427 + 854*32768 = 27995299, B = 16125292306, arrivals 126/142. -/
theorem cell14_arrivals :
    iter 126 16125292306 = 1 ∧ iter 142 145127630753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16125292306 ↔ P 145127630753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 141, value 2. -/
theorem cell14_meet : iter 141 16125292306 = iter 141 145127630753 := by
  decide +kernel
/-- Cell 16 at j = 854: u = 27811 + 854*131072 = 111963299, B = 64490860306, arrivals 128/174. -/
theorem cell16_arrivals :
    iter 128 64490860306 = 1 ∧ iter 174 580417742753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64490860306 ↔ P 580417742753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 173, value 2. -/
theorem cell16_meet : iter 173 64490860306 = iter 173 580417742753 := by
  decide +kernel
/-- Cell 17 at j = 854: u = 224419 + 854*262144 = 224095395, B = 129078947602, arrivals 129/213. -/
theorem cell17_arrivals :
    iter 129 129078947602 = 1 ∧ iter 213 1161710528417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129078947602 ↔ P 1161710528417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 212, value 2. -/
theorem cell17_meet : iter 212 129078947602 = iter 212 1161710528417 := by
  decide +kernel
/-- Cell 18 at j = 854: u = 93347 + 854*524288 = 447835299, B = 257953132306, arrivals 268/130. -/
theorem cell18_arrivals :
    iter 268 257953132306 = 1 ∧ iter 130 2321578190753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257953132306 ↔ P 2321578190753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 267, value 2. -/
theorem cell18_meet : iter 267 257953132306 = iter 267 2321578190753 := by
  decide +kernel
/-- Cell 28 at j = 854: u = 409824419 + 854*452984832 = 387258870947, B = 223061109665554, arrivals 219/219. -/
theorem cell28_arrivals :
    iter 219 223061109665554 = 1 ∧ iter 219 2007549986989985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 223061109665554 ↔ P 2007549986989985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 190, value 911. -/
theorem cell28_meet : iter 190 223061109665554 = iter 190 2007549986989985 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 854: [3, 7, 9, 10]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7876882 ≠ iter k 70891937 ∧
    iter k 125947666 ≠ iter k 1133528993 ∧
    iter k 504098578 ≠ iter k 4536887201 ∧
    iter k 1007513362 ≠ iter k 9067620257 :=
  ⟨cell3_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k⟩

end GuardedOutstandingJ854
