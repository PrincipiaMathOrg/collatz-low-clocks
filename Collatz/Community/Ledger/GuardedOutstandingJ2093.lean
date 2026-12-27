set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2093.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2093, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2093 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2093.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2093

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










/-- Cell 0 at j = 2093: u = 0 + 2093*2 = 4186, B = 2411218, arrivals 153/96. -/
theorem cell0_arrivals :
    iter 153 2411218 = 1 ∧ iter 96 21700961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2411218 ↔ P 21700961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2411218 ≠ iter k 21700961 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2093: u = 1 + 2093*4 = 8373, B = 4822930, arrivals 116/165. -/
theorem cell1_arrivals :
    iter 116 4822930 = 1 ∧ iter 165 43406369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4822930 ↔ P 43406369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4822930 ≠ iter k 43406369 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2093: u = 7 + 2093*8 = 16751, B = 9648658, arrivals 117/98. -/
theorem cell2_arrivals :
    iter 117 9648658 = 1 ∧ iter 98 86837921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9648658 ↔ P 86837921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9648658 ≠ iter k 86837921 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2093: u = 11 + 2093*16 = 33499, B = 19295506, arrivals 175/156. -/
theorem cell3_arrivals :
    iter 175 19295506 = 1 ∧ iter 156 173659553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19295506 ↔ P 173659553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 19295506 ≠ iter k 173659553 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2093: u = 19 + 2093*32 = 66995, B = 38589202, arrivals 165/119. -/
theorem cell4_arrivals :
    iter 165 38589202 = 1 ∧ iter 119 347302817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38589202 ↔ P 347302817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 164, value 2. -/
theorem cell4_meet : iter 164 38589202 = iter 164 347302817 := by
  decide +kernel
/-- Cell 5 at j = 2093: u = 3 + 2093*64 = 133955, B = 77158162, arrivals 166/166. -/
theorem cell5_arrivals :
    iter 166 77158162 = 1 ∧ iter 166 694423457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 77158162 ↔ P 694423457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 104, value 17921. -/
theorem cell5_meet : iter 104 77158162 = iter 104 694423457 := by
  decide +kernel
/-- Cell 6 at j = 2093: u = 99 + 2093*128 = 268003, B = 154369810, arrivals 178/178. -/
theorem cell6_arrivals :
    iter 178 154369810 = 1 ∧ iter 178 1389328289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 154369810 ↔ P 1389328289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 31, value 3094373. -/
theorem cell6_meet : iter 31 154369810 = iter 31 1389328289 := by
  decide +kernel
/-- Cell 7 at j = 2093: u = 35 + 2093*256 = 535843, B = 308645650, arrivals 103/133. -/
theorem cell7_arrivals :
    iter 103 308645650 = 1 ∧ iter 133 2777810849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 308645650 ↔ P 2777810849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 132, value 2. -/
theorem cell7_meet : iter 132 308645650 = iter 132 2777810849 := by
  decide +kernel
/-- Cell 8 at j = 2093: u = 419 + 2093*512 = 1072035, B = 617492242, arrivals 104/180. -/
theorem cell8_arrivals :
    iter 104 617492242 = 1 ∧ iter 180 5557430177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 617492242 ↔ P 5557430177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 179, value 2. -/
theorem cell8_meet : iter 179 617492242 = iter 179 5557430177 := by
  decide +kernel
/-- Cell 9 at j = 2093: u = 675 + 2093*1024 = 2143907, B = 1234890514, arrivals 124/170. -/
theorem cell9_arrivals :
    iter 124 1234890514 = 1 ∧ iter 170 11114014625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1234890514 ↔ P 11114014625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 169, value 2. -/
theorem cell9_meet : iter 169 1234890514 = iter 169 11114014625 := by
  decide +kernel
/-- Cell 10 at j = 2093: u = 163 + 2093*2048 = 4286627, B = 2469097234, arrivals 171/144. -/
theorem cell10_arrivals :
    iter 171 2469097234 = 1 ∧ iter 144 22221875105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2469097234 ↔ P 22221875105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2469097234 ≠ iter k 22221875105 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2093: u = 1187 + 2093*4096 = 8574115, B = 4938690322, arrivals 156/156. -/
theorem cell11_arrivals :
    iter 156 4938690322 = 1 ∧ iter 156 44448212897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4938690322 ↔ P 44448212897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 96, value 1658. -/
theorem cell11_meet : iter 96 4938690322 = iter 96 44448212897 := by
  decide +kernel
/-- Cell 12 at j = 2093: u = 7331 + 2093*8192 = 17153187, B = 9880235794, arrivals 192/230. -/
theorem cell12_arrivals :
    iter 192 9880235794 = 1 ∧ iter 230 88922122145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9880235794 ↔ P 88922122145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 229, value 2. -/
theorem cell12_meet : iter 229 9880235794 = iter 229 88922122145 := by
  decide +kernel
/-- Cell 13 at j = 2093: u = 3235 + 2093*16384 = 34294947, B = 19753889554, arrivals 101/177. -/
theorem cell13_arrivals :
    iter 101 19753889554 = 1 ∧ iter 177 177785005985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19753889554 ↔ P 177785005985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 176, value 2. -/
theorem cell13_meet : iter 176 19753889554 = iter 176 177785005985 := by
  decide +kernel
/-- Cell 14 at j = 2093: u = 11427 + 2093*32768 = 68594851, B = 39510634258, arrivals 232/186. -/
theorem cell14_arrivals :
    iter 232 39510634258 = 1 ∧ iter 186 355595708321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 39510634258 ↔ P 355595708321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 231, value 2. -/
theorem cell14_meet : iter 231 39510634258 = iter 231 355595708321 := by
  decide +kernel
/-- Cell 16 at j = 2093: u = 27811 + 2093*131072 = 274361507, B = 158032228114, arrivals 188/164. -/
theorem cell16_arrivals :
    iter 188 158032228114 = 1 ∧ iter 164 1422290053025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 158032228114 ↔ P 1422290053025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 187, value 2. -/
theorem cell16_meet : iter 187 158032228114 = iter 187 1422290053025 := by
  decide +kernel
/-- Cell 17 at j = 2093: u = 224419 + 2093*262144 = 548891811, B = 316161683218, arrivals 178/181. -/
theorem cell17_arrivals :
    iter 178 316161683218 = 1 ∧ iter 181 2845455148961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 316161683218 ↔ P 2845455148961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 316161683218 ≠ iter k 2845455148961 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2093: u = 93347 + 2093*524288 = 1097428131, B = 632118603538, arrivals 171/274. -/
theorem cell18_arrivals :
    iter 171 632118603538 = 1 ∧ iter 274 5689067431841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 632118603538 ↔ P 5689067431841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 632118603538 ≠ iter k 5689067431841 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2093: u = 409824419 + 2093*452984832 = 948507077795, B = 546340076810002, arrivals 184/203. -/
theorem cell28_arrivals :
    iter 184 546340076810002 = 1 ∧ iter 203 4917060691290017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 546340076810002 ↔ P 4917060691290017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 546340076810002 ≠ iter k 4917060691290017 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2093: [0, 1, 2, 3, 10, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2411218 ≠ iter k 21700961 ∧
    iter k 4822930 ≠ iter k 43406369 ∧
    iter k 9648658 ≠ iter k 86837921 ∧
    iter k 19295506 ≠ iter k 173659553 ∧
    iter k 2469097234 ≠ iter k 22221875105 ∧
    iter k 316161683218 ≠ iter k 2845455148961 ∧
    iter k 632118603538 ≠ iter k 5689067431841 ∧
    iter k 546340076810002 ≠ iter k 4917060691290017 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell10_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2093
