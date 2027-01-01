set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1739.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1739, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1739 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1739.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1739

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










/-- Cell 0 at j = 1739: u = 0 + 1739*2 = 3478, B = 2003410, arrivals 140/148. -/
theorem cell0_arrivals :
    iter 140 2003410 = 1 ∧ iter 148 18030689 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2003410 ↔ P 18030689 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 147, value 2. -/
theorem cell0_meet : iter 147 2003410 = iter 147 18030689 := by
  decide +kernel
/-- Cell 1 at j = 1739: u = 1 + 1739*4 = 6957, B = 4007314, arrivals 79/187. -/
theorem cell1_arrivals :
    iter 79 4007314 = 1 ∧ iter 187 36065825 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4007314 ↔ P 36065825 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 186, value 2. -/
theorem cell1_meet : iter 186 4007314 = iter 186 36065825 := by
  decide +kernel
/-- Cell 2 at j = 1739: u = 7 + 1739*8 = 13919, B = 8017426, arrivals 112/169. -/
theorem cell2_arrivals :
    iter 112 8017426 = 1 ∧ iter 169 72156833 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8017426 ↔ P 72156833 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8017426 ≠ iter k 72156833 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1739: u = 11 + 1739*16 = 27835, B = 16033042, arrivals 67/81. -/
theorem cell3_arrivals :
    iter 67 16033042 = 1 ∧ iter 81 144297377 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16033042 ↔ P 144297377 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 80, value 2. -/
theorem cell3_meet : iter 80 16033042 = iter 80 144297377 := by
  decide +kernel
/-- Cell 4 at j = 1739: u = 19 + 1739*32 = 55667, B = 32064274, arrivals 171/209. -/
theorem cell4_arrivals :
    iter 171 32064274 = 1 ∧ iter 209 288578465 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32064274 ↔ P 288578465 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 208, value 2. -/
theorem cell4_meet : iter 208 32064274 = iter 208 288578465 := by
  decide +kernel
/-- Cell 5 at j = 1739: u = 3 + 1739*64 = 111299, B = 64108306, arrivals 153/115. -/
theorem cell5_arrivals :
    iter 153 64108306 = 1 ∧ iter 115 576974753 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64108306 ↔ P 576974753 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 152, value 2. -/
theorem cell5_meet : iter 152 64108306 = iter 152 576974753 := by
  decide +kernel
/-- Cell 6 at j = 1739: u = 99 + 1739*128 = 222691, B = 128270098, arrivals 200/116. -/
theorem cell6_arrivals :
    iter 200 128270098 = 1 ∧ iter 116 1154430881 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128270098 ↔ P 1154430881 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 199, value 2. -/
theorem cell6_meet : iter 199 128270098 = iter 199 1154430881 := by
  decide +kernel
/-- Cell 7 at j = 1739: u = 35 + 1739*256 = 445219, B = 256446226, arrivals 136/147. -/
theorem cell7_arrivals :
    iter 136 256446226 = 1 ∧ iter 147 2308016033 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 256446226 ↔ P 2308016033 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 256446226 ≠ iter k 2308016033 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1739: u = 419 + 1739*512 = 890787, B = 513093394, arrivals 118/213. -/
theorem cell8_arrivals :
    iter 118 513093394 = 1 ∧ iter 213 4617840545 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 513093394 ↔ P 4617840545 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 513093394 ≠ iter k 4617840545 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1739: u = 675 + 1739*1024 = 1781411, B = 1026092818, arrivals 92/187. -/
theorem cell9_arrivals :
    iter 92 1026092818 = 1 ∧ iter 187 9234835361 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1026092818 ↔ P 9234835361 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1026092818 ≠ iter k 9234835361 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1739: u = 163 + 1739*2048 = 3561635, B = 2051501842, arrivals 158/158. -/
theorem cell10_arrivals :
    iter 158 2051501842 = 1 ∧ iter 158 18463516577 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2051501842 ↔ P 18463516577 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 111, value 33500. -/
theorem cell10_meet : iter 111 2051501842 = iter 111 18463516577 := by
  decide +kernel
/-- Cell 11 at j = 1739: u = 1187 + 1739*4096 = 7124131, B = 4103499538, arrivals 89/178. -/
theorem cell11_arrivals :
    iter 89 4103499538 = 1 ∧ iter 178 36931495841 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4103499538 ↔ P 36931495841 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 4103499538 ≠ iter k 36931495841 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 1739: u = 7331 + 1739*8192 = 14253219, B = 8209854226, arrivals 160/187. -/
theorem cell12_arrivals :
    iter 160 8209854226 = 1 ∧ iter 187 73888688033 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8209854226 ↔ P 73888688033 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8209854226 ≠ iter k 73888688033 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1739: u = 3235 + 1739*16384 = 28495011, B = 16413126418, arrivals 123/180. -/
theorem cell13_arrivals :
    iter 123 16413126418 = 1 ∧ iter 180 147718137761 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16413126418 ↔ P 147718137761 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 16413126418 ≠ iter k 147718137761 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 1739: u = 11427 + 1739*32768 = 56994979, B = 32829107986, arrivals 154/200. -/
theorem cell14_arrivals :
    iter 154 32829107986 = 1 ∧ iter 200 295461971873 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32829107986 ↔ P 295461971873 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 199, value 2. -/
theorem cell14_meet : iter 199 32829107986 = iter 199 295461971873 := by
  decide +kernel
/-- Cell 16 at j = 1739: u = 27811 + 1739*131072 = 227962019, B = 131306123026, arrivals 183/183. -/
theorem cell16_arrivals :
    iter 183 131306123026 = 1 ∧ iter 183 1181755107233 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131306123026 ↔ P 1181755107233 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 35, value 54834509. -/
theorem cell16_meet : iter 35 131306123026 = iter 35 1181755107233 := by
  decide +kernel
/-- Cell 17 at j = 1739: u = 224419 + 1739*262144 = 456092835, B = 262709473042, arrivals 184/165. -/
theorem cell17_arrivals :
    iter 184 262709473042 = 1 ∧ iter 165 2364385257377 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 262709473042 ↔ P 2364385257377 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 262709473042 ≠ iter k 2364385257377 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1739: u = 93347 + 1739*524288 = 911830179, B = 525214183186, arrivals 204/204. -/
theorem cell18_arrivals :
    iter 204 525214183186 = 1 ∧ iter 204 4726927648673 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 525214183186 ↔ P 4726927648673 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 79, value 391250. -/
theorem cell18_meet : iter 79 525214183186 = iter 79 4726927648673 := by
  decide +kernel
/-- Cell 28 at j = 1739: u = 409824419 + 1739*452984832 = 788150447267, B = 453974657625874, arrivals 185/171. -/
theorem cell28_arrivals :
    iter 185 453974657625874 = 1 ∧ iter 171 4085771918632865 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 453974657625874 ↔ P 4085771918632865 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 184, value 2. -/
theorem cell28_meet : iter 184 453974657625874 = iter 184 4085771918632865 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 1739: [2, 7, 8, 9, 11, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8017426 ≠ iter k 72156833 ∧
    iter k 256446226 ≠ iter k 2308016033 ∧
    iter k 513093394 ≠ iter k 4617840545 ∧
    iter k 1026092818 ≠ iter k 9234835361 ∧
    iter k 4103499538 ≠ iter k 36931495841 ∧
    iter k 8209854226 ≠ iter k 73888688033 ∧
    iter k 16413126418 ≠ iter k 147718137761 ∧
    iter k 262709473042 ≠ iter k 2364385257377 :=
  ⟨cell2_never_meet k, cell7_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ1739
