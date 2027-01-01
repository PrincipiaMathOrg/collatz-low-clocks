set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1706.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1706, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1706 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1706.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1706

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










/-- Cell 0 at j = 1706: u = 0 + 1706*2 = 3412, B = 1965394, arrivals 67/83. -/
theorem cell0_arrivals :
    iter 67 1965394 = 1 ∧ iter 83 17688545 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1965394 ↔ P 17688545 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 82, value 2. -/
theorem cell0_meet : iter 82 1965394 = iter 82 17688545 := by
  decide +kernel
/-- Cell 1 at j = 1706: u = 1 + 1706*4 = 6825, B = 3931282, arrivals 57/114. -/
theorem cell1_arrivals :
    iter 57 3931282 = 1 ∧ iter 114 35381537 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3931282 ↔ P 35381537 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 3931282 ≠ iter k 35381537 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1706: u = 7 + 1706*8 = 13655, B = 7865362, arrivals 96/207. -/
theorem cell2_arrivals :
    iter 96 7865362 = 1 ∧ iter 207 70788257 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7865362 ↔ P 70788257 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 7865362 ≠ iter k 70788257 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1706: u = 11 + 1706*16 = 27307, B = 15728914, arrivals 162/189. -/
theorem cell3_arrivals :
    iter 162 15728914 = 1 ∧ iter 189 141560225 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15728914 ↔ P 141560225 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 15728914 ≠ iter k 141560225 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1706: u = 19 + 1706*32 = 54611, B = 31456018, arrivals 117/190. -/
theorem cell4_arrivals :
    iter 117 31456018 = 1 ∧ iter 190 283104161 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31456018 ↔ P 283104161 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 31456018 ≠ iter k 283104161 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1706: u = 3 + 1706*64 = 109187, B = 62891794, arrivals 248/248. -/
theorem cell5_arrivals :
    iter 248 62891794 = 1 ∧ iter 248 566026145 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62891794 ↔ P 566026145 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 51, value 70994. -/
theorem cell5_meet : iter 51 62891794 = iter 51 566026145 := by
  decide +kernel
/-- Cell 6 at j = 1706: u = 99 + 1706*128 = 218467, B = 125837074, arrivals 135/146. -/
theorem cell6_arrivals :
    iter 135 125837074 = 1 ∧ iter 146 1132533665 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125837074 ↔ P 1132533665 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 125837074 ≠ iter k 1132533665 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1706: u = 35 + 1706*256 = 436771, B = 251580178, arrivals 147/120. -/
theorem cell7_arrivals :
    iter 147 251580178 = 1 ∧ iter 120 2264221601 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251580178 ↔ P 2264221601 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 251580178 ≠ iter k 2264221601 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1706: u = 419 + 1706*512 = 873891, B = 503361298, arrivals 232/232. -/
theorem cell8_arrivals :
    iter 232 503361298 = 1 ∧ iter 232 4530251681 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503361298 ↔ P 4530251681 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 127557200. -/
theorem cell8_meet : iter 21 503361298 = iter 21 4530251681 := by
  decide +kernel
/-- Cell 9 at j = 1706: u = 675 + 1706*1024 = 1747619, B = 1006628626, arrivals 141/195. -/
theorem cell9_arrivals :
    iter 141 1006628626 = 1 ∧ iter 195 9059657633 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1006628626 ↔ P 9059657633 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 194, value 2. -/
theorem cell9_meet : iter 194 1006628626 = iter 194 9059657633 := by
  decide +kernel
/-- Cell 10 at j = 1706: u = 163 + 1706*2048 = 3494051, B = 2012573458, arrivals 253/253. -/
theorem cell10_arrivals :
    iter 253 2012573458 = 1 ∧ iter 253 18113161121 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2012573458 ↔ P 18113161121 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 38, value 2836577. -/
theorem cell10_meet : iter 38 2012573458 = iter 38 18113161121 := by
  decide +kernel
/-- Cell 11 at j = 1706: u = 1187 + 1706*4096 = 6988963, B = 4025642770, arrivals 254/254. -/
theorem cell11_arrivals :
    iter 254 4025642770 = 1 ∧ iter 254 36230784929 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4025642770 ↔ P 36230784929 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 134, value 12494. -/
theorem cell11_meet : iter 134 4025642770 = iter 134 36230784929 := by
  decide +kernel
/-- Cell 12 at j = 1706: u = 7331 + 1706*8192 = 13982883, B = 8054140690, arrivals 171/198. -/
theorem cell12_arrivals :
    iter 171 8054140690 = 1 ∧ iter 198 72487266209 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8054140690 ↔ P 72487266209 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8054140690 ≠ iter k 72487266209 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1706: u = 3235 + 1706*16384 = 27954339, B = 16101699346, arrivals 153/153. -/
theorem cell13_arrivals :
    iter 153 16101699346 = 1 ∧ iter 153 144915294113 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16101699346 ↔ P 144915294113 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 47, value 3590291. -/
theorem cell13_meet : iter 47 16101699346 = iter 47 144915294113 := by
  decide +kernel
/-- Cell 14 at j = 1706: u = 11427 + 1706*32768 = 55913635, B = 32206253842, arrivals 219/227. -/
theorem cell14_arrivals :
    iter 219 32206253842 = 1 ∧ iter 227 289856284577 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32206253842 ↔ P 289856284577 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 226, value 2. -/
theorem cell14_meet : iter 226 32206253842 = iter 226 289856284577 := by
  decide +kernel
/-- Cell 16 at j = 1706: u = 27811 + 1706*131072 = 223636643, B = 128814706450, arrivals 137/137. -/
theorem cell16_arrivals :
    iter 137 128814706450 = 1 ∧ iter 137 1159332358049 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 128814706450 ↔ P 1159332358049 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 71725430. -/
theorem cell16_meet : iter 33 128814706450 = iter 33 1159332358049 := by
  decide +kernel
/-- Cell 17 at j = 1706: u = 224419 + 1706*262144 = 447442083, B = 257726639890, arrivals 100/314. -/
theorem cell17_arrivals :
    iter 100 257726639890 = 1 ∧ iter 314 2319539759009 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257726639890 ↔ P 2319539759009 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 313, value 2. -/
theorem cell17_meet : iter 313 257726639890 = iter 313 2319539759009 := by
  decide +kernel
/-- Cell 18 at j = 1706: u = 93347 + 1706*524288 = 894528675, B = 515248516882, arrivals 158/158. -/
theorem cell18_arrivals :
    iter 158 515248516882 = 1 ∧ iter 158 4637236651937 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 515248516882 ↔ P 4637236651937 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 56, value 18175637. -/
theorem cell18_meet : iter 56 515248516882 = iter 56 4637236651937 := by
  decide +kernel
/-- Cell 28 at j = 1706: u = 409824419 + 1706*452984832 = 773201947811, B = 445364321939218, arrivals 182/236. -/
theorem cell28_arrivals :
    iter 182 445364321939218 = 1 ∧ iter 236 4008278897452961 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 445364321939218 ↔ P 4008278897452961 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 235, value 2. -/
theorem cell28_meet : iter 235 445364321939218 = iter 235 4008278897452961 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 1706: [1, 2, 3, 4, 6, 7, 12]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3931282 ≠ iter k 35381537 ∧
    iter k 7865362 ≠ iter k 70788257 ∧
    iter k 15728914 ≠ iter k 141560225 ∧
    iter k 31456018 ≠ iter k 283104161 ∧
    iter k 125837074 ≠ iter k 1132533665 ∧
    iter k 251580178 ≠ iter k 2264221601 ∧
    iter k 8054140690 ≠ iter k 72487266209 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell7_never_meet k, cell12_never_meet k⟩

end GuardedOutstandingJ1706
