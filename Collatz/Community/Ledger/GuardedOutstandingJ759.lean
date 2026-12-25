set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 759.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 759, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 759 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 759.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ759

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










/-- Cell 0 at j = 759: u = 0 + 759*2 = 1518, B = 874450, arrivals 85/77. -/
theorem cell0_arrivals :
    iter 85 874450 = 1 ∧ iter 77 7870049 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 874450 ↔ P 7870049 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 84, value 2. -/
theorem cell0_meet : iter 84 874450 = iter 84 7870049 := by
  decide +kernel
/-- Cell 1 at j = 759: u = 1 + 759*4 = 3037, B = 1749394, arrivals 51/162. -/
theorem cell1_arrivals :
    iter 51 1749394 = 1 ∧ iter 162 15744545 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1749394 ↔ P 15744545 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1749394 ≠ iter k 15744545 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 759: u = 7 + 759*8 = 6079, B = 3501586, arrivals 133/87. -/
theorem cell2_arrivals :
    iter 133 3501586 = 1 ∧ iter 87 31514273 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3501586 ↔ P 31514273 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 132, value 2. -/
theorem cell2_meet : iter 132 3501586 = iter 132 31514273 := by
  decide +kernel
/-- Cell 3 at j = 759: u = 11 + 759*16 = 12155, B = 7001362, arrivals 102/118. -/
theorem cell3_arrivals :
    iter 102 7001362 = 1 ∧ iter 118 63012257 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7001362 ↔ P 63012257 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 117, value 2. -/
theorem cell3_meet : iter 117 7001362 = iter 117 63012257 := by
  decide +kernel
/-- Cell 4 at j = 759: u = 19 + 759*32 = 24307, B = 14000914, arrivals 127/146. -/
theorem cell4_arrivals :
    iter 127 14000914 = 1 ∧ iter 146 126008225 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14000914 ↔ P 126008225 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 14000914 ≠ iter k 126008225 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 759: u = 3 + 759*64 = 48579, B = 27981586, arrivals 109/71. -/
theorem cell5_arrivals :
    iter 109 27981586 = 1 ∧ iter 71 251834273 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27981586 ↔ P 251834273 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 108, value 2. -/
theorem cell5_meet : iter 108 27981586 = iter 108 251834273 := by
  decide +kernel
/-- Cell 6 at j = 759: u = 99 + 759*128 = 97251, B = 56016658, arrivals 83/121. -/
theorem cell6_arrivals :
    iter 83 56016658 = 1 ∧ iter 121 504149921 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 56016658 ↔ P 504149921 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 120, value 2. -/
theorem cell6_meet : iter 120 56016658 = iter 120 504149921 := by
  decide +kernel
/-- Cell 7 at j = 759: u = 35 + 759*256 = 194339, B = 111939346, arrivals 84/195. -/
theorem cell7_arrivals :
    iter 84 111939346 = 1 ∧ iter 195 1007454113 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111939346 ↔ P 1007454113 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 111939346 ≠ iter k 1007454113 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 759: u = 419 + 759*512 = 389027, B = 224079634, arrivals 131/107. -/
theorem cell8_arrivals :
    iter 131 224079634 = 1 ∧ iter 107 2016716705 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 224079634 ↔ P 2016716705 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 130, value 2. -/
theorem cell8_meet : iter 130 224079634 = iter 130 2016716705 := by
  decide +kernel
/-- Cell 9 at j = 759: u = 675 + 759*1024 = 777891, B = 448065298, arrivals 113/113. -/
theorem cell9_arrivals :
    iter 113 448065298 = 1 ∧ iter 113 4032587681 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 448065298 ↔ P 4032587681 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 25, value 7096538. -/
theorem cell9_meet : iter 25 448065298 = iter 25 4032587681 := by
  decide +kernel
/-- Cell 10 at j = 759: u = 163 + 759*2048 = 1554595, B = 895446802, arrivals 95/133. -/
theorem cell10_arrivals :
    iter 95 895446802 = 1 ∧ iter 133 8059021217 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 895446802 ↔ P 8059021217 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 132, value 2. -/
theorem cell10_meet : iter 132 895446802 = iter 132 8059021217 := by
  decide +kernel
/-- Cell 11 at j = 759: u = 1187 + 759*4096 = 3110051, B = 1791389458, arrivals 237/180. -/
theorem cell11_arrivals :
    iter 237 1791389458 = 1 ∧ iter 180 16122505121 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1791389458 ↔ P 16122505121 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1791389458 ≠ iter k 16122505121 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 759: u = 7331 + 759*8192 = 6225059, B = 3585634066, arrivals 173/322. -/
theorem cell12_arrivals :
    iter 173 3585634066 = 1 ∧ iter 322 32270706593 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3585634066 ↔ P 32270706593 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3585634066 ≠ iter k 32270706593 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 759: u = 3235 + 759*16384 = 12438691, B = 7164686098, arrivals 147/212. -/
theorem cell13_arrivals :
    iter 147 7164686098 = 1 ∧ iter 212 64482174881 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7164686098 ↔ P 64482174881 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 7164686098 ≠ iter k 64482174881 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 759: u = 11427 + 759*32768 = 24882339, B = 14332227346, arrivals 113/197. -/
theorem cell14_arrivals :
    iter 113 14332227346 = 1 ∧ iter 197 128990046113 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14332227346 ↔ P 128990046113 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 196, value 2. -/
theorem cell14_meet : iter 196 14332227346 = iter 196 128990046113 := by
  decide +kernel
/-- Cell 16 at j = 759: u = 27811 + 759*131072 = 99511459, B = 57318600466, arrivals 150/150. -/
theorem cell16_arrivals :
    iter 150 57318600466 = 1 ∧ iter 150 515867404193 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57318600466 ↔ P 515867404193 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 39, value 40393208. -/
theorem cell16_meet : iter 39 57318600466 = iter 39 515867404193 := by
  decide +kernel
/-- Cell 17 at j = 759: u = 224419 + 759*262144 = 199191715, B = 114734427922, arrivals 148/148. -/
theorem cell17_arrivals :
    iter 148 114734427922 = 1 ∧ iter 148 1032609851297 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 114734427922 ↔ P 1032609851297 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 104, value 36551. -/
theorem cell17_meet : iter 104 114734427922 = iter 104 1032609851297 := by
  decide +kernel
/-- Cell 18 at j = 759: u = 93347 + 759*524288 = 398027939, B = 229264092946, arrivals 95/263. -/
theorem cell18_arrivals :
    iter 95 229264092946 = 1 ∧ iter 263 2063376836513 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 229264092946 ↔ P 2063376836513 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 262, value 2. -/
theorem cell18_meet : iter 262 229264092946 = iter 262 2063376836513 := by
  decide +kernel
/-- Cell 28 at j = 759: u = 409824419 + 759*452984832 = 344225311907, B = 198273779658514, arrivals 241/241. -/
theorem cell28_arrivals :
    iter 241 198273779658514 = 1 ∧ iter 241 1784464016926625 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198273779658514 ↔ P 1784464016926625 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 43, value 8732891351. -/
theorem cell28_meet : iter 43 198273779658514 = iter 43 1784464016926625 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 759: [1, 4, 7, 11, 12, 13]. -/
theorem never_meet_cells (k : Nat) :
    iter k 1749394 ≠ iter k 15744545 ∧
    iter k 14000914 ≠ iter k 126008225 ∧
    iter k 111939346 ≠ iter k 1007454113 ∧
    iter k 1791389458 ≠ iter k 16122505121 ∧
    iter k 3585634066 ≠ iter k 32270706593 ∧
    iter k 7164686098 ≠ iter k 64482174881 :=
  ⟨cell1_never_meet k, cell4_never_meet k, cell7_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k⟩

end GuardedOutstandingJ759
