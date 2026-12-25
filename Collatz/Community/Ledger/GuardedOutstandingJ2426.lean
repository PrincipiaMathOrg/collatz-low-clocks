set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2426.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2426, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2426 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2426.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2426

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










/-- Cell 0 at j = 2426: u = 0 + 2426*2 = 4852, B = 2794834, arrivals 93/93. -/
theorem cell0_arrivals :
    iter 93 2794834 = 1 ∧ iter 93 25153505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2794834 ↔ P 25153505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 78, value 38. -/
theorem cell0_meet : iter 78 2794834 = iter 78 25153505 := by
  decide +kernel
/-- Cell 1 at j = 2426: u = 1 + 2426*4 = 9705, B = 5590162, arrivals 94/59. -/
theorem cell1_arrivals :
    iter 94 5590162 = 1 ∧ iter 59 50311457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5590162 ↔ P 50311457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5590162 ≠ iter k 50311457 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2426: u = 7 + 2426*8 = 19415, B = 11183122, arrivals 95/174. -/
theorem cell2_arrivals :
    iter 95 11183122 = 1 ∧ iter 174 100648097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11183122 ↔ P 100648097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11183122 ≠ iter k 100648097 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2426: u = 11 + 2426*16 = 38827, B = 22364434, arrivals 153/180. -/
theorem cell3_arrivals :
    iter 153 22364434 = 1 ∧ iter 180 201279905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22364434 ↔ P 201279905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22364434 ≠ iter k 201279905 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2426: u = 19 + 2426*32 = 77651, B = 44727058, arrivals 62/116. -/
theorem cell4_arrivals :
    iter 62 44727058 = 1 ∧ iter 116 402543521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44727058 ↔ P 402543521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 115, value 2. -/
theorem cell4_meet : iter 115 44727058 = iter 115 402543521 := by
  decide +kernel
/-- Cell 5 at j = 2426: u = 3 + 2426*64 = 155267, B = 89433874, arrivals 163/98. -/
theorem cell5_arrivals :
    iter 163 89433874 = 1 ∧ iter 98 804904865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 89433874 ↔ P 804904865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 89433874 ≠ iter k 804904865 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2426: u = 99 + 2426*128 = 310627, B = 178921234, arrivals 126/126. -/
theorem cell6_arrivals :
    iter 126 178921234 = 1 ∧ iter 126 1610291105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 178921234 ↔ P 1610291105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 89, value 7688. -/
theorem cell6_meet : iter 89 178921234 = iter 89 1610291105 := by
  decide +kernel
/-- Cell 7 at j = 2426: u = 35 + 2426*256 = 621091, B = 357748498, arrivals 165/127. -/
theorem cell7_arrivals :
    iter 165 357748498 = 1 ∧ iter 127 3219736481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 357748498 ↔ P 3219736481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 164, value 2. -/
theorem cell7_meet : iter 164 357748498 = iter 164 3219736481 := by
  decide +kernel
/-- Cell 8 at j = 2426: u = 419 + 2426*512 = 1242531, B = 715697938, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 715697938 = 1 ∧ iter 128 6441281441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 715697938 ↔ P 6441281441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 22, value 272048402. -/
theorem cell8_meet : iter 22 715697938 = iter 22 6441281441 := by
  decide +kernel
/-- Cell 9 at j = 2426: u = 675 + 2426*1024 = 2484899, B = 1431301906, arrivals 186/129. -/
theorem cell9_arrivals :
    iter 186 1431301906 = 1 ∧ iter 129 12881717153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1431301906 ↔ P 12881717153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1431301906 ≠ iter k 12881717153 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2426: u = 163 + 2426*2048 = 4968611, B = 2861920018, arrivals 149/149. -/
theorem cell10_arrivals :
    iter 149 2861920018 = 1 ∧ iter 149 25757280161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2861920018 ↔ P 25757280161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 51, value 29075213. -/
theorem cell10_meet : iter 51 2861920018 = iter 51 25757280161 := by
  decide +kernel
/-- Cell 11 at j = 2426: u = 1187 + 2426*4096 = 9938083, B = 5724335890, arrivals 142/199. -/
theorem cell11_arrivals :
    iter 142 5724335890 = 1 ∧ iter 199 51519023009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5724335890 ↔ P 51519023009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5724335890 ≠ iter k 51519023009 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2426: u = 7331 + 2426*8192 = 19881123, B = 11451526930, arrivals 132/132. -/
theorem cell12_arrivals :
    iter 132 11451526930 = 1 ∧ iter 132 103063742369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11451526930 ↔ P 103063742369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 57, value 201980. -/
theorem cell12_meet : iter 57 11451526930 = iter 57 103063742369 := by
  decide +kernel
/-- Cell 13 at j = 2426: u = 3235 + 2426*16384 = 39750819, B = 22896471826, arrivals 190/171. -/
theorem cell13_arrivals :
    iter 190 22896471826 = 1 ∧ iter 171 206068246433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22896471826 ↔ P 206068246433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 22896471826 ≠ iter k 206068246433 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2426: u = 11427 + 2426*32768 = 79506595, B = 45795798802, arrivals 191/191. -/
theorem cell14_arrivals :
    iter 191 45795798802 = 1 ∧ iter 191 412162189217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45795798802 ↔ P 412162189217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 43, value 18153524. -/
theorem cell14_meet : iter 43 45795798802 = iter 43 412162189217 := by
  decide +kernel
/-- Cell 16 at j = 2426: u = 27811 + 2426*131072 = 318008483, B = 183172886290, arrivals 109/174. -/
theorem cell16_arrivals :
    iter 109 183172886290 = 1 ∧ iter 174 1648555976609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183172886290 ↔ P 1648555976609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 183172886290 ≠ iter k 1648555976609 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2426: u = 224419 + 2426*262144 = 636185763, B = 366442999570, arrivals 121/278. -/
theorem cell17_arrivals :
    iter 121 366442999570 = 1 ∧ iter 278 3297986996129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 366442999570 ↔ P 3297986996129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 366442999570 ≠ iter k 3297986996129 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2426: u = 93347 + 2426*524288 = 1272016035, B = 732681236242, arrivals 138/206. -/
theorem cell18_arrivals :
    iter 138 732681236242 = 1 ∧ iter 206 6594131126177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 732681236242 ↔ P 6594131126177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 205, value 2. -/
theorem cell18_meet : iter 205 732681236242 = iter 205 6594131126177 := by
  decide +kernel
/-- Cell 28 at j = 2426: u = 409824419 + 2426*452984832 = 1099351026851, B = 633226191466258, arrivals 162/173. -/
theorem cell28_arrivals :
    iter 162 633226191466258 = 1 ∧ iter 173 5699035723196321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 633226191466258 ↔ P 5699035723196321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 633226191466258 ≠ iter k 5699035723196321 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 10 opposite-parity cells at j = 2426: [1, 2, 3, 5, 9, 11, 13, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5590162 ≠ iter k 50311457 ∧
    iter k 11183122 ≠ iter k 100648097 ∧
    iter k 22364434 ≠ iter k 201279905 ∧
    iter k 89433874 ≠ iter k 804904865 ∧
    iter k 1431301906 ≠ iter k 12881717153 ∧
    iter k 5724335890 ≠ iter k 51519023009 ∧
    iter k 22896471826 ≠ iter k 206068246433 ∧
    iter k 183172886290 ≠ iter k 1648555976609 ∧
    iter k 366442999570 ≠ iter k 3297986996129 ∧
    iter k 633226191466258 ≠ iter k 5699035723196321 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell9_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2426
