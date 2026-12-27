set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3224.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3224, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3224 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3224.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3224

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










/-- Cell 0 at j = 3224: u = 0 + 3224*2 = 6448, B = 3714130, arrivals 179/106. -/
theorem cell0_arrivals :
    iter 179 3714130 = 1 ∧ iter 106 33427169 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3714130 ↔ P 33427169 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3714130 ≠ iter k 33427169 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3224: u = 1 + 3224*4 = 12897, B = 7428754, arrivals 161/96. -/
theorem cell1_arrivals :
    iter 161 7428754 = 1 ∧ iter 96 66858785 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7428754 ↔ P 66858785 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7428754 ≠ iter k 66858785 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3224: u = 7 + 3224*8 = 25799, B = 14860306, arrivals 127/97. -/
theorem cell2_arrivals :
    iter 127 14860306 = 1 ∧ iter 97 133742753 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14860306 ↔ P 133742753 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 126, value 2. -/
theorem cell2_meet : iter 126 14860306 = iter 126 133742753 := by
  decide +kernel
/-- Cell 3 at j = 3224: u = 11 + 3224*16 = 51595, B = 29718802, arrivals 155/182. -/
theorem cell3_arrivals :
    iter 155 29718802 = 1 ∧ iter 182 267469217 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29718802 ↔ P 267469217 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29718802 ≠ iter k 267469217 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3224: u = 19 + 3224*32 = 103187, B = 59435794, arrivals 110/110. -/
theorem cell4_arrivals :
    iter 110 59435794 = 1 ∧ iter 110 534922145 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59435794 ↔ P 534922145 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 20, value 3347039. -/
theorem cell4_meet : iter 20 59435794 = iter 20 534922145 := by
  decide +kernel
/-- Cell 5 at j = 3224: u = 3 + 3224*64 = 206339, B = 118851346, arrivals 130/157. -/
theorem cell5_arrivals :
    iter 130 118851346 = 1 ∧ iter 157 1069662113 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118851346 ↔ P 1069662113 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 118851346 ≠ iter k 1069662113 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3224: u = 99 + 3224*128 = 412771, B = 237756178, arrivals 139/128. -/
theorem cell6_arrivals :
    iter 139 237756178 = 1 ∧ iter 128 2139805601 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237756178 ↔ P 2139805601 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 237756178 ≠ iter k 2139805601 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3224: u = 35 + 3224*256 = 825379, B = 475418386, arrivals 140/140. -/
theorem cell7_arrivals :
    iter 140 475418386 = 1 ∧ iter 140 4278765473 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 475418386 ↔ P 4278765473 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 47595521. -/
theorem cell7_meet : iter 16 475418386 = iter 16 4278765473 := by
  decide +kernel
/-- Cell 8 at j = 3224: u = 419 + 3224*512 = 1651107, B = 951037714, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 951037714 = 1 ∧ iter 103 8559339425 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 951037714 ↔ P 8559339425 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 71408369. -/
theorem cell8_meet : iter 18 951037714 = iter 18 8559339425 := by
  decide +kernel
/-- Cell 9 at j = 3224: u = 675 + 3224*1024 = 3302051, B = 1901981458, arrivals 207/207. -/
theorem cell9_arrivals :
    iter 207 1901981458 = 1 ∧ iter 207 17117833121 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1901981458 ↔ P 17117833121 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 28, value 101668223. -/
theorem cell9_meet : iter 28 1901981458 = iter 28 17117833121 := by
  decide +kernel
/-- Cell 10 at j = 3224: u = 163 + 3224*2048 = 6602915, B = 3803279122, arrivals 143/135. -/
theorem cell10_arrivals :
    iter 143 3803279122 = 1 ∧ iter 135 34229512097 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3803279122 ↔ P 34229512097 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 142, value 2. -/
theorem cell10_meet : iter 142 3803279122 = iter 142 34229512097 := by
  decide +kernel
/-- Cell 11 at j = 3224: u = 1187 + 3224*4096 = 13206691, B = 7607054098, arrivals 171/106. -/
theorem cell11_arrivals :
    iter 171 7607054098 = 1 ∧ iter 106 68463486881 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7607054098 ↔ P 68463486881 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7607054098 ≠ iter k 68463486881 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3224: u = 7331 + 3224*8192 = 26418339, B = 15216963346, arrivals 118/218. -/
theorem cell12_arrivals :
    iter 118 15216963346 = 1 ∧ iter 218 136952670113 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15216963346 ↔ P 136952670113 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 217, value 2. -/
theorem cell12_meet : iter 217 15216963346 = iter 217 136952670113 := by
  decide +kernel
/-- Cell 13 at j = 3224: u = 3235 + 3224*16384 = 52825251, B = 30427344658, arrivals 157/157. -/
theorem cell13_arrivals :
    iter 157 30427344658 = 1 ∧ iter 157 273846101921 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30427344658 ↔ P 273846101921 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 97, value 137855. -/
theorem cell13_meet : iter 97 30427344658 = iter 97 273846101921 := by
  decide +kernel
/-- Cell 14 at j = 3224: u = 11427 + 3224*32768 = 105655459, B = 60857544466, arrivals 212/212. -/
theorem cell14_arrivals :
    iter 212 60857544466 = 1 ∧ iter 212 547717900193 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 60857544466 ↔ P 547717900193 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 228731465. -/
theorem cell14_meet : iter 35 60857544466 = iter 35 547717900193 := by
  decide +kernel
/-- Cell 16 at j = 3224: u = 27811 + 3224*131072 = 422603939, B = 243419868946, arrivals 206/160. -/
theorem cell16_arrivals :
    iter 206 243419868946 = 1 ∧ iter 160 2190778820513 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 243419868946 ↔ P 2190778820513 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 205, value 2. -/
theorem cell16_meet : iter 205 243419868946 = iter 205 2190778820513 := by
  decide +kernel
/-- Cell 17 at j = 3224: u = 224419 + 3224*262144 = 845376675, B = 486936964882, arrivals 196/131. -/
theorem cell17_arrivals :
    iter 196 486936964882 = 1 ∧ iter 131 4382432683937 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 486936964882 ↔ P 4382432683937 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 486936964882 ≠ iter k 4382432683937 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3224: u = 93347 + 3224*524288 = 1690397859, B = 973669166866, arrivals 162/197. -/
theorem cell18_arrivals :
    iter 162 973669166866 = 1 ∧ iter 197 8763022501793 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 973669166866 ↔ P 8763022501793 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 973669166866 ≠ iter k 8763022501793 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3224: u = 409824419 + 3224*452984832 = 1460832922787, B = 841439763525394, arrivals 259/259. -/
theorem cell28_arrivals :
    iter 259 841439763525394 = 1 ∧ iter 259 7572957871728545 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 841439763525394 ↔ P 7572957871728545 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 31270122938. -/
theorem cell28_meet : iter 48 841439763525394 = iter 48 7572957871728545 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 3224: [0, 1, 3, 5, 6, 11, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3714130 ≠ iter k 33427169 ∧
    iter k 7428754 ≠ iter k 66858785 ∧
    iter k 29718802 ≠ iter k 267469217 ∧
    iter k 118851346 ≠ iter k 1069662113 ∧
    iter k 237756178 ≠ iter k 2139805601 ∧
    iter k 7607054098 ≠ iter k 68463486881 ∧
    iter k 486936964882 ≠ iter k 4382432683937 ∧
    iter k 973669166866 ≠ iter k 8763022501793 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell11_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3224
