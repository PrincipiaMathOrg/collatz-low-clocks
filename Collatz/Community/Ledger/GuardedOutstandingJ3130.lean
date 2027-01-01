set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3130.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3130, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3130 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3130.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3130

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










/-- Cell 0 at j = 3130: u = 0 + 3130*2 = 6260, B = 3605842, arrivals 190/117. -/
theorem cell0_arrivals :
    iter 190 3605842 = 1 ∧ iter 117 32452577 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3605842 ↔ P 32452577 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3605842 ≠ iter k 32452577 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3130: u = 1 + 3130*4 = 12521, B = 7212178, arrivals 153/153. -/
theorem cell1_arrivals :
    iter 153 7212178 = 1 ∧ iter 153 64909601 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7212178 ↔ P 64909601 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 29, value 5204513. -/
theorem cell1_meet : iter 29 7212178 = iter 29 64909601 := by
  decide +kernel
/-- Cell 2 at j = 3130: u = 7 + 3130*8 = 25047, B = 14427154, arrivals 51/154. -/
theorem cell2_arrivals :
    iter 51 14427154 = 1 ∧ iter 154 129844385 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14427154 ↔ P 129844385 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14427154 ≠ iter k 129844385 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3130: u = 11 + 3130*16 = 50091, B = 28852498, arrivals 155/155. -/
theorem cell3_arrivals :
    iter 155 28852498 = 1 ∧ iter 155 259672481 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28852498 ↔ P 259672481 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 41, value 1235216. -/
theorem cell3_meet : iter 41 28852498 = iter 41 259672481 := by
  decide +kernel
/-- Cell 4 at j = 3130: u = 19 + 3130*32 = 100179, B = 57703186, arrivals 121/102. -/
theorem cell4_arrivals :
    iter 121 57703186 = 1 ∧ iter 102 519328673 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 57703186 ↔ P 519328673 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 57703186 ≠ iter k 519328673 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3130: u = 3 + 3130*64 = 200323, B = 115386130, arrivals 122/122. -/
theorem cell5_arrivals :
    iter 122 115386130 = 1 ∧ iter 122 1038475169 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115386130 ↔ P 1038475169 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 65, value 1408286. -/
theorem cell5_meet : iter 65 115386130 = iter 65 1038475169 := by
  decide +kernel
/-- Cell 6 at j = 3130: u = 99 + 3130*128 = 400739, B = 230825746, arrivals 158/104. -/
theorem cell6_arrivals :
    iter 158 230825746 = 1 ∧ iter 104 2077431713 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 230825746 ↔ P 2077431713 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 157, value 2. -/
theorem cell6_meet : iter 157 230825746 = iter 157 2077431713 := by
  decide +kernel
/-- Cell 7 at j = 3130: u = 35 + 3130*256 = 801315, B = 461557522, arrivals 132/124. -/
theorem cell7_arrivals :
    iter 132 461557522 = 1 ∧ iter 124 4154017697 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 461557522 ↔ P 4154017697 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 131, value 2. -/
theorem cell7_meet : iter 131 461557522 = iter 131 4154017697 := by
  decide +kernel
/-- Cell 8 at j = 3130: u = 419 + 3130*512 = 1602979, B = 923315986, arrivals 141/160. -/
theorem cell8_arrivals :
    iter 141 923315986 = 1 ∧ iter 160 8309843873 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 923315986 ↔ P 8309843873 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 923315986 ≠ iter k 8309843873 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3130: u = 675 + 3130*1024 = 3205795, B = 1846538002, arrivals 161/253. -/
theorem cell9_arrivals :
    iter 161 1846538002 = 1 ∧ iter 253 16618842017 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1846538002 ↔ P 16618842017 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 252, value 2. -/
theorem cell9_meet : iter 252 1846538002 = iter 252 16618842017 := by
  decide +kernel
/-- Cell 10 at j = 3130: u = 163 + 3130*2048 = 6410403, B = 3692392210, arrivals 73/173. -/
theorem cell10_arrivals :
    iter 73 3692392210 = 1 ∧ iter 173 33231529889 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3692392210 ↔ P 33231529889 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 172, value 2. -/
theorem cell10_meet : iter 172 3692392210 = iter 172 33231529889 := by
  decide +kernel
/-- Cell 11 at j = 3130: u = 1187 + 3130*4096 = 12821667, B = 7385280274, arrivals 163/163. -/
theorem cell11_arrivals :
    iter 163 7385280274 = 1 ∧ iter 163 66467522465 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7385280274 ↔ P 66467522465 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 28, value 131590541. -/
theorem cell11_meet : iter 28 7385280274 = iter 28 66467522465 := by
  decide +kernel
/-- Cell 12 at j = 3130: u = 7331 + 3130*8192 = 25648291, B = 14773415698, arrivals 164/164. -/
theorem cell12_arrivals :
    iter 164 14773415698 = 1 ∧ iter 164 132960741281 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14773415698 ↔ P 132960741281 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 77, value 1631. -/
theorem cell12_meet : iter 77 14773415698 = iter 77 132960741281 := by
  decide +kernel
/-- Cell 13 at j = 3130: u = 3235 + 3130*16384 = 51285155, B = 29540249362, arrivals 160/160. -/
theorem cell13_arrivals :
    iter 160 29540249362 = 1 ∧ iter 160 265862244257 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29540249362 ↔ P 265862244257 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 44, value 17564699. -/
theorem cell13_meet : iter 44 29540249362 = iter 44 265862244257 := by
  decide +kernel
/-- Cell 14 at j = 3130: u = 11427 + 3130*32768 = 102575267, B = 59083353874, arrivals 139/139. -/
theorem cell14_arrivals :
    iter 139 59083353874 = 1 ∧ iter 139 531750184865 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59083353874 ↔ P 531750184865 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 35, value 24673691. -/
theorem cell14_meet : iter 35 59083353874 = iter 35 531750184865 := by
  decide +kernel
/-- Cell 16 at j = 3130: u = 27811 + 3130*131072 = 410283171, B = 236323106578, arrivals 103/133. -/
theorem cell16_arrivals :
    iter 103 236323106578 = 1 ∧ iter 133 2126907959201 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 236323106578 ↔ P 2126907959201 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 132, value 2. -/
theorem cell16_meet : iter 132 236323106578 = iter 132 2126907959201 := by
  decide +kernel
/-- Cell 17 at j = 3130: u = 224419 + 3130*262144 = 820735139, B = 472743440146, arrivals 164/196. -/
theorem cell17_arrivals :
    iter 164 472743440146 = 1 ∧ iter 196 4254690961313 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 472743440146 ↔ P 4254690961313 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 195, value 2. -/
theorem cell17_meet : iter 195 472743440146 = iter 195 4254690961313 := by
  decide +kernel
/-- Cell 18 at j = 3130: u = 93347 + 3130*524288 = 1641114787, B = 945282117394, arrivals 132/132. -/
theorem cell18_arrivals :
    iter 132 945282117394 = 1 ∧ iter 132 8507539056545 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 945282117394 ↔ P 8507539056545 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 43, value 124903748. -/
theorem cell18_meet : iter 43 945282117394 = iter 43 8507539056545 := by
  decide +kernel
/-- Cell 28 at j = 3130: u = 409824419 + 3130*452984832 = 1418252348579, B = 816913352781586, arrivals 140/343. -/
theorem cell28_arrivals :
    iter 140 816913352781586 = 1 ∧ iter 343 7352220175034273 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 816913352781586 ↔ P 7352220175034273 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 816913352781586 ≠ iter k 7352220175034273 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 5 opposite-parity cells at j = 3130: [0, 2, 4, 8, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3605842 ≠ iter k 32452577 ∧
    iter k 14427154 ≠ iter k 129844385 ∧
    iter k 57703186 ≠ iter k 519328673 ∧
    iter k 923315986 ≠ iter k 8309843873 ∧
    iter k 816913352781586 ≠ iter k 7352220175034273 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell8_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3130
