set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3788.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3788, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3788 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3788.  For the 10 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3788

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










/-- Cell 0 at j = 3788: u = 0 + 3788*2 = 7576, B = 4363858, arrivals 176/119. -/
theorem cell0_arrivals :
    iter 176 4363858 = 1 ∧ iter 119 39274721 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4363858 ↔ P 39274721 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4363858 ≠ iter k 39274721 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3788: u = 1 + 3788*4 = 15153, B = 8728210, arrivals 177/185. -/
theorem cell1_arrivals :
    iter 177 8728210 = 1 ∧ iter 185 78553889 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8728210 ↔ P 78553889 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 184, value 2. -/
theorem cell1_meet : iter 184 8728210 = iter 184 78553889 := by
  decide +kernel
/-- Cell 2 at j = 3788: u = 7 + 3788*8 = 30311, B = 17459218, arrivals 140/159. -/
theorem cell2_arrivals :
    iter 140 17459218 = 1 ∧ iter 159 157132961 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17459218 ↔ P 157132961 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 17459218 ≠ iter k 157132961 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3788: u = 11 + 3788*16 = 60619, B = 34916626, arrivals 201/201. -/
theorem cell3_arrivals :
    iter 201 34916626 = 1 ∧ iter 201 314249633 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34916626 ↔ P 314249633 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 61, value 6818519. -/
theorem cell3_meet : iter 61 34916626 = iter 61 314249633 := by
  decide +kernel
/-- Cell 4 at j = 3788: u = 19 + 3788*32 = 121235, B = 69831442, arrivals 245/69. -/
theorem cell4_arrivals :
    iter 245 69831442 = 1 ∧ iter 69 628482977 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69831442 ↔ P 628482977 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 244, value 2. -/
theorem cell4_meet : iter 244 69831442 = iter 244 628482977 := by
  decide +kernel
/-- Cell 5 at j = 3788: u = 3 + 3788*64 = 242435, B = 139642642, arrivals 208/181. -/
theorem cell5_arrivals :
    iter 208 139642642 = 1 ∧ iter 181 1256783777 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 139642642 ↔ P 1256783777 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 139642642 ≠ iter k 1256783777 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3788: u = 99 + 3788*128 = 484963, B = 279338770, arrivals 182/106. -/
theorem cell6_arrivals :
    iter 182 279338770 = 1 ∧ iter 106 2514048929 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 279338770 ↔ P 2514048929 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 181, value 2. -/
theorem cell6_meet : iter 181 279338770 = iter 181 2514048929 := by
  decide +kernel
/-- Cell 7 at j = 3788: u = 35 + 3788*256 = 969763, B = 558583570, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 558583570 = 1 ∧ iter 137 5027252129 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 558583570 ↔ P 5027252129 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 55921430. -/
theorem cell7_meet : iter 16 558583570 = iter 16 5027252129 := by
  decide +kernel
/-- Cell 8 at j = 3788: u = 419 + 3788*512 = 1939875, B = 1117368082, arrivals 192/73. -/
theorem cell8_arrivals :
    iter 192 1117368082 = 1 ∧ iter 73 10056312737 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1117368082 ↔ P 10056312737 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1117368082 ≠ iter k 10056312737 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3788: u = 675 + 3788*1024 = 3879587, B = 2234642194, arrivals 139/185. -/
theorem cell9_arrivals :
    iter 139 2234642194 = 1 ∧ iter 185 20111779745 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2234642194 ↔ P 20111779745 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 184, value 2. -/
theorem cell9_meet : iter 184 2234642194 = iter 184 20111779745 := by
  decide +kernel
/-- Cell 10 at j = 3788: u = 163 + 3788*2048 = 7757987, B = 4468600594, arrivals 186/213. -/
theorem cell10_arrivals :
    iter 186 4468600594 = 1 ∧ iter 213 40217405345 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4468600594 ↔ P 40217405345 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4468600594 ≠ iter k 40217405345 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3788: u = 1187 + 3788*4096 = 15516835, B = 8937697042, arrivals 214/141. -/
theorem cell11_arrivals :
    iter 214 8937697042 = 1 ∧ iter 141 80439273377 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8937697042 ↔ P 80439273377 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8937697042 ≠ iter k 80439273377 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3788: u = 7331 + 3788*8192 = 31038627, B = 17878249234, arrivals 150/253. -/
theorem cell12_arrivals :
    iter 150 17878249234 = 1 ∧ iter 253 160904243105 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17878249234 ↔ P 160904243105 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 17878249234 ≠ iter k 160904243105 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3788: u = 3235 + 3788*16384 = 62065827, B = 35749916434, arrivals 281/235. -/
theorem cell13_arrivals :
    iter 281 35749916434 = 1 ∧ iter 235 321749247905 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35749916434 ↔ P 321749247905 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 280, value 2. -/
theorem cell13_meet : iter 280 35749916434 = iter 280 321749247905 := by
  decide +kernel
/-- Cell 14 at j = 3788: u = 11427 + 3788*32768 = 124136611, B = 71502688018, arrivals 160/255. -/
theorem cell14_arrivals :
    iter 160 71502688018 = 1 ∧ iter 255 643524192161 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71502688018 ↔ P 643524192161 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 71502688018 ≠ iter k 643524192161 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3788: u = 27811 + 3788*131072 = 496528547, B = 286000443154, arrivals 162/146. -/
theorem cell16_arrivals :
    iter 162 286000443154 = 1 ∧ iter 146 2574003988385 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 286000443154 ↔ P 2574003988385 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 161, value 2. -/
theorem cell16_meet : iter 161 286000443154 = iter 161 2574003988385 := by
  decide +kernel
/-- Cell 17 at j = 3788: u = 224419 + 3788*262144 = 993225891, B = 572098113298, arrivals 174/193. -/
theorem cell17_arrivals :
    iter 174 572098113298 = 1 ∧ iter 193 5148883019681 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 572098113298 ↔ P 5148883019681 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 572098113298 ≠ iter k 5148883019681 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3788: u = 93347 + 3788*524288 = 1986096291, B = 1143991463698, arrivals 216/221. -/
theorem cell18_arrivals :
    iter 216 1143991463698 = 1 ∧ iter 221 10295923173281 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1143991463698 ↔ P 10295923173281 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1143991463698 ≠ iter k 10295923173281 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3788: u = 409824419 + 3788*452984832 = 1716316368035, B = 988598227988242, arrivals 169/169. -/
theorem cell28_arrivals :
    iter 169 988598227988242 = 1 ∧ iter 169 8897384051894177 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 988598227988242 ↔ P 8897384051894177 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 126, value 54737. -/
theorem cell28_meet : iter 126 988598227988242 = iter 126 8897384051894177 := by
  decide +kernel
/-- The 10 opposite-parity cells at j = 3788: [0, 2, 5, 8, 10, 11, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4363858 ≠ iter k 39274721 ∧
    iter k 17459218 ≠ iter k 157132961 ∧
    iter k 139642642 ≠ iter k 1256783777 ∧
    iter k 1117368082 ≠ iter k 10056312737 ∧
    iter k 4468600594 ≠ iter k 40217405345 ∧
    iter k 8937697042 ≠ iter k 80439273377 ∧
    iter k 17878249234 ≠ iter k 160904243105 ∧
    iter k 71502688018 ≠ iter k 643524192161 ∧
    iter k 572098113298 ≠ iter k 5148883019681 ∧
    iter k 1143991463698 ≠ iter k 10295923173281 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell5_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3788
