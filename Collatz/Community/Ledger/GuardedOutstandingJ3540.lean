set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3540.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3540, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3540 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3540.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3540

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










/-- Cell 0 at j = 3540: u = 0 + 3540*2 = 7080, B = 4078162, arrivals 130/187. -/
theorem cell0_arrivals :
    iter 130 4078162 = 1 ∧ iter 187 36703457 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4078162 ↔ P 36703457 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4078162 ≠ iter k 36703457 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3540: u = 1 + 3540*4 = 14161, B = 8156818, arrivals 96/96. -/
theorem cell1_arrivals :
    iter 96 8156818 = 1 ∧ iter 96 73411361 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8156818 ↔ P 73411361 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 70, value 9335. -/
theorem cell1_meet : iter 70 8156818 = iter 70 73411361 := by
  decide +kernel
/-- Cell 2 at j = 3540: u = 7 + 3540*8 = 28327, B = 16316434, arrivals 132/132. -/
theorem cell2_arrivals :
    iter 132 16316434 = 1 ∧ iter 132 146847905 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16316434 ↔ P 146847905 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 37, value 1241831. -/
theorem cell2_meet : iter 37 16316434 = iter 37 146847905 := by
  decide +kernel
/-- Cell 3 at j = 3540: u = 11 + 3540*16 = 56651, B = 32631058, arrivals 133/133. -/
theorem cell3_arrivals :
    iter 133 32631058 = 1 ∧ iter 133 293679521 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32631058 ↔ P 293679521 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 37, value 67055060. -/
theorem cell3_meet : iter 37 32631058 = iter 37 293679521 := by
  decide +kernel
/-- Cell 4 at j = 3540: u = 19 + 3540*32 = 113299, B = 65260306, arrivals 80/99. -/
theorem cell4_arrivals :
    iter 80 65260306 = 1 ∧ iter 99 587342753 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65260306 ↔ P 587342753 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 65260306 ≠ iter k 587342753 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3540: u = 3 + 3540*64 = 226563, B = 130500370, arrivals 135/303. -/
theorem cell5_arrivals :
    iter 135 130500370 = 1 ∧ iter 303 1174503329 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 130500370 ↔ P 1174503329 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 302, value 2. -/
theorem cell5_meet : iter 302 130500370 = iter 302 1174503329 := by
  decide +kernel
/-- Cell 6 at j = 3540: u = 99 + 3540*128 = 453219, B = 261054226, arrivals 82/101. -/
theorem cell6_arrivals :
    iter 82 261054226 = 1 ∧ iter 101 2349488033 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 261054226 ↔ P 2349488033 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 261054226 ≠ iter k 2349488033 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3540: u = 35 + 3540*256 = 906275, B = 522014482, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 522014482 = 1 ∧ iter 137 4698130337 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 522014482 ↔ P 4698130337 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 52260392. -/
theorem cell7_meet : iter 16 522014482 = iter 16 4698130337 := by
  decide +kernel
/-- Cell 8 at j = 3540: u = 419 + 3540*512 = 1812899, B = 1044229906, arrivals 138/149. -/
theorem cell8_arrivals :
    iter 138 1044229906 = 1 ∧ iter 149 9398069153 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1044229906 ↔ P 9398069153 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1044229906 ≠ iter k 9398069153 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3540: u = 675 + 3540*1024 = 3625635, B = 2088365842, arrivals 93/104. -/
theorem cell9_arrivals :
    iter 93 2088365842 = 1 ∧ iter 104 18795292577 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2088365842 ↔ P 18795292577 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2088365842 ≠ iter k 18795292577 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3540: u = 163 + 3540*2048 = 7250083, B = 4176047890, arrivals 140/167. -/
theorem cell10_arrivals :
    iter 140 4176047890 = 1 ∧ iter 167 37584431009 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4176047890 ↔ P 37584431009 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4176047890 ≠ iter k 37584431009 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3540: u = 1187 + 3540*4096 = 14501027, B = 8352591634, arrivals 106/141. -/
theorem cell11_arrivals :
    iter 106 8352591634 = 1 ∧ iter 141 75173324705 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8352591634 ↔ P 75173324705 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8352591634 ≠ iter k 75173324705 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3540: u = 7331 + 3540*8192 = 29007011, B = 16708038418, arrivals 88/161. -/
theorem cell12_arrivals :
    iter 88 16708038418 = 1 ∧ iter 161 150372345761 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16708038418 ↔ P 150372345761 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16708038418 ≠ iter k 150372345761 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3540: u = 3235 + 3540*16384 = 58002595, B = 33409494802, arrivals 292/170. -/
theorem cell13_arrivals :
    iter 292 33409494802 = 1 ∧ iter 170 300685453217 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33409494802 ↔ P 300685453217 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 291, value 2. -/
theorem cell13_meet : iter 291 33409494802 = iter 291 300685453217 := by
  decide +kernel
/-- Cell 14 at j = 3540: u = 11427 + 3540*32768 = 116010147, B = 66821844754, arrivals 182/144. -/
theorem cell14_arrivals :
    iter 182 66821844754 = 1 ∧ iter 144 601396602785 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66821844754 ↔ P 601396602785 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 181, value 2. -/
theorem cell14_meet : iter 181 66821844754 = iter 181 601396602785 := by
  decide +kernel
/-- Cell 16 at j = 3540: u = 27811 + 3540*131072 = 464022691, B = 267277070098, arrivals 146/146. -/
theorem cell16_arrivals :
    iter 146 267277070098 = 1 ∧ iter 146 2405493630881 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 267277070098 ↔ P 2405493630881 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 50, value 67045871. -/
theorem cell16_meet : iter 50 267277070098 = iter 50 2405493630881 := by
  decide +kernel
/-- Cell 17 at j = 3540: u = 224419 + 3540*262144 = 928214179, B = 534651367186, arrivals 147/212. -/
theorem cell17_arrivals :
    iter 147 534651367186 = 1 ∧ iter 212 4811862304673 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 534651367186 ↔ P 4811862304673 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 534651367186 ≠ iter k 4811862304673 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3540: u = 93347 + 3540*524288 = 1856072867, B = 1069097971474, arrivals 251/148. -/
theorem cell18_arrivals :
    iter 251 1069097971474 = 1 ∧ iter 148 9621881743265 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1069097971474 ↔ P 9621881743265 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1069097971474 ≠ iter k 9621881743265 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3540: u = 409824419 + 3540*452984832 = 1603976129699, B = 923890250706706, arrivals 294/359. -/
theorem cell28_arrivals :
    iter 294 923890250706706 = 1 ∧ iter 359 8315012256360353 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 923890250706706 ↔ P 8315012256360353 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 923890250706706 ≠ iter k 8315012256360353 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 11 opposite-parity cells at j = 3540: [0, 4, 6, 8, 9, 10, 11, 12, 17, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4078162 ≠ iter k 36703457 ∧
    iter k 65260306 ≠ iter k 587342753 ∧
    iter k 261054226 ≠ iter k 2349488033 ∧
    iter k 1044229906 ≠ iter k 9398069153 ∧
    iter k 2088365842 ≠ iter k 18795292577 ∧
    iter k 4176047890 ≠ iter k 37584431009 ∧
    iter k 8352591634 ≠ iter k 75173324705 ∧
    iter k 16708038418 ≠ iter k 150372345761 ∧
    iter k 534651367186 ≠ iter k 4811862304673 ∧
    iter k 1069097971474 ≠ iter k 9621881743265 ∧
    iter k 923890250706706 ≠ iter k 8315012256360353 :=
  ⟨cell0_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3540
