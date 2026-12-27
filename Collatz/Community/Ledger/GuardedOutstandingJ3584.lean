set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3584.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3584, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3584 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3584.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3584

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










/-- Cell 0 at j = 3584: u = 0 + 3584*2 = 7168, B = 4128850, arrivals 92/111. -/
theorem cell0_arrivals :
    iter 92 4128850 = 1 ∧ iter 111 37159649 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4128850 ↔ P 37159649 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 4128850 ≠ iter k 37159649 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3584: u = 1 + 3584*4 = 14337, B = 8258194, arrivals 115/115. -/
theorem cell1_arrivals :
    iter 115 8258194 = 1 ∧ iter 115 74323745 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8258194 ↔ P 74323745 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 90, value 4790. -/
theorem cell1_meet : iter 90 8258194 = iter 90 74323745 := by
  decide +kernel
/-- Cell 2 at j = 3584: u = 7 + 3584*8 = 28679, B = 16519186, arrivals 94/113. -/
theorem cell2_arrivals :
    iter 94 16519186 = 1 ∧ iter 113 148672673 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16519186 ↔ P 148672673 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16519186 ≠ iter k 148672673 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3584: u = 11 + 3584*16 = 57355, B = 33036562, arrivals 114/76. -/
theorem cell3_arrivals :
    iter 114 33036562 = 1 ∧ iter 76 297329057 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33036562 ↔ P 297329057 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 113, value 2. -/
theorem cell3_meet : iter 113 33036562 = iter 113 297329057 := by
  decide +kernel
/-- Cell 4 at j = 3584: u = 19 + 3584*32 = 114707, B = 66071314, arrivals 96/96. -/
theorem cell4_arrivals :
    iter 96 66071314 = 1 ∧ iter 96 594641825 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66071314 ↔ P 594641825 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 70, value 2801. -/
theorem cell4_meet : iter 70 66071314 = iter 70 594641825 := by
  decide +kernel
/-- Cell 5 at j = 3584: u = 3 + 3584*64 = 229379, B = 132122386, arrivals 97/97. -/
theorem cell5_arrivals :
    iter 97 132122386 = 1 ∧ iter 97 1189101473 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132122386 ↔ P 1189101473 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 63, value 8849. -/
theorem cell5_meet : iter 63 132122386 = iter 63 1189101473 := by
  decide +kernel
/-- Cell 6 at j = 3584: u = 99 + 3584*128 = 458851, B = 264298258, arrivals 117/155. -/
theorem cell6_arrivals :
    iter 117 264298258 = 1 ∧ iter 155 2378684321 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264298258 ↔ P 2378684321 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 154, value 2. -/
theorem cell6_meet : iter 154 264298258 = iter 154 2378684321 := by
  decide +kernel
/-- Cell 7 at j = 3584: u = 35 + 3584*256 = 917539, B = 528502546, arrivals 118/118. -/
theorem cell7_arrivals :
    iter 118 528502546 = 1 ∧ iter 118 4756522913 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 528502546 ↔ P 4756522913 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 52909931. -/
theorem cell7_meet : iter 16 528502546 = iter 16 4756522913 := by
  decide +kernel
/-- Cell 8 at j = 3584: u = 419 + 3584*512 = 1835427, B = 1057206034, arrivals 157/157. -/
theorem cell8_arrivals :
    iter 157 1057206034 = 1 ∧ iter 157 9514854305 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1057206034 ↔ P 9514854305 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 79379984. -/
theorem cell8_meet : iter 18 1057206034 = iter 18 9514854305 := by
  decide +kernel
/-- Cell 9 at j = 3584: u = 675 + 3584*1024 = 3670691, B = 2114318098, arrivals 101/123. -/
theorem cell9_arrivals :
    iter 101 2114318098 = 1 ∧ iter 123 19028862881 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2114318098 ↔ P 19028862881 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 122, value 2. -/
theorem cell9_meet : iter 122 2114318098 = iter 122 19028862881 := by
  decide +kernel
/-- Cell 10 at j = 3584: u = 163 + 3584*2048 = 7340195, B = 4227952402, arrivals 235/232. -/
theorem cell10_arrivals :
    iter 235 4227952402 = 1 ∧ iter 232 38051571617 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4227952402 ↔ P 38051571617 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4227952402 ≠ iter k 38051571617 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3584: u = 1187 + 3584*4096 = 14681251, B = 8456400658, arrivals 122/206. -/
theorem cell11_arrivals :
    iter 122 8456400658 = 1 ∧ iter 206 76107605921 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8456400658 ↔ P 76107605921 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 205, value 2. -/
theorem cell11_meet : iter 205 8456400658 = iter 205 76107605921 := by
  decide +kernel
/-- Cell 12 at j = 3584: u = 7331 + 3584*8192 = 29367459, B = 16915656466, arrivals 199/188. -/
theorem cell12_arrivals :
    iter 199 16915656466 = 1 ∧ iter 188 152240908193 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16915656466 ↔ P 152240908193 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16915656466 ≠ iter k 152240908193 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3584: u = 3235 + 3584*16384 = 58723491, B = 33824730898, arrivals 162/162. -/
theorem cell13_arrivals :
    iter 162 33824730898 = 1 ∧ iter 162 304422578081 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33824730898 ↔ P 304422578081 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 40, value 2896165550. -/
theorem cell13_meet : iter 40 33824730898 = iter 40 304422578081 := by
  decide +kernel
/-- Cell 14 at j = 3584: u = 11427 + 3584*32768 = 117451939, B = 67652316946, arrivals 201/285. -/
theorem cell14_arrivals :
    iter 201 67652316946 = 1 ∧ iter 285 608870852513 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67652316946 ↔ P 608870852513 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 284, value 2. -/
theorem cell14_meet : iter 284 67652316946 = iter 284 608870852513 := by
  decide +kernel
/-- Cell 16 at j = 3584: u = 27811 + 3584*131072 = 469789859, B = 270598958866, arrivals 211/138. -/
theorem cell16_arrivals :
    iter 211 270598958866 = 1 ∧ iter 138 2435390629793 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 270598958866 ↔ P 2435390629793 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 270598958866 ≠ iter k 2435390629793 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3584: u = 224419 + 3584*262144 = 939748515, B = 541295144722, arrivals 185/185. -/
theorem cell17_arrivals :
    iter 185 541295144722 = 1 ∧ iter 185 4871656302497 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 541295144722 ↔ P 4871656302497 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 79, value 403229. -/
theorem cell17_meet : iter 79 541295144722 = iter 79 4871656302497 := by
  decide +kernel
/-- Cell 18 at j = 3584: u = 93347 + 3584*524288 = 1879141539, B = 1082385526546, arrivals 205/167. -/
theorem cell18_arrivals :
    iter 205 1082385526546 = 1 ∧ iter 167 9741469738913 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1082385526546 ↔ P 9741469738913 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 1082385526546 = iter 204 9741469738913 := by
  decide +kernel
/-- Cell 28 at j = 3584: u = 409824419 + 3584*452984832 = 1623907462307, B = 935370698288914, arrivals 237/275. -/
theorem cell28_arrivals :
    iter 237 935370698288914 = 1 ∧ iter 275 8418336284600225 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 935370698288914 ↔ P 8418336284600225 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 274, value 2. -/
theorem cell28_meet : iter 274 935370698288914 = iter 274 8418336284600225 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3584: [0, 2, 10, 12, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 4128850 ≠ iter k 37159649 ∧
    iter k 16519186 ≠ iter k 148672673 ∧
    iter k 4227952402 ≠ iter k 38051571617 ∧
    iter k 16915656466 ≠ iter k 152240908193 ∧
    iter k 270598958866 ≠ iter k 2435390629793 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3584
