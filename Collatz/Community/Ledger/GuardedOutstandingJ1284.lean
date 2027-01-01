set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1284.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1284, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1284 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1284.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1284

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










/-- Cell 0 at j = 1284: u = 0 + 1284*2 = 2568, B = 1479250, arrivals 111/111. -/
theorem cell0_arrivals :
    iter 111 1479250 = 1 ∧ iter 111 13313249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1479250 ↔ P 13313249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 27, value 52715. -/
theorem cell0_meet : iter 27 1479250 = iter 27 13313249 := by
  decide +kernel
/-- Cell 1 at j = 1284: u = 1 + 1284*4 = 5137, B = 2958994, arrivals 185/120. -/
theorem cell1_arrivals :
    iter 185 2958994 = 1 ∧ iter 120 26630945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2958994 ↔ P 26630945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 2958994 ≠ iter k 26630945 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1284: u = 7 + 1284*8 = 10279, B = 5920786, arrivals 83/83. -/
theorem cell2_arrivals :
    iter 83 5920786 = 1 ∧ iter 83 53287073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5920786 ↔ P 53287073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 73, value 11. -/
theorem cell2_meet : iter 73 5920786 = iter 73 53287073 := by
  decide +kernel
/-- Cell 3 at j = 1284: u = 11 + 1284*16 = 20555, B = 11839762, arrivals 187/98. -/
theorem cell3_arrivals :
    iter 187 11839762 = 1 ∧ iter 98 106557857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11839762 ↔ P 106557857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 11839762 ≠ iter k 106557857 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1284: u = 19 + 1284*32 = 41107, B = 23677714, arrivals 123/58. -/
theorem cell4_arrivals :
    iter 123 23677714 = 1 ∧ iter 58 213099425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23677714 ↔ P 213099425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 23677714 ≠ iter k 213099425 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1284: u = 3 + 1284*64 = 82179, B = 47335186, arrivals 170/100. -/
theorem cell5_arrivals :
    iter 170 47335186 = 1 ∧ iter 100 426016673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47335186 ↔ P 426016673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 169, value 2. -/
theorem cell5_meet : iter 169 47335186 = iter 169 426016673 := by
  decide +kernel
/-- Cell 6 at j = 1284: u = 99 + 1284*128 = 164451, B = 94723858, arrivals 106/87. -/
theorem cell6_arrivals :
    iter 106 94723858 = 1 ∧ iter 87 852514721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94723858 ↔ P 852514721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 94723858 ≠ iter k 852514721 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1284: u = 35 + 1284*256 = 328739, B = 189353746, arrivals 145/145. -/
theorem cell7_arrivals :
    iter 145 189353746 = 1 ∧ iter 145 1704183713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189353746 ↔ P 1704183713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 18956756. -/
theorem cell7_meet : iter 16 189353746 = iter 16 1704183713 := by
  decide +kernel
/-- Cell 8 at j = 1284: u = 419 + 1284*512 = 657827, B = 378908434, arrivals 108/89. -/
theorem cell8_arrivals :
    iter 108 378908434 = 1 ∧ iter 89 3410175905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378908434 ↔ P 3410175905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 378908434 ≠ iter k 3410175905 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 1284: u = 675 + 1284*1024 = 1315491, B = 757722898, arrivals 193/193. -/
theorem cell9_arrivals :
    iter 193 757722898 = 1 ∧ iter 193 6819506081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 757722898 ↔ P 6819506081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 87, value 43400. -/
theorem cell9_meet : iter 87 757722898 = iter 87 6819506081 := by
  decide +kernel
/-- Cell 10 at j = 1284: u = 163 + 1284*2048 = 2629795, B = 1514762002, arrivals 121/140. -/
theorem cell10_arrivals :
    iter 121 1514762002 = 1 ∧ iter 140 13632858017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1514762002 ↔ P 13632858017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1514762002 ≠ iter k 13632858017 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 1284: u = 1187 + 1284*4096 = 5260451, B = 3030019858, arrivals 195/195. -/
theorem cell11_arrivals :
    iter 195 3030019858 = 1 ∧ iter 195 27270178721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3030019858 ↔ P 27270178721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 27, value 107977475. -/
theorem cell11_meet : iter 27 3030019858 = iter 27 27270178721 := by
  decide +kernel
/-- Cell 12 at j = 1284: u = 7331 + 1284*8192 = 10525859, B = 6062894866, arrivals 123/169. -/
theorem cell12_arrivals :
    iter 123 6062894866 = 1 ∧ iter 169 54566053793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6062894866 ↔ P 54566053793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 168, value 2. -/
theorem cell12_meet : iter 168 6062894866 = iter 168 54566053793 := by
  decide +kernel
/-- Cell 13 at j = 1284: u = 3235 + 1284*16384 = 21040291, B = 12119207698, arrivals 216/140. -/
theorem cell13_arrivals :
    iter 216 12119207698 = 1 ∧ iter 140 109072869281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12119207698 ↔ P 109072869281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 215, value 2. -/
theorem cell13_meet : iter 215 12119207698 = iter 215 109072869281 := by
  decide +kernel
/-- Cell 14 at j = 1284: u = 11427 + 1284*32768 = 42085539, B = 24241270546, arrivals 193/125. -/
theorem cell14_arrivals :
    iter 193 24241270546 = 1 ∧ iter 125 218171434913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24241270546 ↔ P 218171434913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 192, value 2. -/
theorem cell14_meet : iter 192 24241270546 = iter 192 218171434913 := by
  decide +kernel
/-- Cell 16 at j = 1284: u = 27811 + 1284*131072 = 168324259, B = 96954773266, arrivals 111/200. -/
theorem cell16_arrivals :
    iter 111 96954773266 = 1 ∧ iter 200 872592959393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 96954773266 ↔ P 872592959393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 96954773266 ≠ iter k 872592959393 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1284: u = 224419 + 1284*262144 = 336817315, B = 194006773522, arrivals 193/98. -/
theorem cell17_arrivals :
    iter 193 194006773522 = 1 ∧ iter 98 1746060961697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 194006773522 ↔ P 1746060961697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 194006773522 ≠ iter k 1746060961697 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 1284: u = 93347 + 1284*524288 = 673279139, B = 387808784146, arrivals 145/197. -/
theorem cell18_arrivals :
    iter 145 387808784146 = 1 ∧ iter 197 3490279057313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387808784146 ↔ P 3490279057313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 196, value 2. -/
theorem cell18_meet : iter 196 387808784146 = iter 196 3490279057313 := by
  decide +kernel
/-- Cell 28 at j = 1284: u = 409824419 + 1284*452984832 = 582042348707, B = 335256392855314, arrivals 299/188. -/
theorem cell28_arrivals :
    iter 299 335256392855314 = 1 ∧ iter 188 3017307535697825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335256392855314 ↔ P 3017307535697825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 335256392855314 ≠ iter k 3017307535697825 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 1284: [1, 3, 4, 6, 8, 10, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2958994 ≠ iter k 26630945 ∧
    iter k 11839762 ≠ iter k 106557857 ∧
    iter k 23677714 ≠ iter k 213099425 ∧
    iter k 94723858 ≠ iter k 852514721 ∧
    iter k 378908434 ≠ iter k 3410175905 ∧
    iter k 1514762002 ≠ iter k 13632858017 ∧
    iter k 96954773266 ≠ iter k 872592959393 ∧
    iter k 194006773522 ≠ iter k 1746060961697 ∧
    iter k 335256392855314 ≠ iter k 3017307535697825 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1284
