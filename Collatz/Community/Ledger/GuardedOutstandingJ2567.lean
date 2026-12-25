set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2567.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2567, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2567 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2567.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2567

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










/-- Cell 0 at j = 2567: u = 0 + 2567*2 = 5134, B = 2957266, arrivals 96/139. -/
theorem cell0_arrivals :
    iter 96 2957266 = 1 ∧ iter 139 26615393 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2957266 ↔ P 26615393 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2957266 ≠ iter k 26615393 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2567: u = 1 + 2567*4 = 10269, B = 5915026, arrivals 94/159. -/
theorem cell1_arrivals :
    iter 94 5915026 = 1 ∧ iter 159 53235233 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5915026 ↔ P 53235233 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5915026 ≠ iter k 53235233 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2567: u = 7 + 2567*8 = 20543, B = 11832850, arrivals 141/114. -/
theorem cell2_arrivals :
    iter 141 11832850 = 1 ∧ iter 114 106495649 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11832850 ↔ P 106495649 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11832850 ≠ iter k 106495649 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2567: u = 11 + 2567*16 = 41083, B = 23663890, arrivals 123/188. -/
theorem cell3_arrivals :
    iter 123 23663890 = 1 ∧ iter 188 212975009 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23663890 ↔ P 212975009 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23663890 ≠ iter k 212975009 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2567: u = 19 + 2567*32 = 82163, B = 47325970, arrivals 189/189. -/
theorem cell4_arrivals :
    iter 189 47325970 = 1 ∧ iter 189 425933729 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47325970 ↔ P 425933729 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 57, value 202844. -/
theorem cell4_meet : iter 57 47325970 = iter 57 425933729 := by
  decide +kernel
/-- Cell 5 at j = 2567: u = 3 + 2567*64 = 164291, B = 94631698, arrivals 101/133. -/
theorem cell5_arrivals :
    iter 101 94631698 = 1 ∧ iter 133 851685281 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94631698 ↔ P 851685281 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 132, value 2. -/
theorem cell5_meet : iter 132 94631698 = iter 132 851685281 := by
  decide +kernel
/-- Cell 6 at j = 2567: u = 99 + 2567*128 = 328675, B = 189316882, arrivals 102/102. -/
theorem cell6_arrivals :
    iter 102 189316882 = 1 ∧ iter 102 1703851937 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 189316882 ↔ P 1703851937 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 17990606. -/
theorem cell6_meet : iter 24 189316882 = iter 24 1703851937 := by
  decide +kernel
/-- Cell 7 at j = 2567: u = 35 + 2567*256 = 657187, B = 378539794, arrivals 103/146. -/
theorem cell7_arrivals :
    iter 103 378539794 = 1 ∧ iter 146 3406858145 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 378539794 ↔ P 3406858145 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 378539794 ≠ iter k 3406858145 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2567: u = 419 + 2567*512 = 1314723, B = 757280530, arrivals 104/104. -/
theorem cell8_arrivals :
    iter 104 757280530 = 1 ∧ iter 104 6815524769 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 757280530 ↔ P 6815524769 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 47, value 506567. -/
theorem cell8_meet : iter 47 757280530 = iter 47 6815524769 := by
  decide +kernel
/-- Cell 9 at j = 2567: u = 675 + 2567*1024 = 2629283, B = 1514467090, arrivals 121/121. -/
theorem cell9_arrivals :
    iter 121 1514467090 = 1 ∧ iter 121 13630203809 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1514467090 ↔ P 13630203809 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 115, value 20. -/
theorem cell9_meet : iter 115 1514467090 = iter 115 13630203809 := by
  decide +kernel
/-- Cell 10 at j = 2567: u = 163 + 2567*2048 = 5257379, B = 3028250386, arrivals 106/106. -/
theorem cell10_arrivals :
    iter 106 3028250386 = 1 ∧ iter 106 27254253473 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3028250386 ↔ P 27254253473 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 99, value 128. -/
theorem cell10_meet : iter 99 3028250386 = iter 99 27254253473 := by
  decide +kernel
/-- Cell 11 at j = 2567: u = 1187 + 2567*4096 = 10515619, B = 6056996626, arrivals 223/169. -/
theorem cell11_arrivals :
    iter 223 6056996626 = 1 ∧ iter 169 54512969633 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6056996626 ↔ P 54512969633 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 222, value 2. -/
theorem cell11_meet : iter 222 6056996626 = iter 222 54512969633 := by
  decide +kernel
/-- Cell 12 at j = 2567: u = 7331 + 2567*8192 = 21036195, B = 12116848402, arrivals 197/178. -/
theorem cell12_arrivals :
    iter 197 12116848402 = 1 ∧ iter 178 109051635617 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12116848402 ↔ P 109051635617 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12116848402 ≠ iter k 109051635617 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2567: u = 3235 + 2567*16384 = 42060963, B = 24227114770, arrivals 141/179. -/
theorem cell13_arrivals :
    iter 141 24227114770 = 1 ∧ iter 179 218044032929 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24227114770 ↔ P 218044032929 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 178, value 2. -/
theorem cell13_meet : iter 178 24227114770 = iter 178 218044032929 := by
  decide +kernel
/-- Cell 14 at j = 2567: u = 11427 + 2567*32768 = 84126883, B = 48457084690, arrivals 126/110. -/
theorem cell14_arrivals :
    iter 126 48457084690 = 1 ∧ iter 110 436113762209 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48457084690 ↔ P 436113762209 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 125, value 2. -/
theorem cell14_meet : iter 125 48457084690 = iter 125 436113762209 := by
  decide +kernel
/-- Cell 16 at j = 2567: u = 27811 + 2567*131072 = 336489635, B = 193818029842, arrivals 196/147. -/
theorem cell16_arrivals :
    iter 196 193818029842 = 1 ∧ iter 147 1744362268577 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 193818029842 ↔ P 1744362268577 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 193818029842 ≠ iter k 1744362268577 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2567: u = 224419 + 2567*262144 = 673148067, B = 387733286674, arrivals 129/221. -/
theorem cell17_arrivals :
    iter 129 387733286674 = 1 ∧ iter 221 3489599580065 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 387733286674 ↔ P 3489599580065 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 220, value 2. -/
theorem cell17_meet : iter 220 387733286674 = iter 220 3489599580065 := by
  decide +kernel
/-- Cell 18 at j = 2567: u = 93347 + 2567*524288 = 1345940643, B = 775261810450, arrivals 184/146. -/
theorem cell18_arrivals :
    iter 184 775261810450 = 1 ∧ iter 146 6977356294049 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 775261810450 ↔ P 6977356294049 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 183, value 2. -/
theorem cell18_meet : iter 183 775261810450 = iter 183 6977356294049 := by
  decide +kernel
/-- Cell 28 at j = 2567: u = 409824419 + 2567*452984832 = 1163221888163, B = 670015807581970, arrivals 208/235. -/
theorem cell28_arrivals :
    iter 208 670015807581970 = 1 ∧ iter 235 6030142268237729 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 670015807581970 ↔ P 6030142268237729 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 670015807581970 ≠ iter k 6030142268237729 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 2567: [0, 1, 2, 3, 7, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2957266 ≠ iter k 26615393 ∧
    iter k 5915026 ≠ iter k 53235233 ∧
    iter k 11832850 ≠ iter k 106495649 ∧
    iter k 23663890 ≠ iter k 212975009 ∧
    iter k 378539794 ≠ iter k 3406858145 ∧
    iter k 12116848402 ≠ iter k 109051635617 ∧
    iter k 193818029842 ≠ iter k 1744362268577 ∧
    iter k 670015807581970 ≠ iter k 6030142268237729 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell7_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2567
