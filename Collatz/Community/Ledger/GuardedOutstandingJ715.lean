set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 715.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 715, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 715 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 715.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ715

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










/-- Cell 0 at j = 715: u = 0 + 715*2 = 1430, B = 823762, arrivals 115/96. -/
theorem cell0_arrivals :
    iter 115 823762 = 1 ∧ iter 96 7413857 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 823762 ↔ P 7413857 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 823762 ≠ iter k 7413857 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 715: u = 1 + 715*4 = 2861, B = 1648018, arrivals 116/97. -/
theorem cell1_arrivals :
    iter 116 1648018 = 1 ∧ iter 97 14832161 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1648018 ↔ P 14832161 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1648018 ≠ iter k 14832161 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 715: u = 7 + 715*8 = 5727, B = 3298834, arrivals 125/155. -/
theorem cell2_arrivals :
    iter 125 3298834 = 1 ∧ iter 155 29689505 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3298834 ↔ P 29689505 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 154, value 2. -/
theorem cell2_meet : iter 154 3298834 = iter 154 29689505 := by
  decide +kernel
/-- Cell 3 at j = 715: u = 11 + 715*16 = 11451, B = 6595858, arrivals 137/145. -/
theorem cell3_arrivals :
    iter 137 6595858 = 1 ∧ iter 145 59362721 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6595858 ↔ P 59362721 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 144, value 2. -/
theorem cell3_meet : iter 144 6595858 = iter 144 59362721 := by
  decide +kernel
/-- Cell 4 at j = 715: u = 19 + 715*32 = 22899, B = 13189906, arrivals 119/146. -/
theorem cell4_arrivals :
    iter 119 13189906 = 1 ∧ iter 146 118709153 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13189906 ↔ P 118709153 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 13189906 ≠ iter k 118709153 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 715: u = 3 + 715*64 = 45763, B = 26359570, arrivals 147/131. -/
theorem cell5_arrivals :
    iter 147 26359570 = 1 ∧ iter 131 237236129 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26359570 ↔ P 237236129 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 146, value 2. -/
theorem cell5_meet : iter 146 26359570 = iter 146 237236129 := by
  decide +kernel
/-- Cell 6 at j = 715: u = 99 + 715*128 = 91619, B = 52772626, arrivals 140/140. -/
theorem cell6_arrivals :
    iter 140 52772626 = 1 ∧ iter 140 474953633 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52772626 ↔ P 474953633 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 52, value 9929. -/
theorem cell6_meet : iter 52 52772626 = iter 52 474953633 := by
  decide +kernel
/-- Cell 7 at j = 715: u = 35 + 715*256 = 183075, B = 105451282, arrivals 141/141. -/
theorem cell7_arrivals :
    iter 141 105451282 = 1 ∧ iter 141 949061537 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105451282 ↔ P 949061537 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 31, value 6341375. -/
theorem cell7_meet : iter 31 105451282 = iter 31 949061537 := by
  decide +kernel
/-- Cell 8 at j = 715: u = 419 + 715*512 = 366499, B = 211103506, arrivals 150/161. -/
theorem cell8_arrivals :
    iter 150 211103506 = 1 ∧ iter 161 1899931553 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211103506 ↔ P 1899931553 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 211103506 ≠ iter k 1899931553 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 715: u = 675 + 715*1024 = 732835, B = 422113042, arrivals 143/105. -/
theorem cell9_arrivals :
    iter 143 422113042 = 1 ∧ iter 105 3799017377 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 422113042 ↔ P 3799017377 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 142, value 2. -/
theorem cell9_meet : iter 142 422113042 = iter 142 3799017377 := by
  decide +kernel
/-- Cell 10 at j = 715: u = 163 + 715*2048 = 1464483, B = 843542290, arrivals 152/136. -/
theorem cell10_arrivals :
    iter 152 843542290 = 1 ∧ iter 136 7591880609 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 843542290 ↔ P 7591880609 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 151, value 2. -/
theorem cell10_meet : iter 151 843542290 = iter 151 7591880609 := by
  decide +kernel
/-- Cell 11 at j = 715: u = 1187 + 715*4096 = 2929827, B = 1687580434, arrivals 107/210. -/
theorem cell11_arrivals :
    iter 107 1687580434 = 1 ∧ iter 210 15188223905 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1687580434 ↔ P 15188223905 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1687580434 ≠ iter k 15188223905 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 715: u = 7331 + 715*8192 = 5864611, B = 3378016018, arrivals 122/154. -/
theorem cell12_arrivals :
    iter 122 3378016018 = 1 ∧ iter 154 30402144161 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3378016018 ↔ P 30402144161 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 153, value 2. -/
theorem cell12_meet : iter 153 3378016018 = iter 153 30402144161 := by
  decide +kernel
/-- Cell 13 at j = 715: u = 3235 + 715*16384 = 11717795, B = 6749450002, arrivals 93/123. -/
theorem cell13_arrivals :
    iter 93 6749450002 = 1 ∧ iter 123 60745050017 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6749450002 ↔ P 60745050017 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 122, value 2. -/
theorem cell13_meet : iter 122 6749450002 = iter 122 60745050017 := by
  decide +kernel
/-- Cell 14 at j = 715: u = 11427 + 715*32768 = 23440547, B = 13501755154, arrivals 110/213. -/
theorem cell14_arrivals :
    iter 110 13501755154 = 1 ∧ iter 213 121515796385 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13501755154 ↔ P 121515796385 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 13501755154 ≠ iter k 121515796385 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 715: u = 27811 + 715*131072 = 93744291, B = 53996711698, arrivals 96/96. -/
theorem cell16_arrivals :
    iter 96 53996711698 = 1 ∧ iter 96 485970405281 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53996711698 ↔ P 485970405281 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 42, value 4756529. -/
theorem cell16_meet : iter 42 53996711698 = iter 42 485970405281 := by
  decide +kernel
/-- Cell 17 at j = 715: u = 224419 + 715*262144 = 187657379, B = 108090650386, arrivals 170/197. -/
theorem cell17_arrivals :
    iter 170 108090650386 = 1 ∧ iter 197 972815853473 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108090650386 ↔ P 972815853473 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 108090650386 ≠ iter k 972815853473 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 715: u = 93347 + 715*524288 = 374959267, B = 215976537874, arrivals 141/236. -/
theorem cell18_arrivals :
    iter 141 215976537874 = 1 ∧ iter 236 1943788840865 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 215976537874 ↔ P 1943788840865 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 215976537874 ≠ iter k 1943788840865 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 715: u = 409824419 + 715*452984832 = 324293979299, B = 186793332076306, arrivals 184/184. -/
theorem cell28_arrivals :
    iter 184 186793332076306 = 1 ∧ iter 184 1681139988686753 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 186793332076306 ↔ P 1681139988686753 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 48, value 6941733338. -/
theorem cell28_meet : iter 48 186793332076306 = iter 48 1681139988686753 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 715: [0, 1, 4, 8, 11, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 823762 ≠ iter k 7413857 ∧
    iter k 1648018 ≠ iter k 14832161 ∧
    iter k 13189906 ≠ iter k 118709153 ∧
    iter k 211103506 ≠ iter k 1899931553 ∧
    iter k 1687580434 ≠ iter k 15188223905 ∧
    iter k 13501755154 ≠ iter k 121515796385 ∧
    iter k 108090650386 ≠ iter k 972815853473 ∧
    iter k 215976537874 ≠ iter k 1943788840865 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell4_never_meet k, cell8_never_meet k, cell11_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ715
