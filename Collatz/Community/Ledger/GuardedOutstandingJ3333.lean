set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3333.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3333, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3333 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3333.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3333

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










/-- Cell 0 at j = 3333: u = 0 + 3333*2 = 6666, B = 3839698, arrivals 52/133. -/
theorem cell0_arrivals :
    iter 52 3839698 = 1 ∧ iter 133 34557281 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3839698 ↔ P 34557281 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3839698 ≠ iter k 34557281 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3333: u = 1 + 3333*4 = 13333, B = 7679890, arrivals 69/85. -/
theorem cell1_arrivals :
    iter 69 7679890 = 1 ∧ iter 85 69119009 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7679890 ↔ P 69119009 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 84, value 2. -/
theorem cell1_meet : iter 84 7679890 = iter 84 69119009 := by
  decide +kernel
/-- Cell 2 at j = 3333: u = 7 + 3333*8 = 26671, B = 15362578, arrivals 86/181. -/
theorem cell2_arrivals :
    iter 86 15362578 = 1 ∧ iter 181 138263201 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15362578 ↔ P 138263201 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 15362578 ≠ iter k 138263201 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3333: u = 11 + 3333*16 = 53339, B = 30723346, arrivals 98/136. -/
theorem cell3_arrivals :
    iter 98 30723346 = 1 ∧ iter 136 276510113 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30723346 ↔ P 276510113 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 135, value 2. -/
theorem cell3_meet : iter 135 30723346 = iter 135 276510113 := by
  decide +kernel
/-- Cell 4 at j = 3333: u = 19 + 3333*32 = 106675, B = 61444882, arrivals 229/156. -/
theorem cell4_arrivals :
    iter 229 61444882 = 1 ∧ iter 156 553003937 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61444882 ↔ P 553003937 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 61444882 ≠ iter k 553003937 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3333: u = 3 + 3333*64 = 213315, B = 122869522, arrivals 230/89. -/
theorem cell5_arrivals :
    iter 230 122869522 = 1 ∧ iter 89 1105825697 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 122869522 ↔ P 1105825697 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 122869522 ≠ iter k 1105825697 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3333: u = 99 + 3333*128 = 426723, B = 245792530, arrivals 142/142. -/
theorem cell6_arrivals :
    iter 142 245792530 = 1 ∧ iter 142 2212132769 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245792530 ↔ P 2212132769 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 26, value 52554224. -/
theorem cell6_meet : iter 26 245792530 = iter 26 2212132769 := by
  decide +kernel
/-- Cell 7 at j = 3333: u = 35 + 3333*256 = 853283, B = 491491090, arrivals 167/167. -/
theorem cell7_arrivals :
    iter 167 491491090 = 1 ∧ iter 167 4423419809 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 491491090 ↔ P 4423419809 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 34, value 11083538. -/
theorem cell7_meet : iter 34 491491090 = iter 34 4423419809 := by
  decide +kernel
/-- Cell 8 at j = 3333: u = 419 + 3333*512 = 1706915, B = 983183122, arrivals 76/160. -/
theorem cell8_arrivals :
    iter 76 983183122 = 1 ∧ iter 160 8848648097 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 983183122 ↔ P 8848648097 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 159, value 2. -/
theorem cell8_meet : iter 159 983183122 = iter 159 8848648097 := by
  decide +kernel
/-- Cell 9 at j = 3333: u = 675 + 3333*1024 = 3413667, B = 1966272274, arrivals 77/188. -/
theorem cell9_arrivals :
    iter 77 1966272274 = 1 ∧ iter 188 17696450465 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1966272274 ↔ P 17696450465 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1966272274 ≠ iter k 17696450465 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3333: u = 163 + 3333*2048 = 6826147, B = 3931860754, arrivals 235/162. -/
theorem cell10_arrivals :
    iter 235 3931860754 = 1 ∧ iter 162 35386746785 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3931860754 ↔ P 35386746785 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3931860754 ≠ iter k 35386746785 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3333: u = 1187 + 3333*4096 = 13653155, B = 7864217362, arrivals 236/236. -/
theorem cell11_arrivals :
    iter 236 7864217362 = 1 ∧ iter 236 70777956257 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7864217362 ↔ P 70777956257 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 170, value 47. -/
theorem cell11_meet : iter 170 7864217362 = iter 170 70777956257 := by
  decide +kernel
/-- Cell 12 at j = 3333: u = 7331 + 3333*8192 = 27311267, B = 15731289874, arrivals 148/191. -/
theorem cell12_arrivals :
    iter 148 15731289874 = 1 ∧ iter 191 141581608865 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15731289874 ↔ P 141581608865 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 15731289874 ≠ iter k 141581608865 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3333: u = 3235 + 3333*16384 = 54611107, B = 31455997714, arrivals 97/238. -/
theorem cell13_arrivals :
    iter 97 31455997714 = 1 ∧ iter 238 283103979425 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31455997714 ↔ P 283103979425 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 31455997714 ≠ iter k 283103979425 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3333: u = 11427 + 3333*32768 = 109227171, B = 62914850578, arrivals 342/147. -/
theorem cell14_arrivals :
    iter 342 62914850578 = 1 ∧ iter 147 566233655201 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62914850578 ↔ P 566233655201 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 62914850578 ≠ iter k 566233655201 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3333: u = 27811 + 3333*131072 = 436890787, B = 251649093394, arrivals 241/241. -/
theorem cell16_arrivals :
    iter 241 251649093394 = 1 ∧ iter 241 2264841840545 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251649093394 ↔ P 2264841840545 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 235, value 20. -/
theorem cell16_meet : iter 235 251649093394 = iter 235 2264841840545 := by
  decide +kernel
/-- Cell 17 at j = 3333: u = 224419 + 3333*262144 = 873950371, B = 503395413778, arrivals 112/112. -/
theorem cell17_arrivals :
    iter 112 503395413778 = 1 ∧ iter 112 4530558724001 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503395413778 ↔ P 4530558724001 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 51, value 21045941. -/
theorem cell17_meet : iter 51 503395413778 = iter 51 4530558724001 := by
  decide +kernel
/-- Cell 18 at j = 3333: u = 93347 + 3333*524288 = 1747545251, B = 1006586064658, arrivals 243/205. -/
theorem cell18_arrivals :
    iter 243 1006586064658 = 1 ∧ iter 205 9059274581921 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1006586064658 ↔ P 9059274581921 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 242, value 2. -/
theorem cell18_meet : iter 242 1006586064658 = iter 242 9059274581921 := by
  decide +kernel
/-- Cell 28 at j = 3333: u = 409824419 + 3333*452984832 = 1510208269475, B = 869879963217682, arrivals 159/159. -/
theorem cell28_arrivals :
    iter 159 869879963217682 = 1 ∧ iter 159 7828919668959137 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 869879963217682 ↔ P 7828919668959137 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 141, value 1073. -/
theorem cell28_meet : iter 141 869879963217682 = iter 141 7828919668959137 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3333: [0, 2, 4, 5, 9, 10, 12, 13, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3839698 ≠ iter k 34557281 ∧
    iter k 15362578 ≠ iter k 138263201 ∧
    iter k 61444882 ≠ iter k 553003937 ∧
    iter k 122869522 ≠ iter k 1105825697 ∧
    iter k 1966272274 ≠ iter k 17696450465 ∧
    iter k 3931860754 ≠ iter k 35386746785 ∧
    iter k 15731289874 ≠ iter k 141581608865 ∧
    iter k 31455997714 ≠ iter k 283103979425 ∧
    iter k 62914850578 ≠ iter k 566233655201 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell5_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3333
