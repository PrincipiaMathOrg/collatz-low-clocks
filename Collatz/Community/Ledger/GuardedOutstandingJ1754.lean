set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1754.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1754, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1754 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1754.  For the 12 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1754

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










/-- Cell 0 at j = 1754: u = 0 + 1754*2 = 3508, B = 2020690, arrivals 140/91. -/
theorem cell0_arrivals :
    iter 140 2020690 = 1 ∧ iter 91 18186209 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2020690 ↔ P 18186209 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2020690 ≠ iter k 18186209 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 1754: u = 1 + 1754*4 = 7017, B = 4041874, arrivals 149/84. -/
theorem cell1_arrivals :
    iter 149 4041874 = 1 ∧ iter 84 36376865 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4041874 ↔ P 36376865 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 4041874 ≠ iter k 36376865 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 1754: u = 7 + 1754*8 = 14039, B = 8086546, arrivals 131/188. -/
theorem cell2_arrivals :
    iter 131 8086546 = 1 ∧ iter 188 72778913 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8086546 ↔ P 72778913 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 8086546 ≠ iter k 72778913 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 1754: u = 11 + 1754*16 = 28075, B = 16171282, arrivals 170/151. -/
theorem cell3_arrivals :
    iter 170 16171282 = 1 ∧ iter 151 145541537 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16171282 ↔ P 145541537 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 16171282 ≠ iter k 145541537 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 1754: u = 19 + 1754*32 = 56147, B = 32340754, arrivals 87/152. -/
theorem cell4_arrivals :
    iter 87 32340754 = 1 ∧ iter 152 291066785 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32340754 ↔ P 291066785 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 32340754 ≠ iter k 291066785 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1754: u = 3 + 1754*64 = 112259, B = 64661266, arrivals 69/172. -/
theorem cell5_arrivals :
    iter 69 64661266 = 1 ∧ iter 172 581951393 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64661266 ↔ P 581951393 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 64661266 ≠ iter k 581951393 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1754: u = 99 + 1754*128 = 224611, B = 129376018, arrivals 89/192. -/
theorem cell6_arrivals :
    iter 89 129376018 = 1 ∧ iter 192 1164384161 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129376018 ↔ P 1164384161 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 129376018 ≠ iter k 1164384161 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 1754: u = 35 + 1754*256 = 449059, B = 258658066, arrivals 128/193. -/
theorem cell7_arrivals :
    iter 128 258658066 = 1 ∧ iter 193 2327922593 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258658066 ↔ P 2327922593 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 258658066 ≠ iter k 2327922593 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 1754: u = 419 + 1754*512 = 898467, B = 517517074, arrivals 194/156. -/
theorem cell8_arrivals :
    iter 194 517517074 = 1 ∧ iter 156 4657653665 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517517074 ↔ P 4657653665 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 193, value 2. -/
theorem cell8_meet : iter 193 517517074 = iter 193 4657653665 := by
  decide +kernel
/-- Cell 9 at j = 1754: u = 675 + 1754*1024 = 1796771, B = 1034940178, arrivals 260/195. -/
theorem cell9_arrivals :
    iter 260 1034940178 = 1 ∧ iter 195 9314461601 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1034940178 ↔ P 9314461601 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1034940178 ≠ iter k 9314461601 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 1754: u = 163 + 1754*2048 = 3592355, B = 2069196562, arrivals 131/237. -/
theorem cell10_arrivals :
    iter 131 2069196562 = 1 ∧ iter 237 18622769057 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2069196562 ↔ P 18622769057 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 236, value 2. -/
theorem cell10_meet : iter 236 2069196562 = iter 236 18622769057 := by
  decide +kernel
/-- Cell 11 at j = 1754: u = 1187 + 1754*4096 = 7185571, B = 4138888978, arrivals 105/105. -/
theorem cell11_arrivals :
    iter 105 4138888978 = 1 ∧ iter 105 37250000801 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4138888978 ↔ P 37250000801 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 59, value 164252. -/
theorem cell11_meet : iter 59 4138888978 = iter 59 37250000801 := by
  decide +kernel
/-- Cell 12 at j = 1754: u = 7331 + 1754*8192 = 14376099, B = 8280633106, arrivals 141/152. -/
theorem cell12_arrivals :
    iter 141 8280633106 = 1 ∧ iter 152 74525697953 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8280633106 ↔ P 74525697953 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 8280633106 ≠ iter k 74525697953 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 1754: u = 3235 + 1754*16384 = 28740771, B = 16554684178, arrivals 218/104. -/
theorem cell13_arrivals :
    iter 218 16554684178 = 1 ∧ iter 104 148992157601 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16554684178 ↔ P 148992157601 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 217, value 2. -/
theorem cell13_meet : iter 217 16554684178 = iter 217 148992157601 := by
  decide +kernel
/-- Cell 14 at j = 1754: u = 11427 + 1754*32768 = 57486499, B = 33112223506, arrivals 105/105. -/
theorem cell14_arrivals :
    iter 105 33112223506 = 1 ∧ iter 105 298010011553 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33112223506 ↔ P 298010011553 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 42, value 26251472. -/
theorem cell14_meet : iter 42 33112223506 = iter 42 298010011553 := by
  decide +kernel
/-- Cell 16 at j = 1754: u = 27811 + 1754*131072 = 229928099, B = 132438585106, arrivals 221/202. -/
theorem cell16_arrivals :
    iter 221 132438585106 = 1 ∧ iter 202 1191947265953 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 132438585106 ↔ P 1191947265953 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 132438585106 ≠ iter k 1191947265953 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 1754: u = 224419 + 1754*262144 = 460024995, B = 264974397202, arrivals 176/222. -/
theorem cell17_arrivals :
    iter 176 264974397202 = 1 ∧ iter 222 2384769574817 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264974397202 ↔ P 2384769574817 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 221, value 2. -/
theorem cell17_meet : iter 221 264974397202 = iter 221 2384769574817 := by
  decide +kernel
/-- Cell 18 at j = 1754: u = 93347 + 1754*524288 = 919694499, B = 529744031506, arrivals 109/231. -/
theorem cell18_arrivals :
    iter 109 529744031506 = 1 ∧ iter 231 4767696283553 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529744031506 ↔ P 4767696283553 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 230, value 2. -/
theorem cell18_meet : iter 230 529744031506 = iter 230 4767696283553 := by
  decide +kernel
/-- Cell 28 at j = 1754: u = 409824419 + 1754*452984832 = 794945219747, B = 457888446574354, arrivals 236/301. -/
theorem cell28_arrivals :
    iter 236 457888446574354 = 1 ∧ iter 301 4120996019169185 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 457888446574354 ↔ P 4120996019169185 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 457888446574354 ≠ iter k 4120996019169185 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 12 opposite-parity cells at j = 1754: [0, 1, 2, 3, 4, 5, 6, 7, 9, 12, 16, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2020690 ≠ iter k 18186209 ∧
    iter k 4041874 ≠ iter k 36376865 ∧
    iter k 8086546 ≠ iter k 72778913 ∧
    iter k 16171282 ≠ iter k 145541537 ∧
    iter k 32340754 ≠ iter k 291066785 ∧
    iter k 64661266 ≠ iter k 581951393 ∧
    iter k 129376018 ≠ iter k 1164384161 ∧
    iter k 258658066 ≠ iter k 2327922593 ∧
    iter k 1034940178 ≠ iter k 9314461601 ∧
    iter k 8280633106 ≠ iter k 74525697953 ∧
    iter k 132438585106 ≠ iter k 1191947265953 ∧
    iter k 457888446574354 ≠ iter k 4120996019169185 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell12_never_meet k, cell16_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ1754
