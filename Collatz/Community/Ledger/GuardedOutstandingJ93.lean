set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 93.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 93, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 93 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 93.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ93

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










/-- Cell 0 at j = 93: u = 0 + 93*2 = 186, B = 107218, arrivals 82/104. -/
theorem cell0_arrivals :
    iter 82 107218 = 1 ∧ iter 104 964961 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 107218 ↔ P 964961 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 103, value 2. -/
theorem cell0_meet : iter 103 107218 = iter 103 964961 := by
  decide +kernel
/-- Cell 1 at j = 93: u = 1 + 93*4 = 373, B = 214930, arrivals 140/186. -/
theorem cell1_arrivals :
    iter 140 214930 = 1 ∧ iter 186 1934369 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 214930 ↔ P 1934369 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 185, value 2. -/
theorem cell1_meet : iter 185 214930 = iter 185 1934369 := by
  decide +kernel
/-- Cell 2 at j = 93: u = 7 + 93*8 = 751, B = 432658, arrivals 49/122. -/
theorem cell2_arrivals :
    iter 49 432658 = 1 ∧ iter 122 3893921 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 432658 ↔ P 3893921 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 432658 ≠ iter k 3893921 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 93: u = 11 + 93*16 = 1499, B = 863506, arrivals 69/66. -/
theorem cell3_arrivals :
    iter 69 863506 = 1 ∧ iter 66 7771553 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 863506 ↔ P 7771553 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 863506 ≠ iter k 7771553 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 93: u = 19 + 93*32 = 2995, B = 1725202, arrivals 124/86. -/
theorem cell4_arrivals :
    iter 124 1725202 = 1 ∧ iter 86 15526817 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1725202 ↔ P 15526817 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 123, value 2. -/
theorem cell4_meet : iter 123 1725202 = iter 123 15526817 := by
  decide +kernel
/-- Cell 5 at j = 93: u = 3 + 93*64 = 5955, B = 3430162, arrivals 144/55. -/
theorem cell5_arrivals :
    iter 144 3430162 = 1 ∧ iter 55 30871457 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3430162 ↔ P 30871457 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 3430162 ≠ iter k 30871457 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 93: u = 99 + 93*128 = 12003, B = 6913810, arrivals 72/72. -/
theorem cell6_arrivals :
    iter 72 6913810 = 1 ∧ iter 72 62224289 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6913810 ↔ P 62224289 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 33, value 103943. -/
theorem cell6_meet : iter 33 6913810 = iter 33 62224289 := by
  decide +kernel
/-- Cell 7 at j = 93: u = 35 + 93*256 = 23843, B = 13733650, arrivals 146/89. -/
theorem cell7_arrivals :
    iter 146 13733650 = 1 ∧ iter 89 123602849 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13733650 ↔ P 123602849 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 13733650 ≠ iter k 123602849 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 93: u = 419 + 93*512 = 48035, B = 27668242, arrivals 147/128. -/
theorem cell8_arrivals :
    iter 147 27668242 = 1 ∧ iter 128 249014177 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27668242 ↔ P 249014177 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 27668242 ≠ iter k 249014177 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 93: u = 675 + 93*1024 = 95907, B = 55242514, arrivals 148/124. -/
theorem cell9_arrivals :
    iter 148 55242514 = 1 ∧ iter 124 497182625 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55242514 ↔ P 497182625 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 147, value 2. -/
theorem cell9_meet : iter 147 55242514 = iter 147 497182625 := by
  decide +kernel
/-- Cell 10 at j = 93: u = 163 + 93*2048 = 190627, B = 109801234, arrivals 84/130. -/
theorem cell10_arrivals :
    iter 84 109801234 = 1 ∧ iter 130 988211105 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 109801234 ↔ P 988211105 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 129, value 2. -/
theorem cell10_meet : iter 129 109801234 = iter 129 988211105 := by
  decide +kernel
/-- Cell 11 at j = 93: u = 1187 + 93*4096 = 382115, B = 220098322, arrivals 131/131. -/
theorem cell11_arrivals :
    iter 131 220098322 = 1 ∧ iter 131 1980884897 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 220098322 ↔ P 1980884897 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 116, value 38. -/
theorem cell11_meet : iter 116 220098322 = iter 116 1980884897 := by
  decide +kernel
/-- Cell 12 at j = 93: u = 7331 + 93*8192 = 769187, B = 443051794, arrivals 124/143. -/
theorem cell12_arrivals :
    iter 124 443051794 = 1 ∧ iter 143 3987466145 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 443051794 ↔ P 3987466145 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 443051794 ≠ iter k 3987466145 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 93: u = 3235 + 93*16384 = 1526947, B = 879521554, arrivals 152/133. -/
theorem cell13_arrivals :
    iter 152 879521554 = 1 ∧ iter 133 7915693985 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 879521554 ↔ P 7915693985 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 879521554 ≠ iter k 7915693985 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 93: u = 11427 + 93*32768 = 3058851, B = 1761898258, arrivals 134/99. -/
theorem cell14_arrivals :
    iter 134 1761898258 = 1 ∧ iter 99 15857084321 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1761898258 ↔ P 15857084321 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 1761898258 ≠ iter k 15857084321 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 93: u = 27811 + 93*131072 = 12217507, B = 7037284114, arrivals 174/174. -/
theorem cell16_arrivals :
    iter 174 7037284114 = 1 ∧ iter 174 63335557025 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7037284114 ↔ P 63335557025 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 43, value 929864. -/
theorem cell16_meet : iter 43 7037284114 = iter 43 63335557025 := by
  decide +kernel
/-- Cell 17 at j = 93: u = 224419 + 93*262144 = 24603811, B = 14171795218, arrivals 148/164. -/
theorem cell17_arrivals :
    iter 148 14171795218 = 1 ∧ iter 164 127546156961 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14171795218 ↔ P 127546156961 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 163, value 2. -/
theorem cell17_meet : iter 163 14171795218 = iter 163 127546156961 := by
  decide +kernel
/-- Cell 18 at j = 93: u = 93347 + 93*524288 = 48852131, B = 28138827538, arrivals 92/168. -/
theorem cell18_arrivals :
    iter 92 28138827538 = 1 ∧ iter 168 253249447841 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28138827538 ↔ P 253249447841 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 167, value 2. -/
theorem cell18_meet : iter 167 28138827538 = iter 167 253249447841 := by
  decide +kernel
/-- Cell 28 at j = 93: u = 409824419 + 93*452984832 = 42537413795, B = 24501550346002, arrivals 138/265. -/
theorem cell28_arrivals :
    iter 138 24501550346002 = 1 ∧ iter 265 220513953114017 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24501550346002 ↔ P 220513953114017 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 24501550346002 ≠ iter k 220513953114017 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 93: [2, 3, 5, 7, 8, 12, 13, 14, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 432658 ≠ iter k 3893921 ∧
    iter k 863506 ≠ iter k 7771553 ∧
    iter k 3430162 ≠ iter k 30871457 ∧
    iter k 13733650 ≠ iter k 123602849 ∧
    iter k 27668242 ≠ iter k 249014177 ∧
    iter k 443051794 ≠ iter k 3987466145 ∧
    iter k 879521554 ≠ iter k 7915693985 ∧
    iter k 1761898258 ≠ iter k 15857084321 ∧
    iter k 24501550346002 ≠ iter k 220513953114017 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell7_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ93
