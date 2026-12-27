set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 786.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 786, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 786 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 786.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ786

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










/-- Cell 0 at j = 786: u = 0 + 786*2 = 1572, B = 905554, arrivals 188/77. -/
theorem cell0_arrivals :
    iter 188 905554 = 1 ∧ iter 77 8149985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 905554 ↔ P 8149985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 905554 ≠ iter k 8149985 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 786: u = 1 + 786*4 = 3145, B = 1811602, arrivals 151/151. -/
theorem cell1_arrivals :
    iter 151 1811602 = 1 ∧ iter 151 16304417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1811602 ↔ P 16304417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 33, value 27236. -/
theorem cell1_meet : iter 33 1811602 = iter 33 16304417 := by
  decide +kernel
/-- Cell 2 at j = 786: u = 7 + 786*8 = 6295, B = 3626002, arrivals 76/98. -/
theorem cell2_arrivals :
    iter 76 3626002 = 1 ∧ iter 98 32634017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3626002 ↔ P 32634017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 97, value 2. -/
theorem cell2_meet : iter 97 3626002 = iter 97 32634017 := by
  decide +kernel
/-- Cell 3 at j = 786: u = 11 + 786*16 = 12587, B = 7250194, arrivals 134/134. -/
theorem cell3_arrivals :
    iter 134 7250194 = 1 ∧ iter 134 65251745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7250194 ↔ P 65251745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 47, value 1178516. -/
theorem cell3_meet : iter 47 7250194 = iter 47 65251745 := by
  decide +kernel
/-- Cell 4 at j = 786: u = 19 + 786*32 = 25171, B = 14498578, arrivals 173/135. -/
theorem cell4_arrivals :
    iter 173 14498578 = 1 ∧ iter 135 130487201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14498578 ↔ P 130487201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 172, value 2. -/
theorem cell4_meet : iter 172 14498578 = iter 172 130487201 := by
  decide +kernel
/-- Cell 5 at j = 786: u = 3 + 786*64 = 50307, B = 28976914, arrivals 82/98. -/
theorem cell5_arrivals :
    iter 82 28976914 = 1 ∧ iter 98 260792225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 28976914 ↔ P 260792225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 97, value 2. -/
theorem cell5_meet : iter 97 28976914 = iter 97 260792225 := by
  decide +kernel
/-- Cell 6 at j = 786: u = 99 + 786*128 = 100707, B = 58007314, arrivals 102/137. -/
theorem cell6_arrivals :
    iter 102 58007314 = 1 ∧ iter 137 522065825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 58007314 ↔ P 522065825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 58007314 ≠ iter k 522065825 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 786: u = 35 + 786*256 = 201251, B = 115920658, arrivals 149/100. -/
theorem cell7_arrivals :
    iter 149 115920658 = 1 ∧ iter 100 1043285921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 115920658 ↔ P 1043285921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 115920658 ≠ iter k 1043285921 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 786: u = 419 + 786*512 = 402851, B = 232042258, arrivals 101/101. -/
theorem cell8_arrivals :
    iter 101 232042258 = 1 ∧ iter 101 2088380321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 232042258 ↔ P 2088380321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 39201347. -/
theorem cell8_meet : iter 20 232042258 = iter 20 2088380321 := by
  decide +kernel
/-- Cell 9 at j = 786: u = 675 + 786*1024 = 805539, B = 463990546, arrivals 140/102. -/
theorem cell9_arrivals :
    iter 140 463990546 = 1 ∧ iter 102 4175914913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 463990546 ↔ P 4175914913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 139, value 2. -/
theorem cell9_meet : iter 139 463990546 = iter 139 4175914913 := by
  decide +kernel
/-- Cell 10 at j = 786: u = 163 + 786*2048 = 1609891, B = 927297298, arrivals 87/106. -/
theorem cell10_arrivals :
    iter 87 927297298 = 1 ∧ iter 106 8345675681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 927297298 ↔ P 8345675681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 927297298 ≠ iter k 8345675681 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 786: u = 1187 + 786*4096 = 3220643, B = 1855090450, arrivals 142/199. -/
theorem cell11_arrivals :
    iter 142 1855090450 = 1 ∧ iter 199 16695814049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1855090450 ↔ P 16695814049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1855090450 ≠ iter k 16695814049 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 786: u = 7331 + 786*8192 = 6446243, B = 3713036050, arrivals 105/238. -/
theorem cell12_arrivals :
    iter 105 3713036050 = 1 ∧ iter 238 33417324449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3713036050 ↔ P 33417324449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3713036050 ≠ iter k 33417324449 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 786: u = 3235 + 786*16384 = 12881059, B = 7419490066, arrivals 182/98. -/
theorem cell13_arrivals :
    iter 182 7419490066 = 1 ∧ iter 98 66775410593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7419490066 ↔ P 66775410593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 181, value 2. -/
theorem cell13_meet : iter 181 7419490066 = iter 181 66775410593 := by
  decide +kernel
/-- Cell 14 at j = 786: u = 11427 + 786*32768 = 25767075, B = 14841835282, arrivals 137/172. -/
theorem cell14_arrivals :
    iter 137 14841835282 = 1 ∧ iter 172 133576517537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14841835282 ↔ P 133576517537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 14841835282 ≠ iter k 133576517537 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 786: u = 27811 + 786*131072 = 103050403, B = 59357032210, arrivals 212/166. -/
theorem cell16_arrivals :
    iter 212 59357032210 = 1 ∧ iter 166 534213289889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59357032210 ↔ P 534213289889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 211, value 2. -/
theorem cell16_meet : iter 211 59357032210 = iter 211 534213289889 := by
  decide +kernel
/-- Cell 17 at j = 786: u = 224419 + 786*262144 = 206269603, B = 118811291410, arrivals 110/113. -/
theorem cell17_arrivals :
    iter 110 118811291410 = 1 ∧ iter 113 1069301622689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 118811291410 ↔ P 1069301622689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 118811291410 ≠ iter k 1069301622689 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 786: u = 93347 + 786*524288 = 412183715, B = 237417819922, arrivals 114/225. -/
theorem cell18_arrivals :
    iter 114 237417819922 = 1 ∧ iter 225 2136760379297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 237417819922 ↔ P 2136760379297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 237417819922 ≠ iter k 2136760379297 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 786: u = 409824419 + 786*452984832 = 356455902371, B = 205318599765778, arrivals 249/249. -/
theorem cell28_arrivals :
    iter 249 205318599765778 = 1 ∧ iter 249 1847867397892001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 205318599765778 ↔ P 1847867397892001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 40, value 24115140551. -/
theorem cell28_meet : iter 40 205318599765778 = iter 40 1847867397892001 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 786: [0, 6, 7, 10, 11, 12, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 905554 ≠ iter k 8149985 ∧
    iter k 58007314 ≠ iter k 522065825 ∧
    iter k 115920658 ≠ iter k 1043285921 ∧
    iter k 927297298 ≠ iter k 8345675681 ∧
    iter k 1855090450 ≠ iter k 16695814049 ∧
    iter k 3713036050 ≠ iter k 33417324449 ∧
    iter k 14841835282 ≠ iter k 133576517537 ∧
    iter k 118811291410 ≠ iter k 1069301622689 ∧
    iter k 237417819922 ≠ iter k 2136760379297 :=
  ⟨cell0_never_meet k, cell6_never_meet k, cell7_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ786
