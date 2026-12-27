set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2393.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2393, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2393 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2393.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2393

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










/-- Cell 0 at j = 2393: u = 0 + 2393*2 = 4786, B = 2756818, arrivals 196/77. -/
theorem cell0_arrivals :
    iter 196 2756818 = 1 ∧ iter 77 24811361 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2756818 ↔ P 24811361 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2756818 ≠ iter k 24811361 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2393: u = 1 + 2393*4 = 9573, B = 5514130, arrivals 67/113. -/
theorem cell1_arrivals :
    iter 67 5514130 = 1 ∧ iter 113 49627169 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5514130 ↔ P 49627169 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 2. -/
theorem cell1_meet : iter 112 5514130 = iter 112 49627169 := by
  decide +kernel
/-- Cell 2 at j = 2393: u = 7 + 2393*8 = 19151, B = 11031058, arrivals 152/179. -/
theorem cell2_arrivals :
    iter 152 11031058 = 1 ∧ iter 179 99279521 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11031058 ↔ P 99279521 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11031058 ≠ iter k 99279521 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2393: u = 11 + 2393*16 = 38299, B = 22060306, arrivals 180/115. -/
theorem cell3_arrivals :
    iter 180 22060306 = 1 ∧ iter 115 198542753 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22060306 ↔ P 198542753 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 22060306 ≠ iter k 198542753 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2393: u = 19 + 2393*32 = 76595, B = 44118802, arrivals 181/116. -/
theorem cell4_arrivals :
    iter 181 44118802 = 1 ∧ iter 116 397069217 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 44118802 ↔ P 397069217 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 44118802 ≠ iter k 397069217 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2393: u = 3 + 2393*64 = 153155, B = 88217362, arrivals 201/155. -/
theorem cell5_arrivals :
    iter 201 88217362 = 1 ∧ iter 155 793956257 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 88217362 ↔ P 793956257 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 200, value 2. -/
theorem cell5_meet : iter 200 88217362 = iter 200 793956257 := by
  decide +kernel
/-- Cell 6 at j = 2393: u = 99 + 2393*128 = 306403, B = 176488210, arrivals 137/202. -/
theorem cell6_arrivals :
    iter 137 176488210 = 1 ∧ iter 202 1588393889 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 176488210 ↔ P 1588393889 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 176488210 ≠ iter k 1588393889 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2393: u = 35 + 2393*256 = 612643, B = 352882450, arrivals 84/84. -/
theorem cell7_arrivals :
    iter 84 352882450 = 1 ∧ iter 84 3175942049 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 352882450 ↔ P 3175942049 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 52992137. -/
theorem cell7_meet : iter 17 352882450 = iter 17 3175942049 := by
  decide +kernel
/-- Cell 8 at j = 2393: u = 419 + 2393*512 = 1225635, B = 705965842, arrivals 147/120. -/
theorem cell8_arrivals :
    iter 147 705965842 = 1 ∧ iter 120 6353692577 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 705965842 ↔ P 6353692577 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 705965842 ≠ iter k 6353692577 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2393: u = 675 + 2393*1024 = 2451107, B = 1411837714, arrivals 86/159. -/
theorem cell9_arrivals :
    iter 86 1411837714 = 1 ∧ iter 159 12706539425 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1411837714 ↔ P 12706539425 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1411837714 ≠ iter k 12706539425 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2393: u = 163 + 2393*2048 = 4901027, B = 2822991634, arrivals 87/179. -/
theorem cell10_arrivals :
    iter 87 2822991634 = 1 ∧ iter 179 25406924705 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2822991634 ↔ P 25406924705 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 178, value 2. -/
theorem cell10_meet : iter 178 2822991634 = iter 178 25406924705 := by
  decide +kernel
/-- Cell 11 at j = 2393: u = 1187 + 2393*4096 = 9802915, B = 5646479122, arrivals 150/161. -/
theorem cell11_arrivals :
    iter 150 5646479122 = 1 ∧ iter 161 50818312097 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5646479122 ↔ P 50818312097 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5646479122 ≠ iter k 50818312097 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2393: u = 7331 + 2393*8192 = 19610787, B = 11295813394, arrivals 151/189. -/
theorem cell12_arrivals :
    iter 151 11295813394 = 1 ∧ iter 189 101662320545 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11295813394 ↔ P 101662320545 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 188, value 2. -/
theorem cell12_meet : iter 188 11295813394 = iter 188 101662320545 := by
  decide +kernel
/-- Cell 13 at j = 2393: u = 3235 + 2393*16384 = 39210147, B = 22585044754, arrivals 152/152. -/
theorem cell13_arrivals :
    iter 152 22585044754 = 1 ∧ iter 152 203265402785 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22585044754 ↔ P 203265402785 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 70, value 319040. -/
theorem cell13_meet : iter 70 22585044754 = iter 70 203265402785 := by
  decide +kernel
/-- Cell 14 at j = 2393: u = 11427 + 2393*32768 = 78425251, B = 45172944658, arrivals 153/229. -/
theorem cell14_arrivals :
    iter 153 45172944658 = 1 ∧ iter 229 406556501921 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45172944658 ↔ P 406556501921 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 228, value 2. -/
theorem cell14_meet : iter 228 45172944658 = iter 228 406556501921 := by
  decide +kernel
/-- Cell 16 at j = 2393: u = 27811 + 2393*131072 = 313683107, B = 180681469714, arrivals 128/147. -/
theorem cell16_arrivals :
    iter 128 180681469714 = 1 ∧ iter 147 1626133227425 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 180681469714 ↔ P 1626133227425 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 180681469714 ≠ iter k 1626133227425 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2393: u = 224419 + 2393*262144 = 627535011, B = 361460166418, arrivals 213/213. -/
theorem cell17_arrivals :
    iter 213 361460166418 = 1 ∧ iter 213 3253141497761 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 361460166418 ↔ P 3253141497761 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 207, value 20. -/
theorem cell17_meet : iter 207 361460166418 = iter 207 3253141497761 := by
  decide +kernel
/-- Cell 18 at j = 2393: u = 93347 + 2393*524288 = 1254714531, B = 722715569938, arrivals 157/279. -/
theorem cell18_arrivals :
    iter 157 722715569938 = 1 ∧ iter 279 6504440129441 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 722715569938 ↔ P 6504440129441 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 278, value 2. -/
theorem cell18_meet : iter 278 722715569938 = iter 278 6504440129441 := by
  decide +kernel
/-- Cell 28 at j = 2393: u = 409824419 + 2393*452984832 = 1084402527395, B = 624615855779602, arrivals 162/162. -/
theorem cell28_arrivals :
    iter 162 624615855779602 = 1 ∧ iter 162 5621542702016417 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 624615855779602 ↔ P 5621542702016417 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 36, value 130422338048. -/
theorem cell28_meet : iter 36 624615855779602 = iter 36 5621542702016417 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 2393: [0, 2, 3, 4, 6, 8, 9, 11, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2756818 ≠ iter k 24811361 ∧
    iter k 11031058 ≠ iter k 99279521 ∧
    iter k 22060306 ≠ iter k 198542753 ∧
    iter k 44118802 ≠ iter k 397069217 ∧
    iter k 176488210 ≠ iter k 1588393889 ∧
    iter k 705965842 ≠ iter k 6353692577 ∧
    iter k 1411837714 ≠ iter k 12706539425 ∧
    iter k 5646479122 ≠ iter k 50818312097 ∧
    iter k 180681469714 ≠ iter k 1626133227425 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell8_never_meet k, cell9_never_meet k, cell11_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ2393
