set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 735.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 735, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 735 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 735.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ735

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










/-- Cell 0 at j = 735: u = 0 + 735*2 = 1470, B = 846802, arrivals 58/161. -/
theorem cell0_arrivals :
    iter 58 846802 = 1 ∧ iter 161 7621217 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 846802 ↔ P 7621217 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 846802 ≠ iter k 7621217 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 735: u = 1 + 735*4 = 2941, B = 1694098, arrivals 105/78. -/
theorem cell1_arrivals :
    iter 105 1694098 = 1 ∧ iter 78 15246881 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1694098 ↔ P 15246881 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 1694098 ≠ iter k 15246881 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 735: u = 7 + 735*8 = 5887, B = 3390994, arrivals 90/90. -/
theorem cell2_arrivals :
    iter 90 3390994 = 1 ∧ iter 90 30518945 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3390994 ↔ P 30518945 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 54, value 479. -/
theorem cell2_meet : iter 54 3390994 = iter 54 30518945 := by
  decide +kernel
/-- Cell 3 at j = 735: u = 11 + 735*16 = 11771, B = 6780178, arrivals 118/107. -/
theorem cell3_arrivals :
    iter 118 6780178 = 1 ∧ iter 107 61021601 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6780178 ↔ P 61021601 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 6780178 ≠ iter k 61021601 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 735: u = 19 + 735*32 = 23539, B = 13558546, arrivals 108/62. -/
theorem cell4_arrivals :
    iter 108 13558546 = 1 ∧ iter 62 122026913 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13558546 ↔ P 122026913 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 107, value 2. -/
theorem cell4_meet : iter 107 13558546 = iter 107 122026913 := by
  decide +kernel
/-- Cell 5 at j = 735: u = 3 + 735*64 = 47043, B = 27096850, arrivals 185/185. -/
theorem cell5_arrivals :
    iter 185 27096850 = 1 ∧ iter 185 243871649 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27096850 ↔ P 243871649 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 29, value 2172647. -/
theorem cell5_meet : iter 29 27096850 = iter 29 243871649 := by
  decide +kernel
/-- Cell 6 at j = 735: u = 99 + 735*128 = 94179, B = 54247186, arrivals 148/148. -/
theorem cell6_arrivals :
    iter 148 54247186 = 1 ∧ iter 148 488224673 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54247186 ↔ P 488224673 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 24, value 1718354. -/
theorem cell6_meet : iter 24 54247186 = iter 24 488224673 := by
  decide +kernel
/-- Cell 7 at j = 735: u = 35 + 735*256 = 188195, B = 108400402, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 108400402 = 1 ∧ iter 122 975603617 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 108400402 ↔ P 975603617 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 24417632. -/
theorem cell7_meet : iter 18 108400402 = iter 18 975603617 := by
  decide +kernel
/-- Cell 8 at j = 735: u = 419 + 735*512 = 376739, B = 217001746, arrivals 112/112. -/
theorem cell8_arrivals :
    iter 112 217001746 = 1 ∧ iter 112 1953015713 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 217001746 ↔ P 1953015713 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 34, value 181244. -/
theorem cell8_meet : iter 34 217001746 = iter 34 1953015713 := by
  decide +kernel
/-- Cell 9 at j = 735: u = 675 + 735*1024 = 753315, B = 433909522, arrivals 113/67. -/
theorem cell9_arrivals :
    iter 113 433909522 = 1 ∧ iter 67 3905185697 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433909522 ↔ P 3905185697 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 112, value 2. -/
theorem cell9_meet : iter 112 433909522 = iter 112 3905185697 := by
  decide +kernel
/-- Cell 10 at j = 735: u = 163 + 735*2048 = 1505443, B = 867135250, arrivals 144/171. -/
theorem cell10_arrivals :
    iter 144 867135250 = 1 ∧ iter 171 7804217249 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 867135250 ↔ P 7804217249 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 867135250 ≠ iter k 7804217249 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 735: u = 1187 + 735*4096 = 3011747, B = 1734766354, arrivals 191/183. -/
theorem cell11_arrivals :
    iter 191 1734766354 = 1 ∧ iter 183 15612897185 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1734766354 ↔ P 15612897185 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 190, value 2. -/
theorem cell11_meet : iter 190 1734766354 = iter 190 15612897185 := by
  decide +kernel
/-- Cell 12 at j = 735: u = 7331 + 735*8192 = 6028451, B = 3472387858, arrivals 116/157. -/
theorem cell12_arrivals :
    iter 116 3472387858 = 1 ∧ iter 157 31251490721 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3472387858 ↔ P 31251490721 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 3472387858 ≠ iter k 31251490721 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 735: u = 3235 + 735*16384 = 12045475, B = 6938193682, arrivals 136/136. -/
theorem cell13_arrivals :
    iter 136 6938193682 = 1 ∧ iter 136 62443743137 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6938193682 ↔ P 62443743137 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 41, value 11001242. -/
theorem cell13_meet : iter 41 6938193682 = iter 41 62443743137 := by
  decide +kernel
/-- Cell 14 at j = 735: u = 11427 + 735*32768 = 24095907, B = 13879242514, arrivals 156/167. -/
theorem cell14_arrivals :
    iter 156 13879242514 = 1 ∧ iter 167 124913182625 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13879242514 ↔ P 124913182625 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 13879242514 ≠ iter k 124913182625 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 735: u = 27811 + 735*131072 = 96365731, B = 55506661138, arrivals 139/120. -/
theorem cell16_arrivals :
    iter 139 55506661138 = 1 ∧ iter 120 499559950241 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 55506661138 ↔ P 499559950241 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 55506661138 ≠ iter k 499559950241 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 735: u = 224419 + 735*262144 = 192900259, B = 111110549266, arrivals 162/162. -/
theorem cell17_arrivals :
    iter 162 111110549266 = 1 ∧ iter 162 999994943393 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 111110549266 ↔ P 999994943393 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 89, value 530327. -/
theorem cell17_meet : iter 89 111110549266 = iter 89 999994943393 := by
  decide +kernel
/-- Cell 18 at j = 735: u = 93347 + 735*524288 = 385445027, B = 222016335634, arrivals 160/160. -/
theorem cell18_arrivals :
    iter 160 222016335634 = 1 ∧ iter 160 1998147020705 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 222016335634 ↔ P 1998147020705 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 145, value 38. -/
theorem cell18_meet : iter 145 222016335634 = iter 145 1998147020705 := by
  decide +kernel
/-- Cell 28 at j = 735: u = 409824419 + 735*452984832 = 333353675939, B = 192011717340946, arrivals 146/146. -/
theorem cell28_arrivals :
    iter 146 192011717340946 = 1 ∧ iter 146 1728105456068513 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 192011717340946 ↔ P 1728105456068513 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 44, value 38056865654. -/
theorem cell28_meet : iter 44 192011717340946 = iter 44 1728105456068513 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 735: [0, 1, 3, 10, 12, 14, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 846802 ≠ iter k 7621217 ∧
    iter k 1694098 ≠ iter k 15246881 ∧
    iter k 6780178 ≠ iter k 61021601 ∧
    iter k 867135250 ≠ iter k 7804217249 ∧
    iter k 3472387858 ≠ iter k 31251490721 ∧
    iter k 13879242514 ≠ iter k 124913182625 ∧
    iter k 55506661138 ≠ iter k 499559950241 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell3_never_meet k, cell10_never_meet k, cell12_never_meet k, cell14_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ735
