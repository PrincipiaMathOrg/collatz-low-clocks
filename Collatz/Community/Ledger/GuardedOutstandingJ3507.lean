set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3507.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3507, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3507 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3507.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3507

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










/-- Cell 0 at j = 3507: u = 0 + 3507*2 = 7014, B = 4040146, arrivals 92/92. -/
theorem cell0_arrivals :
    iter 92 4040146 = 1 ∧ iter 92 36361313 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4040146 ↔ P 36361313 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 45, value 10811. -/
theorem cell0_meet : iter 45 4040146 = iter 45 36361313 := by
  decide +kernel
/-- Cell 1 at j = 3507: u = 1 + 3507*4 = 14029, B = 8080786, arrivals 123/93. -/
theorem cell1_arrivals :
    iter 123 8080786 = 1 ∧ iter 93 72727073 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8080786 ↔ P 72727073 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 8080786 = iter 122 72727073 := by
  decide +kernel
/-- Cell 2 at j = 3507: u = 7 + 3507*8 = 28063, B = 16164370, arrivals 189/189. -/
theorem cell2_arrivals :
    iter 189 16164370 = 1 ∧ iter 189 145479329 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16164370 ↔ P 145479329 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 107, value 470. -/
theorem cell2_meet : iter 107 16164370 = iter 107 145479329 := by
  decide +kernel
/-- Cell 3 at j = 3507: u = 11 + 3507*16 = 56123, B = 32326930, arrivals 98/147. -/
theorem cell3_arrivals :
    iter 98 32326930 = 1 ∧ iter 147 290942369 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32326930 ↔ P 290942369 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32326930 ≠ iter k 290942369 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3507: u = 19 + 3507*32 = 112243, B = 64652050, arrivals 148/172. -/
theorem cell4_arrivals :
    iter 148 64652050 = 1 ∧ iter 172 581868449 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64652050 ↔ P 581868449 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 171, value 2. -/
theorem cell4_meet : iter 171 64652050 = iter 171 581868449 := by
  decide +kernel
/-- Cell 5 at j = 3507: u = 3 + 3507*64 = 224451, B = 129283858, arrivals 100/173. -/
theorem cell5_arrivals :
    iter 100 129283858 = 1 ∧ iter 173 1163554721 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 129283858 ↔ P 1163554721 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 129283858 ≠ iter k 1163554721 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3507: u = 99 + 3507*128 = 448995, B = 258621202, arrivals 193/174. -/
theorem cell6_arrivals :
    iter 193 258621202 = 1 ∧ iter 174 2327590817 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258621202 ↔ P 2327590817 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 258621202 ≠ iter k 2327590817 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3507: u = 35 + 3507*256 = 897827, B = 517148434, arrivals 175/175. -/
theorem cell7_arrivals :
    iter 175 517148434 = 1 ∧ iter 175 4654335905 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 517148434 ↔ P 4654335905 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 19, value 174734678. -/
theorem cell7_meet : iter 19 517148434 = iter 19 4654335905 := by
  decide +kernel
/-- Cell 8 at j = 3507: u = 419 + 3507*512 = 1796003, B = 1034497810, arrivals 130/195. -/
theorem cell8_arrivals :
    iter 130 1034497810 = 1 ∧ iter 195 9310480289 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1034497810 ↔ P 9310480289 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1034497810 ≠ iter k 9310480289 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3507: u = 675 + 3507*1024 = 3591843, B = 2068901650, arrivals 112/158. -/
theorem cell9_arrivals :
    iter 112 2068901650 = 1 ∧ iter 158 18620114849 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2068901650 ↔ P 18620114849 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 157, value 2. -/
theorem cell9_meet : iter 157 2068901650 = iter 157 18620114849 := by
  decide +kernel
/-- Cell 10 at j = 3507: u = 163 + 3507*2048 = 7182499, B = 4137119506, arrivals 159/197. -/
theorem cell10_arrivals :
    iter 159 4137119506 = 1 ∧ iter 197 37234075553 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4137119506 ↔ P 37234075553 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 196, value 2. -/
theorem cell10_meet : iter 196 4137119506 = iter 196 37234075553 := by
  decide +kernel
/-- Cell 11 at j = 3507: u = 1187 + 3507*4096 = 14365859, B = 8274734866, arrivals 179/179. -/
theorem cell11_arrivals :
    iter 179 8274734866 = 1 ∧ iter 179 74472613793 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8274734866 ↔ P 74472613793 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 113, value 47. -/
theorem cell11_meet : iter 113 8274734866 = iter 113 74472613793 := by
  decide +kernel
/-- Cell 12 at j = 3507: u = 7331 + 3507*8192 = 28736675, B = 16552324882, arrivals 199/199. -/
theorem cell12_arrivals :
    iter 199 16552324882 = 1 ∧ iter 199 148970923937 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16552324882 ↔ P 148970923937 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 117, value 470. -/
theorem cell12_meet : iter 117 16552324882 = iter 117 148970923937 := by
  decide +kernel
/-- Cell 13 at j = 3507: u = 3235 + 3507*16384 = 57461923, B = 33098067730, arrivals 192/157. -/
theorem cell13_arrivals :
    iter 192 33098067730 = 1 ∧ iter 157 297882609569 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33098067730 ↔ P 297882609569 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 33098067730 ≠ iter k 297882609569 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3507: u = 11427 + 3507*32768 = 114928803, B = 66198990610, arrivals 109/220. -/
theorem cell14_arrivals :
    iter 109 66198990610 = 1 ∧ iter 220 595790915489 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 66198990610 ↔ P 595790915489 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 66198990610 ≠ iter k 595790915489 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3507: u = 27811 + 3507*131072 = 459697315, B = 264785653522, arrivals 195/195. -/
theorem cell16_arrivals :
    iter 195 264785653522 = 1 ∧ iter 195 2383070881697 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 264785653522 ↔ P 2383070881697 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 3980759357. -/
theorem cell16_meet : iter 33 264785653522 = iter 33 2383070881697 := by
  decide +kernel
/-- Cell 17 at j = 3507: u = 224419 + 3507*262144 = 919563427, B = 529668534034, arrivals 139/204. -/
theorem cell17_arrivals :
    iter 139 529668534034 = 1 ∧ iter 204 4767016806305 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 529668534034 ↔ P 4767016806305 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 529668534034 ≠ iter k 4767016806305 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3507: u = 93347 + 3507*524288 = 1838771363, B = 1059132305170, arrivals 148/162. -/
theorem cell18_arrivals :
    iter 148 1059132305170 = 1 ∧ iter 162 9532190746529 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1059132305170 ↔ P 9532190746529 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 161, value 2. -/
theorem cell18_meet : iter 161 1059132305170 = iter 161 9532190746529 := by
  decide +kernel
/-- Cell 28 at j = 3507: u = 409824419 + 3507*452984832 = 1589027630243, B = 915279915020050, arrivals 340/367. -/
theorem cell28_arrivals :
    iter 340 915279915020050 = 1 ∧ iter 367 8237519235180449 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 915279915020050 ↔ P 8237519235180449 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 915279915020050 ≠ iter k 8237519235180449 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 8 opposite-parity cells at j = 3507: [3, 5, 6, 8, 13, 14, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 32326930 ≠ iter k 290942369 ∧
    iter k 129283858 ≠ iter k 1163554721 ∧
    iter k 258621202 ≠ iter k 2327590817 ∧
    iter k 1034497810 ≠ iter k 9310480289 ∧
    iter k 33098067730 ≠ iter k 297882609569 ∧
    iter k 66198990610 ≠ iter k 595790915489 ∧
    iter k 529668534034 ≠ iter k 4767016806305 ∧
    iter k 915279915020050 ≠ iter k 8237519235180449 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3507
