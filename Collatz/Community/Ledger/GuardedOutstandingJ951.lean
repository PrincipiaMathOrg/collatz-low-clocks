set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 951.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 951, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 951 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 951.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ951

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










/-- Cell 0 at j = 951: u = 0 + 951*2 = 1902, B = 1095634, arrivals 101/63. -/
theorem cell0_arrivals :
    iter 101 1095634 = 1 ∧ iter 63 9860705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1095634 ↔ P 9860705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 100, value 2. -/
theorem cell0_meet : iter 100 1095634 = iter 100 9860705 := by
  decide +kernel
/-- Cell 1 at j = 951: u = 1 + 951*4 = 3805, B = 2191762, arrivals 113/99. -/
theorem cell1_arrivals :
    iter 113 2191762 = 1 ∧ iter 99 19725857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2191762 ↔ P 19725857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 2. -/
theorem cell1_meet : iter 112 2191762 = iter 112 19725857 := by
  decide +kernel
/-- Cell 2 at j = 951: u = 7 + 951*8 = 7615, B = 4386322, arrivals 130/146. -/
theorem cell2_arrivals :
    iter 130 4386322 = 1 ∧ iter 146 39476897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4386322 ↔ P 39476897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 145, value 2. -/
theorem cell2_meet : iter 145 4386322 = iter 145 39476897 := by
  decide +kernel
/-- Cell 3 at j = 951: u = 11 + 951*16 = 15227, B = 8770834, arrivals 166/101. -/
theorem cell3_arrivals :
    iter 166 8770834 = 1 ∧ iter 101 78937505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8770834 ↔ P 78937505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 8770834 ≠ iter k 78937505 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 951: u = 19 + 951*32 = 30451, B = 17539858, arrivals 140/102. -/
theorem cell4_arrivals :
    iter 140 17539858 = 1 ∧ iter 102 157858721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17539858 ↔ P 157858721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 139, value 2. -/
theorem cell4_meet : iter 139 17539858 = iter 139 157858721 := by
  decide +kernel
/-- Cell 5 at j = 951: u = 3 + 951*64 = 60867, B = 35059474, arrivals 233/68. -/
theorem cell5_arrivals :
    iter 233 35059474 = 1 ∧ iter 68 315535265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35059474 ↔ P 315535265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 35059474 ≠ iter k 315535265 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 951: u = 99 + 951*128 = 121827, B = 70172434, arrivals 207/118. -/
theorem cell6_arrivals :
    iter 207 70172434 = 1 ∧ iter 118 631551905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 70172434 ↔ P 631551905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 70172434 ≠ iter k 631551905 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 951: u = 35 + 951*256 = 243491, B = 140250898, arrivals 105/70. -/
theorem cell7_arrivals :
    iter 105 140250898 = 1 ∧ iter 70 1262258081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 140250898 ↔ P 1262258081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 140250898 ≠ iter k 1262258081 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 951: u = 419 + 951*512 = 487331, B = 280702738, arrivals 120/120. -/
theorem cell8_arrivals :
    iter 120 280702738 = 1 ∧ iter 120 2526324641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 280702738 ↔ P 2526324641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 29, value 67520891. -/
theorem cell8_meet : iter 29 280702738 = iter 29 2526324641 := by
  decide +kernel
/-- Cell 9 at j = 951: u = 675 + 951*1024 = 974499, B = 561311506, arrivals 110/145. -/
theorem cell9_arrivals :
    iter 110 561311506 = 1 ∧ iter 145 5051803553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 561311506 ↔ P 5051803553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 561311506 ≠ iter k 5051803553 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 951: u = 163 + 951*2048 = 1947811, B = 1121939218, arrivals 73/108. -/
theorem cell10_arrivals :
    iter 73 1121939218 = 1 ∧ iter 108 10097452961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1121939218 ↔ P 10097452961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 1121939218 ≠ iter k 10097452961 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 951: u = 1187 + 951*4096 = 3896483, B = 2244374290, arrivals 212/212. -/
theorem cell11_arrivals :
    iter 212 2244374290 = 1 ∧ iter 212 20199368609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2244374290 ↔ P 20199368609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 50612528. -/
theorem cell11_meet : iter 34 2244374290 = iter 34 20199368609 := by
  decide +kernel
/-- Cell 12 at j = 951: u = 7331 + 951*8192 = 7797923, B = 4491603730, arrivals 175/213. -/
theorem cell12_arrivals :
    iter 175 4491603730 = 1 ∧ iter 213 40424433569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4491603730 ↔ P 40424433569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 212, value 2. -/
theorem cell12_meet : iter 212 4491603730 = iter 212 40424433569 := by
  decide +kernel
/-- Cell 13 at j = 951: u = 3235 + 951*16384 = 15584419, B = 8976625426, arrivals 214/141. -/
theorem cell13_arrivals :
    iter 214 8976625426 = 1 ∧ iter 141 80789628833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8976625426 ↔ P 80789628833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 8976625426 ≠ iter k 80789628833 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 951: u = 11427 + 951*32768 = 31173795, B = 17956106002, arrivals 142/253. -/
theorem cell14_arrivals :
    iter 142 17956106002 = 1 ∧ iter 253 161604954017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17956106002 ↔ P 161604954017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 17956106002 ≠ iter k 161604954017 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 951: u = 27811 + 951*131072 = 124677283, B = 71814115090, arrivals 117/117. -/
theorem cell16_arrivals :
    iter 117 71814115090 = 1 ∧ iter 117 646327035809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71814115090 ↔ P 646327035809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 33, value 119960642. -/
theorem cell16_meet : iter 33 71814115090 = iter 33 646327035809 := by
  decide +kernel
/-- Cell 17 at j = 951: u = 224419 + 951*262144 = 249523363, B = 143725457170, arrivals 145/256. -/
theorem cell17_arrivals :
    iter 145 143725457170 = 1 ∧ iter 256 1293529114529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 143725457170 ↔ P 1293529114529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 143725457170 ≠ iter k 1293529114529 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 951: u = 93347 + 951*524288 = 498691235, B = 287246151442, arrivals 154/246. -/
theorem cell18_arrivals :
    iter 154 287246151442 = 1 ∧ iter 246 2585215362977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 287246151442 ↔ P 2585215362977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 245, value 2. -/
theorem cell18_meet : iter 245 287246151442 = iter 245 2585215362977 := by
  decide +kernel
/-- Cell 28 at j = 951: u = 409824419 + 951*452984832 = 431198399651, B = 248370278199058, arrivals 270/270. -/
theorem cell28_arrivals :
    iter 270 248370278199058 = 1 ∧ iter 270 2235332503791521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 248370278199058 ↔ P 2235332503791521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 54, value 3893946419. -/
theorem cell28_meet : iter 54 248370278199058 = iter 54 2235332503791521 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 951: [3, 5, 6, 7, 9, 10, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8770834 ≠ iter k 78937505 ∧
    iter k 35059474 ≠ iter k 315535265 ∧
    iter k 70172434 ≠ iter k 631551905 ∧
    iter k 140250898 ≠ iter k 1262258081 ∧
    iter k 561311506 ≠ iter k 5051803553 ∧
    iter k 1121939218 ≠ iter k 10097452961 ∧
    iter k 8976625426 ≠ iter k 80789628833 ∧
    iter k 17956106002 ≠ iter k 161604954017 ∧
    iter k 143725457170 ≠ iter k 1293529114529 :=
  ⟨cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ951
