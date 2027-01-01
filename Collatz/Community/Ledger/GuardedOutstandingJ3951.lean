set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3951.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3951, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3951 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3951.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3951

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










/-- Cell 0 at j = 3951: u = 0 + 3951*2 = 7902, B = 4551634, arrivals 100/100. -/
theorem cell0_arrivals :
    iter 100 4551634 = 1 ∧ iter 100 40964705 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4551634 ↔ P 40964705 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 54, value 468200. -/
theorem cell0_meet : iter 54 4551634 = iter 54 40964705 := by
  decide +kernel
/-- Cell 1 at j = 3951: u = 1 + 3951*4 = 15805, B = 9103762, arrivals 90/90. -/
theorem cell1_arrivals :
    iter 90 9103762 = 1 ∧ iter 90 81933857 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9103762 ↔ P 81933857 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 67, value 344. -/
theorem cell1_meet : iter 67 9103762 = iter 67 81933857 := by
  decide +kernel
/-- Cell 2 at j = 3951: u = 7 + 3951*8 = 31615, B = 18210322, arrivals 75/148. -/
theorem cell2_arrivals :
    iter 75 18210322 = 1 ∧ iter 148 163892897 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18210322 ↔ P 163892897 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 18210322 ≠ iter k 163892897 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3951: u = 11 + 3951*16 = 63227, B = 36418834, arrivals 65/76. -/
theorem cell3_arrivals :
    iter 65 36418834 = 1 ∧ iter 76 327769505 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36418834 ↔ P 327769505 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 36418834 ≠ iter k 327769505 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3951: u = 19 + 3951*32 = 126451, B = 72835858, arrivals 77/93. -/
theorem cell4_arrivals :
    iter 77 72835858 = 1 ∧ iter 93 655522721 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 72835858 ↔ P 655522721 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 92, value 2. -/
theorem cell4_meet : iter 92 72835858 = iter 92 655522721 := by
  decide +kernel
/-- Cell 5 at j = 3951: u = 3 + 3951*64 = 252867, B = 145651474, arrivals 78/189. -/
theorem cell5_arrivals :
    iter 78 145651474 = 1 ∧ iter 189 1310863265 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145651474 ↔ P 1310863265 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 145651474 ≠ iter k 1310863265 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3951: u = 99 + 3951*128 = 505827, B = 291356434, arrivals 163/236. -/
theorem cell6_arrivals :
    iter 163 291356434 = 1 ∧ iter 236 2622207905 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291356434 ↔ P 2622207905 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 291356434 ≠ iter k 2622207905 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3951: u = 35 + 3951*256 = 1011491, B = 582618898, arrivals 107/107. -/
theorem cell7_arrivals :
    iter 107 582618898 = 1 ∧ iter 107 5243570081 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 582618898 ↔ P 5243570081 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 131237273. -/
theorem cell7_meet : iter 18 582618898 = iter 18 5243570081 := by
  decide +kernel
/-- Cell 8 at j = 3951: u = 419 + 3951*512 = 2023331, B = 1165438738, arrivals 165/154. -/
theorem cell8_arrivals :
    iter 165 1165438738 = 1 ∧ iter 154 10488948641 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1165438738 ↔ P 10488948641 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 1165438738 ≠ iter k 10488948641 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 3951: u = 675 + 3951*1024 = 4046499, B = 2330783506, arrivals 82/98. -/
theorem cell9_arrivals :
    iter 82 2330783506 = 1 ∧ iter 98 20977051553 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2330783506 ↔ P 20977051553 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 97, value 2. -/
theorem cell9_meet : iter 97 2330783506 = iter 97 20977051553 := by
  decide +kernel
/-- Cell 10 at j = 3951: u = 163 + 3951*2048 = 8091811, B = 4660883218, arrivals 99/240. -/
theorem cell10_arrivals :
    iter 99 4660883218 = 1 ∧ iter 240 41947948961 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4660883218 ↔ P 41947948961 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4660883218 ≠ iter k 41947948961 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3951: u = 1187 + 3951*4096 = 16184483, B = 9322262290, arrivals 100/152. -/
theorem cell11_arrivals :
    iter 100 9322262290 = 1 ∧ iter 152 83900360609 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9322262290 ↔ P 83900360609 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 151, value 2. -/
theorem cell11_meet : iter 151 9322262290 = iter 151 83900360609 := by
  decide +kernel
/-- Cell 12 at j = 3951: u = 7331 + 3951*8192 = 32373923, B = 18647379730, arrivals 158/169. -/
theorem cell12_arrivals :
    iter 158 18647379730 = 1 ∧ iter 169 167826417569 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18647379730 ↔ P 167826417569 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 18647379730 ≠ iter k 167826417569 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3951: u = 3235 + 3951*16384 = 64736419, B = 37288177426, arrivals 113/178. -/
theorem cell13_arrivals :
    iter 113 37288177426 = 1 ∧ iter 178 335593596833 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37288177426 ↔ P 335593596833 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 37288177426 ≠ iter k 335593596833 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3951: u = 11427 + 3951*32768 = 129477795, B = 74579210002, arrivals 152/244. -/
theorem cell14_arrivals :
    iter 152 74579210002 = 1 ∧ iter 244 671212890017 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74579210002 ↔ P 671212890017 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 243, value 2. -/
theorem cell14_meet : iter 243 74579210002 = iter 243 671212890017 := by
  decide +kernel
/-- Cell 16 at j = 3951: u = 27811 + 3951*131072 = 517893283, B = 298306531090, arrivals 246/181. -/
theorem cell16_arrivals :
    iter 246 298306531090 = 1 ∧ iter 181 2684758779809 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 298306531090 ↔ P 2684758779809 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 298306531090 ≠ iter k 2684758779809 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3951: u = 224419 + 3951*262144 = 1035955363, B = 596710289170, arrivals 174/174. -/
theorem cell17_arrivals :
    iter 174 596710289170 = 1 ∧ iter 174 5370392602529 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 596710289170 ↔ P 5370392602529 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 41, value 105127490. -/
theorem cell17_meet : iter 41 596710289170 = iter 41 5370392602529 := by
  decide +kernel
/-- Cell 18 at j = 3951: u = 93347 + 3951*524288 = 2071555235, B = 1193215815442, arrivals 159/159. -/
theorem cell18_arrivals :
    iter 159 1193215815442 = 1 ∧ iter 159 10738942338977 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1193215815442 ↔ P 10738942338977 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 84, value 749981. -/
theorem cell18_meet : iter 84 1193215815442 = iter 84 10738942338977 := by
  decide +kernel
/-- Cell 28 at j = 3951: u = 409824419 + 3951*452984832 = 1790152895651, B = 1031128067895058, arrivals 199/199. -/
theorem cell28_arrivals :
    iter 199 1031128067895058 = 1 ∧ iter 199 9280152611055521 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1031128067895058 ↔ P 9280152611055521 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 60, value 184141005599. -/
theorem cell28_meet : iter 60 1031128067895058 = iter 60 9280152611055521 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3951: [2, 3, 5, 6, 8, 10, 12, 13, 16]. -/
theorem never_meet_cells (k : Nat) :
    iter k 18210322 ≠ iter k 163892897 ∧
    iter k 36418834 ≠ iter k 327769505 ∧
    iter k 145651474 ≠ iter k 1310863265 ∧
    iter k 291356434 ≠ iter k 2622207905 ∧
    iter k 1165438738 ≠ iter k 10488948641 ∧
    iter k 4660883218 ≠ iter k 41947948961 ∧
    iter k 18647379730 ≠ iter k 167826417569 ∧
    iter k 37288177426 ≠ iter k 335593596833 ∧
    iter k 298306531090 ≠ iter k 2684758779809 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell5_never_meet k, cell6_never_meet k, cell8_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell16_never_meet k⟩

end GuardedOutstandingJ3951
