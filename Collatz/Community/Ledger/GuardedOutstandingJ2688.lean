set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2688.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2688, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2688 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2688.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2688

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










/-- Cell 0 at j = 2688: u = 0 + 2688*2 = 5376, B = 3096658, arrivals 212/223. -/
theorem cell0_arrivals :
    iter 212 3096658 = 1 ∧ iter 223 27869921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3096658 ↔ P 27869921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3096658 ≠ iter k 27869921 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2688: u = 1 + 2688*4 = 10753, B = 6193810, arrivals 91/113. -/
theorem cell1_arrivals :
    iter 91 6193810 = 1 ∧ iter 113 55744289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6193810 ↔ P 55744289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 112, value 2. -/
theorem cell1_meet : iter 112 6193810 = iter 112 55744289 := by
  decide +kernel
/-- Cell 2 at j = 2688: u = 7 + 2688*8 = 21511, B = 12390418, arrivals 130/76. -/
theorem cell2_arrivals :
    iter 130 12390418 = 1 ∧ iter 76 111513761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12390418 ↔ P 111513761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 129, value 2. -/
theorem cell2_meet : iter 129 12390418 = iter 129 111513761 := by
  decide +kernel
/-- Cell 3 at j = 2688: u = 11 + 2688*16 = 43019, B = 24779026, arrivals 142/123. -/
theorem cell3_arrivals :
    iter 142 24779026 = 1 ∧ iter 123 223011233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24779026 ↔ P 223011233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 24779026 ≠ iter k 223011233 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2688: u = 19 + 2688*32 = 86035, B = 49556242, arrivals 151/170. -/
theorem cell4_arrivals :
    iter 151 49556242 = 1 ∧ iter 170 446006177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 49556242 ↔ P 446006177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 49556242 ≠ iter k 446006177 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2688: u = 3 + 2688*64 = 172035, B = 99092242, arrivals 133/133. -/
theorem cell5_arrivals :
    iter 133 99092242 = 1 ∧ iter 133 891830177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 99092242 ↔ P 891830177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 27, value 3531242. -/
theorem cell5_meet : iter 27 99092242 = iter 27 891830177 := by
  decide +kernel
/-- Cell 6 at j = 2688: u = 99 + 2688*128 = 344163, B = 198237970, arrivals 134/115. -/
theorem cell6_arrivals :
    iter 134 198237970 = 1 ∧ iter 115 1784141729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 198237970 ↔ P 1784141729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 198237970 ≠ iter k 1784141729 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2688: u = 35 + 2688*256 = 688163, B = 396381970, arrivals 119/119. -/
theorem cell7_arrivals :
    iter 119 396381970 = 1 ∧ iter 119 3567437729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 396381970 ↔ P 3567437729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 39682955. -/
theorem cell7_meet : iter 16 396381970 = iter 16 3567437729 := by
  decide +kernel
/-- Cell 8 at j = 2688: u = 419 + 2688*512 = 1376675, B = 792964882, arrivals 128/128. -/
theorem cell8_arrivals :
    iter 128 792964882 = 1 ∧ iter 128 7136683937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 792964882 ↔ P 7136683937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 59539520. -/
theorem cell8_meet : iter 18 792964882 = iter 18 7136683937 := by
  decide +kernel
/-- Cell 9 at j = 2688: u = 675 + 2688*1024 = 2753187, B = 1585835794, arrivals 99/175. -/
theorem cell9_arrivals :
    iter 99 1585835794 = 1 ∧ iter 175 14272522145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1585835794 ↔ P 14272522145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 174, value 2. -/
theorem cell9_meet : iter 174 1585835794 = iter 174 14272522145 := by
  decide +kernel
/-- Cell 10 at j = 2688: u = 163 + 2688*2048 = 5505187, B = 3170987794, arrivals 138/195. -/
theorem cell10_arrivals :
    iter 138 3170987794 = 1 ∧ iter 195 28538890145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3170987794 ↔ P 28538890145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3170987794 ≠ iter k 28538890145 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2688: u = 1187 + 2688*4096 = 11011235, B = 6342471442, arrivals 123/123. -/
theorem cell11_arrivals :
    iter 123 6342471442 = 1 ∧ iter 123 57082242977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6342471442 ↔ P 57082242977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 98, value 4790. -/
theorem cell11_meet : iter 98 6342471442 = iter 98 57082242977 := by
  decide +kernel
/-- Cell 12 at j = 2688: u = 7331 + 2688*8192 = 22027427, B = 12687798034, arrivals 151/148. -/
theorem cell12_arrivals :
    iter 151 12687798034 = 1 ∧ iter 148 114190182305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12687798034 ↔ P 114190182305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12687798034 ≠ iter k 114190182305 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2688: u = 3235 + 2688*16384 = 44043427, B = 25369014034, arrivals 125/198. -/
theorem cell13_arrivals :
    iter 125 25369014034 = 1 ∧ iter 198 228321126305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 25369014034 ↔ P 228321126305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 25369014034 ≠ iter k 228321126305 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2688: u = 11427 + 2688*32768 = 88091811, B = 50740883218, arrivals 180/188. -/
theorem cell14_arrivals :
    iter 180 50740883218 = 1 ∧ iter 188 456667948961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 50740883218 ↔ P 456667948961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 187, value 2. -/
theorem cell14_meet : iter 187 50740883218 = iter 187 456667948961 := by
  decide +kernel
/-- Cell 16 at j = 2688: u = 27811 + 2688*131072 = 352349347, B = 202953223954, arrivals 125/201. -/
theorem cell16_arrivals :
    iter 125 202953223954 = 1 ∧ iter 201 1826579015585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 202953223954 ↔ P 1826579015585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 200, value 2. -/
theorem cell16_meet : iter 200 202953223954 = iter 200 1826579015585 := by
  decide +kernel
/-- Cell 17 at j = 2688: u = 224419 + 2688*262144 = 704867491, B = 406003674898, arrivals 137/183. -/
theorem cell17_arrivals :
    iter 137 406003674898 = 1 ∧ iter 183 3654033074081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 406003674898 ↔ P 3654033074081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 182, value 2. -/
theorem cell17_meet : iter 182 406003674898 = iter 182 3654033074081 := by
  decide +kernel
/-- Cell 18 at j = 2688: u = 93347 + 2688*524288 = 1409379491, B = 811802586898, arrivals 108/211. -/
theorem cell18_arrivals :
    iter 108 811802586898 = 1 ∧ iter 211 7306223282081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 811802586898 ↔ P 7306223282081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 811802586898 ≠ iter k 7306223282081 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2688: u = 409824419 + 2688*452984832 = 1218033052835, B = 701587038433042, arrivals 162/300. -/
theorem cell28_arrivals :
    iter 162 701587038433042 = 1 ∧ iter 300 6314283345897377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 701587038433042 ↔ P 6314283345897377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 299, value 2. -/
theorem cell28_meet : iter 299 701587038433042 = iter 299 6314283345897377 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2688: [0, 3, 4, 6, 10, 12, 13, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3096658 ≠ iter k 27869921 ∧
    iter k 24779026 ≠ iter k 223011233 ∧
    iter k 49556242 ≠ iter k 446006177 ∧
    iter k 198237970 ≠ iter k 1784141729 ∧
    iter k 3170987794 ≠ iter k 28538890145 ∧
    iter k 12687798034 ≠ iter k 114190182305 ∧
    iter k 25369014034 ≠ iter k 228321126305 ∧
    iter k 811802586898 ≠ iter k 7306223282081 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell10_never_meet k, cell12_never_meet k, cell13_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2688
