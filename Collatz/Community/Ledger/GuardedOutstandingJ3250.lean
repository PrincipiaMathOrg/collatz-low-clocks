set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3250.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3250, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3250 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3250.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3250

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










/-- Cell 0 at j = 3250: u = 0 + 3250*2 = 6500, B = 3744082, arrivals 106/122. -/
theorem cell0_arrivals :
    iter 106 3744082 = 1 ∧ iter 122 33696737 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3744082 ↔ P 33696737 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 121, value 2. -/
theorem cell0_meet : iter 121 3744082 = iter 121 33696737 := by
  decide +kernel
/-- Cell 1 at j = 3250: u = 1 + 3250*4 = 13001, B = 7488658, arrivals 115/134. -/
theorem cell1_arrivals :
    iter 115 7488658 = 1 ∧ iter 134 67397921 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7488658 ↔ P 67397921 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7488658 ≠ iter k 67397921 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3250: u = 7 + 3250*8 = 26007, B = 14980114, arrivals 181/92. -/
theorem cell2_arrivals :
    iter 181 14980114 = 1 ∧ iter 92 134821025 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 14980114 ↔ P 134821025 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 14980114 ≠ iter k 134821025 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3250: u = 11 + 3250*16 = 52011, B = 29958418, arrivals 182/109. -/
theorem cell3_arrivals :
    iter 182 29958418 = 1 ∧ iter 109 269625761 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 29958418 ↔ P 269625761 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 29958418 ≠ iter k 269625761 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3250: u = 19 + 3250*32 = 104019, B = 59915026, arrivals 183/240. -/
theorem cell4_arrivals :
    iter 183 59915026 = 1 ∧ iter 240 539235233 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 59915026 ↔ P 539235233 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 59915026 ≠ iter k 539235233 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3250: u = 3 + 3250*64 = 208003, B = 119809810, arrivals 111/95. -/
theorem cell5_arrivals :
    iter 111 119809810 = 1 ∧ iter 95 1078288289 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 119809810 ↔ P 1078288289 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 110, value 2. -/
theorem cell5_meet : iter 110 119809810 = iter 110 1078288289 := by
  decide +kernel
/-- Cell 6 at j = 3250: u = 99 + 3250*128 = 416099, B = 239673106, arrivals 139/185. -/
theorem cell6_arrivals :
    iter 139 239673106 = 1 ∧ iter 185 2157057953 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 239673106 ↔ P 2157057953 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 184, value 2. -/
theorem cell6_meet : iter 184 239673106 = iter 184 2157057953 := by
  decide +kernel
/-- Cell 7 at j = 3250: u = 35 + 3250*256 = 832035, B = 479252242, arrivals 129/129. -/
theorem cell7_arrivals :
    iter 129 479252242 = 1 ∧ iter 129 4313270177 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 479252242 ↔ P 4313270177 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 27, value 5692862. -/
theorem cell7_meet : iter 27 479252242 = iter 27 4313270177 := by
  decide +kernel
/-- Cell 8 at j = 3250: u = 419 + 3250*512 = 1664419, B = 958705426, arrivals 98/98. -/
theorem cell8_arrivals :
    iter 98 958705426 = 1 ∧ iter 98 8628348833 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 958705426 ↔ P 8628348833 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 161964218. -/
theorem cell8_meet : iter 20 958705426 = iter 20 8628348833 := by
  decide +kernel
/-- Cell 9 at j = 3250: u = 675 + 3250*1024 = 3328675, B = 1917316882, arrivals 150/150. -/
theorem cell9_arrivals :
    iter 150 1917316882 = 1 ∧ iter 150 17255851937 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1917316882 ↔ P 17255851937 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 52, value 3246446. -/
theorem cell9_meet : iter 52 1917316882 = iter 52 17255851937 := by
  decide +kernel
/-- Cell 10 at j = 3250: u = 163 + 3250*2048 = 6656163, B = 3833949970, arrivals 208/132. -/
theorem cell10_arrivals :
    iter 208 3833949970 = 1 ∧ iter 132 34505549729 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3833949970 ↔ P 34505549729 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 207, value 2. -/
theorem cell10_meet : iter 207 3833949970 = iter 207 34505549729 := by
  decide +kernel
/-- Cell 11 at j = 3250: u = 1187 + 3250*4096 = 13313187, B = 7668395794, arrivals 190/209. -/
theorem cell11_arrivals :
    iter 190 7668395794 = 1 ∧ iter 209 69015562145 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7668395794 ↔ P 69015562145 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 7668395794 ≠ iter k 69015562145 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3250: u = 7331 + 3250*8192 = 26631331, B = 15339646738, arrivals 102/102. -/
theorem cell12_arrivals :
    iter 102 15339646738 = 1 ∧ iter 102 138056820641 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15339646738 ↔ P 138056820641 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 44, value 9120989. -/
theorem cell12_meet : iter 44 15339646738 = iter 44 138056820641 := by
  decide +kernel
/-- Cell 13 at j = 3250: u = 3235 + 3250*16384 = 53251235, B = 30672711442, arrivals 211/211. -/
theorem cell13_arrivals :
    iter 211 30672711442 = 1 ∧ iter 211 276054402977 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 30672711442 ↔ P 276054402977 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 45, value 27357095. -/
theorem cell13_meet : iter 45 30672711442 = iter 45 276054402977 := by
  decide +kernel
/-- Cell 14 at j = 3250: u = 11427 + 3250*32768 = 106507427, B = 61348278034, arrivals 193/147. -/
theorem cell14_arrivals :
    iter 193 61348278034 = 1 ∧ iter 147 552134502305 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 61348278034 ↔ P 552134502305 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 192, value 2. -/
theorem cell14_meet : iter 192 61348278034 = iter 192 552134502305 := by
  decide +kernel
/-- Cell 16 at j = 3250: u = 27811 + 3250*131072 = 426011811, B = 245382803218, arrivals 141/195. -/
theorem cell16_arrivals :
    iter 141 245382803218 = 1 ∧ iter 195 2208445228961 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 245382803218 ↔ P 2208445228961 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 194, value 2. -/
theorem cell16_meet : iter 194 245382803218 = iter 194 2208445228961 := by
  decide +kernel
/-- Cell 17 at j = 3250: u = 224419 + 3250*262144 = 852192419, B = 490862833426, arrivals 107/191. -/
theorem cell17_arrivals :
    iter 107 490862833426 = 1 ∧ iter 191 4417765500833 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 490862833426 ↔ P 4417765500833 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 190, value 2. -/
theorem cell17_meet : iter 190 490862833426 = iter 190 4417765500833 := by
  decide +kernel
/-- Cell 18 at j = 3250: u = 93347 + 3250*524288 = 1704029347, B = 981520903954, arrivals 262/216. -/
theorem cell18_arrivals :
    iter 262 981520903954 = 1 ∧ iter 216 8833688135585 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 981520903954 ↔ P 8833688135585 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 261, value 2. -/
theorem cell18_meet : iter 261 981520903954 = iter 261 8833688135585 := by
  decide +kernel
/-- Cell 28 at j = 3250: u = 409824419 + 3250*452984832 = 1472610528419, B = 848223664369426, arrivals 183/183. -/
theorem cell28_arrivals :
    iter 183 848223664369426 = 1 ∧ iter 183 7634012979324833 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 848223664369426 ↔ P 7634012979324833 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 111, value 56996723. -/
theorem cell28_meet : iter 111 848223664369426 = iter 111 7634012979324833 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 3250: [1, 2, 3, 4, 11]. -/
theorem never_meet_cells (k : Nat) :
    iter k 7488658 ≠ iter k 67397921 ∧
    iter k 14980114 ≠ iter k 134821025 ∧
    iter k 29958418 ≠ iter k 269625761 ∧
    iter k 59915026 ≠ iter k 539235233 ∧
    iter k 7668395794 ≠ iter k 69015562145 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell11_never_meet k⟩

end GuardedOutstandingJ3250
