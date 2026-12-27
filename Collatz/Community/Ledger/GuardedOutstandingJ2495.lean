set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2495.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2495, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2495 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2495.  For the 8 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2495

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










/-- Cell 0 at j = 2495: u = 0 + 2495*2 = 4990, B = 2874322, arrivals 139/85. -/
theorem cell0_arrivals :
    iter 139 2874322 = 1 ∧ iter 85 25868897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2874322 ↔ P 25868897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 138, value 2. -/
theorem cell0_meet : iter 138 2874322 = iter 138 25868897 := by
  decide +kernel
/-- Cell 1 at j = 2495: u = 1 + 2495*4 = 9981, B = 5749138, arrivals 159/75. -/
theorem cell1_arrivals :
    iter 159 5749138 = 1 ∧ iter 75 51742241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5749138 ↔ P 51742241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 158, value 2. -/
theorem cell1_meet : iter 158 5749138 = iter 158 51742241 := by
  decide +kernel
/-- Cell 2 at j = 2495: u = 7 + 2495*8 = 19967, B = 11501074, arrivals 141/206. -/
theorem cell2_arrivals :
    iter 141 11501074 = 1 ∧ iter 206 103509665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11501074 ↔ P 103509665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11501074 ≠ iter k 103509665 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2495: u = 11 + 2495*16 = 39931, B = 23000338, arrivals 161/88. -/
theorem cell3_arrivals :
    iter 161 23000338 = 1 ∧ iter 88 207003041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23000338 ↔ P 207003041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23000338 ≠ iter k 207003041 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2495: u = 19 + 2495*32 = 79859, B = 45998866, arrivals 86/154. -/
theorem cell4_arrivals :
    iter 86 45998866 = 1 ∧ iter 154 413989793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45998866 ↔ P 413989793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 153, value 2. -/
theorem cell4_meet : iter 153 45998866 = iter 153 413989793 := by
  decide +kernel
/-- Cell 5 at j = 2495: u = 3 + 2495*64 = 159683, B = 91977490, arrivals 144/90. -/
theorem cell5_arrivals :
    iter 144 91977490 = 1 ∧ iter 90 827797409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91977490 ↔ P 827797409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 143, value 2. -/
theorem cell5_meet : iter 143 91977490 = iter 143 827797409 := by
  decide +kernel
/-- Cell 6 at j = 2495: u = 99 + 2495*128 = 319459, B = 184008466, arrivals 202/202. -/
theorem cell6_arrivals :
    iter 202 184008466 = 1 ∧ iter 202 1656076193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 184008466 ↔ P 1656076193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 63, value 2994428. -/
theorem cell6_meet : iter 63 184008466 = iter 63 1656076193 := by
  decide +kernel
/-- Cell 7 at j = 2495: u = 35 + 2495*256 = 638755, B = 367922962, arrivals 211/211. -/
theorem cell7_arrivals :
    iter 211 367922962 = 1 ∧ iter 211 3311306657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367922962 ↔ P 3311306657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 18, value 82876142. -/
theorem cell7_meet : iter 18 367922962 = iter 18 3311306657 := by
  decide +kernel
/-- Cell 8 at j = 2495: u = 419 + 2495*512 = 1277859, B = 736046866, arrivals 93/212. -/
theorem cell8_arrivals :
    iter 93 736046866 = 1 ∧ iter 212 6624421793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 736046866 ↔ P 6624421793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 736046866 ≠ iter k 6624421793 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2495: u = 675 + 2495*1024 = 2555555, B = 1471999762, arrivals 91/205. -/
theorem cell9_arrivals :
    iter 91 1471999762 = 1 ∧ iter 205 13247997857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1471999762 ↔ P 13247997857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 204, value 2. -/
theorem cell9_meet : iter 204 1471999762 = iter 204 13247997857 := by
  decide +kernel
/-- Cell 10 at j = 2495: u = 163 + 2495*2048 = 5109923, B = 2943315730, arrivals 149/122. -/
theorem cell10_arrivals :
    iter 149 2943315730 = 1 ∧ iter 122 26489841569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2943315730 ↔ P 26489841569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2943315730 ≠ iter k 26489841569 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2495: u = 1187 + 2495*4096 = 10220707, B = 5887127314, arrivals 131/150. -/
theorem cell11_arrivals :
    iter 131 5887127314 = 1 ∧ iter 150 52984145825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5887127314 ↔ P 52984145825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5887127314 ≠ iter k 52984145825 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2495: u = 7331 + 2495*8192 = 20446371, B = 11777109778, arrivals 170/132. -/
theorem cell12_arrivals :
    iter 170 11777109778 = 1 ∧ iter 132 105993988001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11777109778 ↔ P 105993988001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 169, value 2. -/
theorem cell12_meet : iter 169 11777109778 = iter 169 105993988001 := by
  decide +kernel
/-- Cell 13 at j = 2495: u = 3235 + 2495*16384 = 40881315, B = 23547637522, arrivals 179/152. -/
theorem cell13_arrivals :
    iter 179 23547637522 = 1 ∧ iter 152 211928737697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23547637522 ↔ P 211928737697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 23547637522 ≠ iter k 211928737697 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2495: u = 11427 + 2495*32768 = 81767587, B = 47098130194, arrivals 164/191. -/
theorem cell14_arrivals :
    iter 164 47098130194 = 1 ∧ iter 191 423883171745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47098130194 ↔ P 423883171745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 47098130194 ≠ iter k 423883171745 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2495: u = 27811 + 2495*131072 = 327052451, B = 188382211858, arrivals 101/155. -/
theorem cell16_arrivals :
    iter 101 188382211858 = 1 ∧ iter 155 1695439906721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 188382211858 ↔ P 1695439906721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 154, value 2. -/
theorem cell16_meet : iter 154 188382211858 = iter 154 1695439906721 := by
  decide +kernel
/-- Cell 17 at j = 2495: u = 224419 + 2495*262144 = 654273699, B = 376861650706, arrivals 221/175. -/
theorem cell17_arrivals :
    iter 221 376861650706 = 1 ∧ iter 175 3391754856353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 376861650706 ↔ P 3391754856353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 220, value 2. -/
theorem cell17_meet : iter 220 376861650706 = iter 220 3391754856353 := by
  decide +kernel
/-- Cell 18 at j = 2495: u = 93347 + 2495*524288 = 1308191907, B = 753518538514, arrivals 176/157. -/
theorem cell18_arrivals :
    iter 176 753518538514 = 1 ∧ iter 157 6781666846625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 753518538514 ↔ P 6781666846625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 753518538514 ≠ iter k 6781666846625 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2495: u = 409824419 + 2495*452984832 = 1130606980259, B = 651229620629266, arrivals 181/157. -/
theorem cell28_arrivals :
    iter 181 651229620629266 = 1 ∧ iter 157 5861066585663393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 651229620629266 ↔ P 5861066585663393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 180, value 2. -/
theorem cell28_meet : iter 180 651229620629266 = iter 180 5861066585663393 := by
  decide +kernel
/-- The 8 opposite-parity cells at j = 2495: [2, 3, 8, 10, 11, 13, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 11501074 ≠ iter k 103509665 ∧
    iter k 23000338 ≠ iter k 207003041 ∧
    iter k 736046866 ≠ iter k 6624421793 ∧
    iter k 2943315730 ≠ iter k 26489841569 ∧
    iter k 5887127314 ≠ iter k 52984145825 ∧
    iter k 23547637522 ≠ iter k 211928737697 ∧
    iter k 47098130194 ≠ iter k 423883171745 ∧
    iter k 753518538514 ≠ iter k 6781666846625 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell8_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2495
