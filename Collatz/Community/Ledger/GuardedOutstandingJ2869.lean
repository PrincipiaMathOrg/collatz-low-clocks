set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2869.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2869, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2869 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2869.  For the 5 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2869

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










/-- Cell 0 at j = 2869: u = 0 + 2869*2 = 5738, B = 3305170, arrivals 60/98. -/
theorem cell0_arrivals :
    iter 60 3305170 = 1 ∧ iter 98 29746529 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3305170 ↔ P 29746529 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 97, value 2. -/
theorem cell0_meet : iter 97 3305170 = iter 97 29746529 := by
  decide +kernel
/-- Cell 1 at j = 2869: u = 1 + 2869*4 = 11477, B = 6610834, arrivals 118/202. -/
theorem cell1_arrivals :
    iter 118 6610834 = 1 ∧ iter 202 59497505 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6610834 ↔ P 59497505 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 201, value 2. -/
theorem cell1_meet : iter 201 6610834 = iter 201 59497505 := by
  decide +kernel
/-- Cell 2 at j = 2869: u = 7 + 2869*8 = 22959, B = 13224466, arrivals 119/211. -/
theorem cell2_arrivals :
    iter 119 13224466 = 1 ∧ iter 211 119020193 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13224466 ↔ P 119020193 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 210, value 2. -/
theorem cell2_meet : iter 210 13224466 = iter 210 119020193 := by
  decide +kernel
/-- Cell 3 at j = 2869: u = 11 + 2869*16 = 45915, B = 26447122, arrivals 101/101. -/
theorem cell3_arrivals :
    iter 101 26447122 = 1 ∧ iter 101 238024097 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26447122 ↔ P 238024097 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 24, value 837749. -/
theorem cell3_meet : iter 24 26447122 = iter 24 238024097 := by
  decide +kernel
/-- Cell 4 at j = 2869: u = 19 + 2869*32 = 91827, B = 52892434, arrivals 102/140. -/
theorem cell4_arrivals :
    iter 102 52892434 = 1 ∧ iter 140 476031905 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52892434 ↔ P 476031905 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 139, value 2. -/
theorem cell4_meet : iter 139 52892434 = iter 139 476031905 := by
  decide +kernel
/-- Cell 5 at j = 2869: u = 3 + 2869*64 = 183619, B = 105764626, arrivals 206/141. -/
theorem cell5_arrivals :
    iter 206 105764626 = 1 ∧ iter 141 951881633 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 105764626 ↔ P 951881633 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 105764626 ≠ iter k 951881633 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 2869: u = 99 + 2869*128 = 367331, B = 211582738, arrivals 207/207. -/
theorem cell6_arrivals :
    iter 207 211582738 = 1 ∧ iter 207 1904244641 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 211582738 ↔ P 1904244641 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 74, value 136181. -/
theorem cell6_meet : iter 74 211582738 = iter 74 1904244641 := by
  decide +kernel
/-- Cell 7 at j = 2869: u = 35 + 2869*256 = 734499, B = 423071506, arrivals 105/105. -/
theorem cell7_arrivals :
    iter 105 423071506 = 1 ∧ iter 105 3807643553 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 423071506 ↔ P 3807643553 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 83, value 533. -/
theorem cell7_meet : iter 83 423071506 = iter 83 3807643553 := by
  decide +kernel
/-- Cell 8 at j = 2869: u = 419 + 2869*512 = 1469347, B = 846343954, arrivals 152/152. -/
theorem cell8_arrivals :
    iter 152 846343954 = 1 ∧ iter 152 7617095585 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 846343954 ↔ P 7617095585 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 24, value 80427269. -/
theorem cell8_meet : iter 24 846343954 = iter 24 7617095585 := by
  decide +kernel
/-- Cell 9 at j = 2869: u = 675 + 2869*1024 = 2938531, B = 1692593938, arrivals 107/107. -/
theorem cell9_arrivals :
    iter 107 1692593938 = 1 ∧ iter 107 15233345441 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1692593938 ↔ P 15233345441 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 32, value 5654729. -/
theorem cell9_meet : iter 32 1692593938 = iter 32 15233345441 := by
  decide +kernel
/-- Cell 10 at j = 2869: u = 163 + 2869*2048 = 5875875, B = 3384504082, arrivals 108/249. -/
theorem cell10_arrivals :
    iter 108 3384504082 = 1 ∧ iter 249 30460536737 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3384504082 ↔ P 30460536737 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 3384504082 ≠ iter k 30460536737 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2869: u = 1187 + 2869*4096 = 11752611, B = 6769504018, arrivals 212/212. -/
theorem cell11_arrivals :
    iter 212 6769504018 = 1 ∧ iter 212 60925536161 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6769504018 ↔ P 60925536161 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 34, value 457974020. -/
theorem cell11_meet : iter 34 6769504018 = iter 34 60925536161 := by
  decide +kernel
/-- Cell 12 at j = 2869: u = 7331 + 2869*8192 = 23510179, B = 13541863186, arrivals 221/194. -/
theorem cell12_arrivals :
    iter 221 13541863186 = 1 ∧ iter 194 121876768673 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13541863186 ↔ P 121876768673 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 13541863186 ≠ iter k 121876768673 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2869: u = 3235 + 2869*16384 = 47008931, B = 27077144338, arrivals 111/111. -/
theorem cell13_arrivals :
    iter 111 27077144338 = 1 ∧ iter 111 243694299041 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 27077144338 ↔ P 243694299041 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 89, value 533. -/
theorem cell13_meet : iter 89 27077144338 = iter 89 243694299041 := by
  decide +kernel
/-- Cell 14 at j = 2869: u = 11427 + 2869*32768 = 94022819, B = 54157143826, arrivals 188/188. -/
theorem cell14_arrivals :
    iter 188 54157143826 = 1 ∧ iter 188 487414294433 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 54157143826 ↔ P 487414294433 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 45, value 48302939. -/
theorem cell14_meet : iter 45 54157143826 = iter 45 487414294433 := by
  decide +kernel
/-- Cell 16 at j = 2869: u = 27811 + 2869*131072 = 376073379, B = 216618266386, arrivals 114/198. -/
theorem cell16_arrivals :
    iter 114 216618266386 = 1 ∧ iter 198 1949564397473 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 216618266386 ↔ P 1949564397473 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 197, value 2. -/
theorem cell16_meet : iter 197 216618266386 = iter 197 1949564397473 := by
  decide +kernel
/-- Cell 17 at j = 2869: u = 224419 + 2869*262144 = 752315555, B = 433333759762, arrivals 191/226. -/
theorem cell17_arrivals :
    iter 191 433333759762 = 1 ∧ iter 226 3900003837857 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 433333759762 ↔ P 3900003837857 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 433333759762 ≠ iter k 3900003837857 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2869: u = 93347 + 2869*524288 = 1504275619, B = 866462756626, arrivals 116/219. -/
theorem cell18_arrivals :
    iter 116 866462756626 = 1 ∧ iter 219 7798164809633 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 866462756626 ↔ P 7798164809633 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 866462756626 ≠ iter k 7798164809633 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2869: u = 409824419 + 2869*452984832 = 1300023307427, B = 748813425078034, arrivals 270/232. -/
theorem cell28_arrivals :
    iter 270 748813425078034 = 1 ∧ iter 232 6739320825702305 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 748813425078034 ↔ P 6739320825702305 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 269, value 2. -/
theorem cell28_meet : iter 269 748813425078034 = iter 269 6739320825702305 := by
  decide +kernel
/-- The 5 opposite-parity cells at j = 2869: [5, 10, 12, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 105764626 ≠ iter k 951881633 ∧
    iter k 3384504082 ≠ iter k 30460536737 ∧
    iter k 13541863186 ≠ iter k 121876768673 ∧
    iter k 433333759762 ≠ iter k 3900003837857 ∧
    iter k 866462756626 ≠ iter k 7798164809633 :=
  ⟨cell5_never_meet k, cell10_never_meet k, cell12_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2869
