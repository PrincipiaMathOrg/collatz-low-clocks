set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3661.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3661, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3661 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3661.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3661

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










/-- Cell 0 at j = 3661: u = 0 + 3661*2 = 7322, B = 4217554, arrivals 176/214. -/
theorem cell0_arrivals :
    iter 176 4217554 = 1 ∧ iter 214 37957985 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4217554 ↔ P 37957985 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 213, value 2. -/
theorem cell0_meet : iter 213 4217554 = iter 213 37957985 := by
  decide +kernel
/-- Cell 1 at j = 3661: u = 1 + 3661*4 = 14645, B = 8435602, arrivals 177/215. -/
theorem cell1_arrivals :
    iter 177 8435602 = 1 ∧ iter 215 75920417 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8435602 ↔ P 75920417 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 214, value 2. -/
theorem cell1_meet : iter 214 8435602 = iter 214 75920417 := by
  decide +kernel
/-- Cell 2 at j = 3661: u = 7 + 3661*8 = 29295, B = 16874002, arrivals 178/105. -/
theorem cell2_arrivals :
    iter 178 16874002 = 1 ∧ iter 105 151866017 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16874002 ↔ P 151866017 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16874002 ≠ iter k 151866017 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3661: u = 11 + 3661*16 = 58587, B = 33746194, arrivals 179/122. -/
theorem cell3_arrivals :
    iter 179 33746194 = 1 ∧ iter 122 303715745 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33746194 ↔ P 303715745 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33746194 ≠ iter k 303715745 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3661: u = 19 + 3661*32 = 117171, B = 67490578, arrivals 145/218. -/
theorem cell4_arrivals :
    iter 145 67490578 = 1 ∧ iter 218 607415201 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67490578 ↔ P 607415201 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 67490578 ≠ iter k 607415201 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 3661: u = 3 + 3661*64 = 234307, B = 134960914, arrivals 116/116. -/
theorem cell5_arrivals :
    iter 116 134960914 = 1 ∧ iter 116 1214648225 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 134960914 ↔ P 1214648225 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 38, value 46222886. -/
theorem cell5_meet : iter 38 134960914 = iter 38 1214648225 := by
  decide +kernel
/-- Cell 6 at j = 3661: u = 99 + 3661*128 = 468707, B = 269975314, arrivals 82/163. -/
theorem cell6_arrivals :
    iter 82 269975314 = 1 ∧ iter 163 2429777825 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269975314 ↔ P 2429777825 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 269975314 ≠ iter k 2429777825 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3661: u = 35 + 3661*256 = 937251, B = 539856658, arrivals 267/183. -/
theorem cell7_arrivals :
    iter 267 539856658 = 1 ∧ iter 183 4858709921 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539856658 ↔ P 4858709921 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 266, value 2. -/
theorem cell7_meet : iter 266 539856658 = iter 266 4858709921 := by
  decide +kernel
/-- Cell 8 at j = 3661: u = 419 + 3661*512 = 1874851, B = 1079914258, arrivals 81/165. -/
theorem cell8_arrivals :
    iter 81 1079914258 = 1 ∧ iter 165 9719228321 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1079914258 ↔ P 9719228321 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 164, value 2. -/
theorem cell8_meet : iter 164 1079914258 = iter 164 9719228321 := by
  decide +kernel
/-- Cell 9 at j = 3661: u = 675 + 3661*1024 = 3749539, B = 2159734546, arrivals 82/85. -/
theorem cell9_arrivals :
    iter 82 2159734546 = 1 ∧ iter 85 19437610913 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2159734546 ↔ P 19437610913 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2159734546 ≠ iter k 19437610913 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3661: u = 163 + 3661*2048 = 7497891, B = 4318785298, arrivals 86/86. -/
theorem cell10_arrivals :
    iter 86 4318785298 = 1 ∧ iter 86 38869067681 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4318785298 ↔ P 38869067681 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 31, value 28856960. -/
theorem cell10_meet : iter 31 4318785298 = iter 31 38869067681 := by
  decide +kernel
/-- Cell 11 at j = 3661: u = 1187 + 3661*4096 = 14996643, B = 8638066450, arrivals 87/225. -/
theorem cell11_arrivals :
    iter 87 8638066450 = 1 ∧ iter 225 77742598049 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8638066450 ↔ P 77742598049 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 224, value 2. -/
theorem cell11_meet : iter 224 8638066450 = iter 224 77742598049 := by
  decide +kernel
/-- Cell 12 at j = 3661: u = 7331 + 3661*8192 = 29998243, B = 17278988050, arrivals 131/131. -/
theorem cell12_arrivals :
    iter 131 17278988050 = 1 ∧ iter 131 155510892449 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17278988050 ↔ P 155510892449 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 83, value 2414. -/
theorem cell12_meet : iter 83 17278988050 = iter 83 155510892449 := by
  decide +kernel
/-- Cell 13 at j = 3661: u = 3235 + 3661*16384 = 59985059, B = 34551394066, arrivals 89/265. -/
theorem cell13_arrivals :
    iter 89 34551394066 = 1 ∧ iter 265 310962546593 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34551394066 ↔ P 310962546593 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 264, value 2. -/
theorem cell13_meet : iter 264 34551394066 = iter 264 310962546593 := by
  decide +kernel
/-- Cell 14 at j = 3661: u = 11427 + 3661*32768 = 119975075, B = 69105643282, arrivals 228/293. -/
theorem cell14_arrivals :
    iter 228 69105643282 = 1 ∧ iter 293 621950789537 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69105643282 ↔ P 621950789537 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 69105643282 ≠ iter k 621950789537 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3661: u = 27811 + 3661*131072 = 479882403, B = 276412264210, arrivals 192/192. -/
theorem cell16_arrivals :
    iter 192 276412264210 = 1 ∧ iter 192 2487710377889 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 276412264210 ↔ P 2487710377889 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 55, value 526530989. -/
theorem cell16_meet : iter 55 276412264210 = iter 55 2487710377889 := by
  decide +kernel
/-- Cell 17 at j = 3661: u = 224419 + 3661*262144 = 959933603, B = 552921755410, arrivals 104/174. -/
theorem cell17_arrivals :
    iter 104 552921755410 = 1 ∧ iter 174 4976295798689 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 552921755410 ↔ P 4976295798689 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 552921755410 = iter 173 4976295798689 := by
  decide +kernel
/-- Cell 18 at j = 3661: u = 93347 + 3661*524288 = 1919511715, B = 1105638747922, arrivals 91/221. -/
theorem cell18_arrivals :
    iter 91 1105638747922 = 1 ∧ iter 221 9950748731297 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1105638747922 ↔ P 9950748731297 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 220, value 2. -/
theorem cell18_meet : iter 220 1105638747922 = iter 220 9950748731297 := by
  decide +kernel
/-- Cell 28 at j = 3661: u = 409824419 + 3661*452984832 = 1658787294371, B = 955461481557778, arrivals 226/210. -/
theorem cell28_arrivals :
    iter 226 955461481557778 = 1 ∧ iter 210 8599153334020001 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 955461481557778 ↔ P 8599153334020001 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 225, value 2. -/
theorem cell28_meet : iter 225 955461481557778 = iter 225 8599153334020001 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 3661: [2, 3, 4, 6, 9, 14]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16874002 ≠ iter k 151866017 ∧
    iter k 33746194 ≠ iter k 303715745 ∧
    iter k 67490578 ≠ iter k 607415201 ∧
    iter k 269975314 ≠ iter k 2429777825 ∧
    iter k 2159734546 ≠ iter k 19437610913 ∧
    iter k 69105643282 ≠ iter k 621950789537 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell14_never_meet k⟩

end GuardedOutstandingJ3661
