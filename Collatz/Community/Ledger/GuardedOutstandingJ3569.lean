set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3569.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3569, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3569 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3569.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3569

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










/-- Cell 0 at j = 3569: u = 0 + 3569*2 = 7138, B = 4111570, arrivals 92/160. -/
theorem cell0_arrivals :
    iter 92 4111570 = 1 ∧ iter 160 37004129 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4111570 ↔ P 37004129 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 159, value 2. -/
theorem cell0_meet : iter 159 4111570 = iter 159 37004129 := by
  decide +kernel
/-- Cell 1 at j = 3569: u = 1 + 3569*4 = 14277, B = 8223634, arrivals 47/112. -/
theorem cell1_arrivals :
    iter 47 8223634 = 1 ∧ iter 112 74012705 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8223634 ↔ P 74012705 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 8223634 ≠ iter k 74012705 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3569: u = 7 + 3569*8 = 28559, B = 16450066, arrivals 97/97. -/
theorem cell2_arrivals :
    iter 97 16450066 = 1 ∧ iter 97 148050593 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16450066 ↔ P 148050593 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 32, value 164873. -/
theorem cell2_meet : iter 32 16450066 = iter 32 148050593 := by
  decide +kernel
/-- Cell 3 at j = 3569: u = 11 + 3569*16 = 57115, B = 32898322, arrivals 106/171. -/
theorem cell3_arrivals :
    iter 106 32898322 = 1 ∧ iter 171 296084897 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32898322 ↔ P 296084897 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 32898322 ≠ iter k 296084897 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3569: u = 19 + 3569*32 = 114227, B = 65794834, arrivals 99/99. -/
theorem cell4_arrivals :
    iter 99 65794834 = 1 ∧ iter 99 592153505 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 65794834 ↔ P 592153505 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 76, value 3530. -/
theorem cell4_meet : iter 76 65794834 = iter 76 592153505 := by
  decide +kernel
/-- Cell 5 at j = 3569: u = 3 + 3569*64 = 228419, B = 131569426, arrivals 100/100. -/
theorem cell5_arrivals :
    iter 100 131569426 = 1 ∧ iter 100 1184124833 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 131569426 ↔ P 1184124833 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 36, value 2225252. -/
theorem cell5_meet : iter 36 131569426 = iter 36 1184124833 := by
  decide +kernel
/-- Cell 6 at j = 3569: u = 99 + 3569*128 = 456931, B = 263192338, arrivals 147/79. -/
theorem cell6_arrivals :
    iter 147 263192338 = 1 ∧ iter 79 2368731041 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 263192338 ↔ P 2368731041 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 146, value 2. -/
theorem cell6_meet : iter 146 263192338 = iter 146 2368731041 := by
  decide +kernel
/-- Cell 7 at j = 3569: u = 35 + 3569*256 = 913699, B = 526290706, arrivals 110/110. -/
theorem cell7_arrivals :
    iter 110 526290706 = 1 ∧ iter 110 4736616353 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 526290706 ↔ P 4736616353 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 79032746. -/
theorem cell7_meet : iter 17 526290706 = iter 17 4736616353 := by
  decide +kernel
/-- Cell 8 at j = 3569: u = 419 + 3569*512 = 1827747, B = 1052782354, arrivals 100/100. -/
theorem cell8_arrivals :
    iter 100 1052782354 = 1 ∧ iter 100 9475041185 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1052782354 ↔ P 9475041185 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 21, value 88928813. -/
theorem cell8_meet : iter 21 1052782354 = iter 21 9475041185 := by
  decide +kernel
/-- Cell 9 at j = 3569: u = 675 + 3569*1024 = 3655331, B = 2105470738, arrivals 104/104. -/
theorem cell9_arrivals :
    iter 104 2105470738 = 1 ∧ iter 104 18949236641 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2105470738 ↔ P 18949236641 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 22, value 88924844. -/
theorem cell9_meet : iter 22 2105470738 = iter 22 18949236641 := by
  decide +kernel
/-- Cell 10 at j = 3569: u = 163 + 3569*2048 = 7309475, B = 4210257682, arrivals 159/167. -/
theorem cell10_arrivals :
    iter 159 4210257682 = 1 ∧ iter 167 37892319137 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4210257682 ↔ P 37892319137 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 166, value 2. -/
theorem cell10_meet : iter 166 4210257682 = iter 166 37892319137 := by
  decide +kernel
/-- Cell 11 at j = 3569: u = 1187 + 3569*4096 = 14619811, B = 8421011218, arrivals 206/122. -/
theorem cell11_arrivals :
    iter 206 8421011218 = 1 ∧ iter 122 75789100961 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8421011218 ↔ P 75789100961 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 205, value 2. -/
theorem cell11_meet : iter 205 8421011218 = iter 205 75789100961 := by
  decide +kernel
/-- Cell 12 at j = 3569: u = 7331 + 3569*8192 = 29244579, B = 16844877586, arrivals 107/226. -/
theorem cell12_arrivals :
    iter 107 16844877586 = 1 ∧ iter 226 151603898273 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16844877586 ↔ P 151603898273 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16844877586 ≠ iter k 151603898273 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3569: u = 3235 + 3569*16384 = 58477731, B = 33683173138, arrivals 108/154. -/
theorem cell13_arrivals :
    iter 108 33683173138 = 1 ∧ iter 154 303148558241 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33683173138 ↔ P 303148558241 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 153, value 2. -/
theorem cell13_meet : iter 153 33683173138 = iter 153 303148558241 := by
  decide +kernel
/-- Cell 14 at j = 3569: u = 11427 + 3569*32768 = 116960419, B = 67369201426, arrivals 239/109. -/
theorem cell14_arrivals :
    iter 239 67369201426 = 1 ∧ iter 109 606322812833 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67369201426 ↔ P 606322812833 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 238, value 2. -/
theorem cell14_meet : iter 238 67369201426 = iter 238 606322812833 := by
  decide +kernel
/-- Cell 16 at j = 3569: u = 27811 + 3569*131072 = 467823779, B = 269466496786, arrivals 141/165. -/
theorem cell16_arrivals :
    iter 141 269466496786 = 1 ∧ iter 165 2425198471073 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 269466496786 ↔ P 2425198471073 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 164, value 2. -/
theorem cell16_meet : iter 164 269466496786 = iter 164 2425198471073 := by
  decide +kernel
/-- Cell 17 at j = 3569: u = 224419 + 3569*262144 = 935816355, B = 539030220562, arrivals 128/174. -/
theorem cell17_arrivals :
    iter 128 539030220562 = 1 ∧ iter 174 4851271985057 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 539030220562 ↔ P 4851271985057 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 539030220562 = iter 173 4851271985057 := by
  decide +kernel
/-- Cell 18 at j = 3569: u = 93347 + 3569*524288 = 1871277219, B = 1077855678226, arrivals 113/205. -/
theorem cell18_arrivals :
    iter 113 1077855678226 = 1 ∧ iter 205 9700701104033 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1077855678226 ↔ P 9700701104033 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 1077855678226 = iter 204 9700701104033 := by
  decide +kernel
/-- Cell 28 at j = 3569: u = 409824419 + 3569*452984832 = 1617112689827, B = 931456909340434, arrivals 134/237. -/
theorem cell28_arrivals :
    iter 134 931456909340434 = 1 ∧ iter 237 8383112184063905 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 931456909340434 ↔ P 8383112184063905 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 931456909340434 ≠ iter k 8383112184063905 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 4 opposite-parity cells at j = 3569: [1, 3, 12, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 8223634 ≠ iter k 74012705 ∧
    iter k 32898322 ≠ iter k 296084897 ∧
    iter k 16844877586 ≠ iter k 151603898273 ∧
    iter k 931456909340434 ≠ iter k 8383112184063905 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell12_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3569
