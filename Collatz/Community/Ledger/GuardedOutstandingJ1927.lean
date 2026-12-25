set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 1927.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 1927, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 1927 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 1927.  For the 4 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ1927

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










/-- Cell 0 at j = 1927: u = 0 + 1927*2 = 3854, B = 2219986, arrivals 110/110. -/
theorem cell0_arrivals :
    iter 110 2219986 = 1 ∧ iter 110 19979873 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2219986 ↔ P 19979873 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 19, value 250031. -/
theorem cell0_meet : iter 19 2219986 = iter 19 19979873 := by
  decide +kernel
/-- Cell 1 at j = 1927: u = 1 + 1927*4 = 7709, B = 4440466, arrivals 92/184. -/
theorem cell1_arrivals :
    iter 92 4440466 = 1 ∧ iter 184 39964193 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4440466 ↔ P 39964193 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 183, value 2. -/
theorem cell1_meet : iter 183 4440466 = iter 183 39964193 := by
  decide +kernel
/-- Cell 2 at j = 1927: u = 7 + 1927*8 = 15423, B = 8883730, arrivals 85/85. -/
theorem cell2_arrivals :
    iter 85 8883730 = 1 ∧ iter 85 79953569 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8883730 ↔ P 79953569 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 23, value 1688426. -/
theorem cell2_meet : iter 23 8883730 = iter 23 79953569 := by
  decide +kernel
/-- Cell 3 at j = 1927: u = 11 + 1927*16 = 30843, B = 17765650, arrivals 97/83. -/
theorem cell3_arrivals :
    iter 97 17765650 = 1 ∧ iter 83 159890849 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17765650 ↔ P 159890849 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 96, value 2. -/
theorem cell3_meet : iter 96 17765650 = iter 96 159890849 := by
  decide +kernel
/-- Cell 4 at j = 1927: u = 19 + 1927*32 = 61683, B = 35529490, arrivals 84/225. -/
theorem cell4_arrivals :
    iter 84 35529490 = 1 ∧ iter 225 319765409 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 35529490 ↔ P 319765409 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 35529490 ≠ iter k 319765409 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 1927: u = 3 + 1927*64 = 123331, B = 71038738, arrivals 188/115. -/
theorem cell5_arrivals :
    iter 188 71038738 = 1 ∧ iter 115 639348641 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 71038738 ↔ P 639348641 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 71038738 ≠ iter k 639348641 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 1927: u = 99 + 1927*128 = 246755, B = 142130962, arrivals 86/100. -/
theorem cell6_arrivals :
    iter 86 142130962 = 1 ∧ iter 100 1279178657 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 142130962 ↔ P 1279178657 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 99, value 2. -/
theorem cell6_meet : iter 99 142130962 = iter 99 1279178657 := by
  decide +kernel
/-- Cell 7 at j = 1927: u = 35 + 1927*256 = 493347, B = 284167954, arrivals 217/117. -/
theorem cell7_arrivals :
    iter 217 284167954 = 1 ∧ iter 117 2557511585 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 284167954 ↔ P 2557511585 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 216, value 2. -/
theorem cell7_meet : iter 216 284167954 = iter 216 2557511585 := by
  decide +kernel
/-- Cell 8 at j = 1927: u = 419 + 1927*512 = 987043, B = 568536850, arrivals 88/126. -/
theorem cell8_arrivals :
    iter 88 568536850 = 1 ∧ iter 126 5116831649 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 568536850 ↔ P 5116831649 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 125, value 2. -/
theorem cell8_meet : iter 125 568536850 = iter 125 5116831649 := by
  decide +kernel
/-- Cell 9 at j = 1927: u = 675 + 1927*1024 = 1973923, B = 1136979730, arrivals 157/119. -/
theorem cell9_arrivals :
    iter 157 1136979730 = 1 ∧ iter 119 10232817569 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1136979730 ↔ P 10232817569 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 156, value 2. -/
theorem cell9_meet : iter 156 1136979730 = iter 156 10232817569 := by
  decide +kernel
/-- Cell 10 at j = 1927: u = 163 + 1927*2048 = 3946659, B = 2273275666, arrivals 193/109. -/
theorem cell10_arrivals :
    iter 193 2273275666 = 1 ∧ iter 109 20459480993 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2273275666 ↔ P 20459480993 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 192, value 2. -/
theorem cell10_meet : iter 192 2273275666 = iter 192 20459480993 := by
  decide +kernel
/-- Cell 11 at j = 1927: u = 1187 + 1927*4096 = 7894179, B = 4547047186, arrivals 121/121. -/
theorem cell11_arrivals :
    iter 121 4547047186 = 1 ∧ iter 121 40923424673 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4547047186 ↔ P 40923424673 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 63, value 11279. -/
theorem cell11_meet : iter 63 4547047186 = iter 63 40923424673 := by
  decide +kernel
/-- Cell 12 at j = 1927: u = 7331 + 1927*8192 = 15793315, B = 9096949522, arrivals 122/106. -/
theorem cell12_arrivals :
    iter 122 9096949522 = 1 ∧ iter 106 81872545697 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9096949522 ↔ P 81872545697 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 121, value 2. -/
theorem cell12_meet : iter 121 9096949522 = iter 121 81872545697 := by
  decide +kernel
/-- Cell 13 at j = 1927: u = 3235 + 1927*16384 = 31575203, B = 18187317010, arrivals 158/288. -/
theorem cell13_arrivals :
    iter 158 18187317010 = 1 ∧ iter 288 163685853089 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18187317010 ↔ P 163685853089 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 287, value 2. -/
theorem cell13_meet : iter 287 18187317010 = iter 287 163685853089 := by
  decide +kernel
/-- Cell 14 at j = 1927: u = 11427 + 1927*32768 = 63155363, B = 36377489170, arrivals 108/159. -/
theorem cell14_arrivals :
    iter 108 36377489170 = 1 ∧ iter 159 327397402529 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 36377489170 ↔ P 327397402529 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 36377489170 ≠ iter k 327397402529 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 1927: u = 27811 + 1927*131072 = 252603555, B = 145499647762, arrivals 180/180. -/
theorem cell16_arrivals :
    iter 180 145499647762 = 1 ∧ iter 180 1309496829857 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 145499647762 ↔ P 1309496829857 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 31, value 324063146. -/
theorem cell16_meet : iter 31 145499647762 = iter 31 1309496829857 := by
  decide +kernel
/-- Cell 17 at j = 1927: u = 224419 + 1927*262144 = 505375907, B = 291096522514, arrivals 227/227. -/
theorem cell17_arrivals :
    iter 227 291096522514 = 1 ∧ iter 227 2619868702625 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 291096522514 ↔ P 2619868702625 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 52, value 18255233. -/
theorem cell17_meet : iter 52 291096522514 = iter 52 2619868702625 := by
  decide +kernel
/-- Cell 18 at j = 1927: u = 93347 + 1927*524288 = 1010396323, B = 581988282130, arrivals 128/201. -/
theorem cell18_arrivals :
    iter 128 581988282130 = 1 ∧ iter 201 5237894539169 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 581988282130 ↔ P 5237894539169 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 581988282130 ≠ iter k 5237894539169 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 1927: u = 409824419 + 1927*452984832 = 873311595683, B = 503027479113490, arrivals 233/233. -/
theorem cell28_arrivals :
    iter 233 503027479113490 = 1 ∧ iter 233 4527247312021409 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 503027479113490 ↔ P 4527247312021409 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 209, value 692. -/
theorem cell28_meet : iter 209 503027479113490 = iter 209 4527247312021409 := by
  decide +kernel
/-- The 4 opposite-parity cells at j = 1927: [4, 5, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 35529490 ≠ iter k 319765409 ∧
    iter k 71038738 ≠ iter k 639348641 ∧
    iter k 36377489170 ≠ iter k 327397402529 ∧
    iter k 581988282130 ≠ iter k 5237894539169 :=
  ⟨cell4_never_meet k, cell5_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ1927
