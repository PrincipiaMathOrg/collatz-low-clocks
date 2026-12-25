set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2592.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2592, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2592 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2592.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2592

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










/-- Cell 0 at j = 2592: u = 0 + 2592*2 = 5184, B = 2986066, arrivals 82/82. -/
theorem cell0_arrivals :
    iter 82 2986066 = 1 ∧ iter 82 26874593 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2986066 ↔ P 26874593 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 41, value 1150544. -/
theorem cell0_meet : iter 41 2986066 = iter 41 26874593 := by
  decide +kernel
/-- Cell 1 at j = 2592: u = 1 + 2592*4 = 10369, B = 5972626, arrivals 64/121. -/
theorem cell1_arrivals :
    iter 64 5972626 = 1 ∧ iter 121 53753633 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5972626 ↔ P 53753633 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5972626 ≠ iter k 53753633 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2592: u = 7 + 2592*8 = 20743, B = 11948050, arrivals 187/84. -/
theorem cell2_arrivals :
    iter 187 11948050 = 1 ∧ iter 84 107532449 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11948050 ↔ P 107532449 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 11948050 ≠ iter k 107532449 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2592: u = 11 + 2592*16 = 41483, B = 23894290, arrivals 169/142. -/
theorem cell3_arrivals :
    iter 169 23894290 = 1 ∧ iter 142 215048609 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 23894290 ↔ P 215048609 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 23894290 ≠ iter k 215048609 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2592: u = 19 + 2592*32 = 82963, B = 47786770, arrivals 116/189. -/
theorem cell4_arrivals :
    iter 116 47786770 = 1 ∧ iter 189 430080929 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 47786770 ↔ P 430080929 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 47786770 ≠ iter k 430080929 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 2592: u = 3 + 2592*64 = 165891, B = 95553298, arrivals 117/117. -/
theorem cell5_arrivals :
    iter 117 95553298 = 1 ∧ iter 117 859979681 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 95553298 ↔ P 859979681 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 21, value 24214241. -/
theorem cell5_meet : iter 21 95553298 = iter 21 859979681 := by
  decide +kernel
/-- Cell 6 at j = 2592: u = 99 + 2592*128 = 331875, B = 191160082, arrivals 145/107. -/
theorem cell6_arrivals :
    iter 145 191160082 = 1 ∧ iter 107 1720440737 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 191160082 ↔ P 1720440737 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 144, value 2. -/
theorem cell6_meet : iter 144 191160082 = iter 144 1720440737 := by
  decide +kernel
/-- Cell 7 at j = 2592: u = 35 + 2592*256 = 663587, B = 382226194, arrivals 108/108. -/
theorem cell7_arrivals :
    iter 108 382226194 = 1 ∧ iter 108 3440035745 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 382226194 ↔ P 3440035745 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 38265779. -/
theorem cell7_meet : iter 16 382226194 = iter 16 3440035745 := by
  decide +kernel
/-- Cell 8 at j = 2592: u = 419 + 2592*512 = 1327523, B = 764653330, arrivals 193/193. -/
theorem cell8_arrivals :
    iter 193 764653330 = 1 ∧ iter 193 6881879969 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 764653330 ↔ P 6881879969 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 18, value 57413756. -/
theorem cell8_meet : iter 18 764653330 = iter 18 6881879969 := by
  decide +kernel
/-- Cell 9 at j = 2592: u = 675 + 2592*1024 = 2654883, B = 1529212690, arrivals 251/297. -/
theorem cell9_arrivals :
    iter 251 1529212690 = 1 ∧ iter 297 13762914209 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1529212690 ↔ P 13762914209 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 296, value 2. -/
theorem cell9_meet : iter 296 1529212690 = iter 296 13762914209 := by
  decide +kernel
/-- Cell 10 at j = 2592: u = 163 + 2592*2048 = 5308579, B = 3057741586, arrivals 111/119. -/
theorem cell10_arrivals :
    iter 111 3057741586 = 1 ∧ iter 119 27519674273 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3057741586 ↔ P 27519674273 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 118, value 2. -/
theorem cell10_meet : iter 118 3057741586 = iter 118 27519674273 := by
  decide +kernel
/-- Cell 11 at j = 2592: u = 1187 + 2592*4096 = 10618019, B = 6115979026, arrivals 172/172. -/
theorem cell11_arrivals :
    iter 172 6115979026 = 1 ∧ iter 172 55043811233 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6115979026 ↔ P 55043811233 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 37, value 17240060. -/
theorem cell11_meet : iter 37 6115979026 = iter 37 55043811233 := by
  decide +kernel
/-- Cell 12 at j = 2592: u = 7331 + 2592*8192 = 21240995, B = 12234813202, arrivals 94/173. -/
theorem cell12_arrivals :
    iter 94 12234813202 = 1 ∧ iter 173 110113318817 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 12234813202 ↔ P 110113318817 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 12234813202 ≠ iter k 110113318817 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2592: u = 3235 + 2592*16384 = 42470563, B = 24463044370, arrivals 190/179. -/
theorem cell13_arrivals :
    iter 190 24463044370 = 1 ∧ iter 179 220167399329 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 24463044370 ↔ P 220167399329 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 24463044370 ≠ iter k 220167399329 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2592: u = 11427 + 2592*32768 = 84946083, B = 48928943890, arrivals 153/153. -/
theorem cell14_arrivals :
    iter 153 48928943890 = 1 ∧ iter 153 440360495009 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 48928943890 ↔ P 440360495009 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 54, value 767108. -/
theorem cell14_meet : iter 54 48928943890 = iter 54 440360495009 := by
  decide +kernel
/-- Cell 16 at j = 2592: u = 27811 + 2592*131072 = 339766435, B = 195705466642, arrivals 163/155. -/
theorem cell16_arrivals :
    iter 163 195705466642 = 1 ∧ iter 155 1761349199777 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 195705466642 ↔ P 1761349199777 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 162, value 2. -/
theorem cell16_meet : iter 162 195705466642 = iter 162 1761349199777 := by
  decide +kernel
/-- Cell 17 at j = 2592: u = 224419 + 2592*262144 = 679701667, B = 391508160274, arrivals 137/202. -/
theorem cell17_arrivals :
    iter 137 391508160274 = 1 ∧ iter 202 3523573442465 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 391508160274 ↔ P 3523573442465 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 391508160274 ≠ iter k 3523573442465 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2592: u = 93347 + 2592*524288 = 1359047843, B = 782811557650, arrivals 130/130. -/
theorem cell18_arrivals :
    iter 130 782811557650 = 1 ∧ iter 130 7045304018849 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 782811557650 ↔ P 7045304018849 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 64, value 2912420. -/
theorem cell18_meet : iter 64 782811557650 = iter 64 7045304018849 := by
  decide +kernel
/-- Cell 28 at j = 2592: u = 409824419 + 2592*452984832 = 1174546508963, B = 676538789162770, arrivals 208/208. -/
theorem cell28_arrivals :
    iter 208 676538789162770 = 1 ∧ iter 208 6088849102464929 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 676538789162770 ↔ P 6088849102464929 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 45, value 67045246418. -/
theorem cell28_meet : iter 45 676538789162770 = iter 45 6088849102464929 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2592: [1, 2, 3, 4, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5972626 ≠ iter k 53753633 ∧
    iter k 11948050 ≠ iter k 107532449 ∧
    iter k 23894290 ≠ iter k 215048609 ∧
    iter k 47786770 ≠ iter k 430080929 ∧
    iter k 12234813202 ≠ iter k 110113318817 ∧
    iter k 24463044370 ≠ iter k 220167399329 ∧
    iter k 391508160274 ≠ iter k 3523573442465 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell3_never_meet k, cell4_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2592
