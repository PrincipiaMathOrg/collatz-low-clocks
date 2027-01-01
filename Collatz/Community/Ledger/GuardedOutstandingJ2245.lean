set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2245.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2245, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2245 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2245.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2245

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










/-- Cell 0 at j = 2245: u = 0 + 2245*2 = 4490, B = 2586322, arrivals 142/142. -/
theorem cell0_arrivals :
    iter 142 2586322 = 1 ∧ iter 142 23276897 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2586322 ↔ P 23276897 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 26, value 61445. -/
theorem cell0_meet : iter 26 2586322 = iter 26 23276897 := by
  decide +kernel
/-- Cell 1 at j = 2245: u = 1 + 2245*4 = 8981, B = 5173138, arrivals 143/162. -/
theorem cell1_arrivals :
    iter 143 5173138 = 1 ∧ iter 162 46558241 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5173138 ↔ P 46558241 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5173138 ≠ iter k 46558241 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2245: u = 7 + 2245*8 = 17967, B = 10349074, arrivals 152/106. -/
theorem cell2_arrivals :
    iter 152 10349074 = 1 ∧ iter 106 93141665 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10349074 ↔ P 93141665 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 151, value 2. -/
theorem cell2_meet : iter 151 10349074 = iter 151 93141665 := by
  decide +kernel
/-- Cell 3 at j = 2245: u = 11 + 2245*16 = 35931, B = 20696338, arrivals 191/99. -/
theorem cell3_arrivals :
    iter 191 20696338 = 1 ∧ iter 99 186267041 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20696338 ↔ P 186267041 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 190, value 2. -/
theorem cell3_meet : iter 190 20696338 = iter 190 186267041 := by
  decide +kernel
/-- Cell 4 at j = 2245: u = 19 + 2245*32 = 71859, B = 41390866, arrivals 108/146. -/
theorem cell4_arrivals :
    iter 108 41390866 = 1 ∧ iter 146 372517793 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41390866 ↔ P 372517793 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 145, value 2. -/
theorem cell4_meet : iter 145 41390866 = iter 145 372517793 := by
  decide +kernel
/-- Cell 5 at j = 2245: u = 3 + 2245*64 = 143683, B = 82761490, arrivals 231/185. -/
theorem cell5_arrivals :
    iter 231 82761490 = 1 ∧ iter 185 744853409 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 82761490 ↔ P 744853409 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 230, value 2. -/
theorem cell5_meet : iter 230 82761490 = iter 230 744853409 := by
  decide +kernel
/-- Cell 6 at j = 2245: u = 99 + 2245*128 = 287459, B = 165576466, arrivals 110/124. -/
theorem cell6_arrivals :
    iter 110 165576466 = 1 ∧ iter 124 1490188193 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 165576466 ↔ P 1490188193 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 123, value 2. -/
theorem cell6_meet : iter 123 165576466 = iter 123 1490188193 := by
  decide +kernel
/-- Cell 7 at j = 2245: u = 35 + 2245*256 = 574755, B = 331058962, arrivals 214/149. -/
theorem cell7_arrivals :
    iter 214 331058962 = 1 ∧ iter 149 2979530657 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 331058962 ↔ P 2979530657 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 331058962 ≠ iter k 2979530657 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 2245: u = 419 + 2245*512 = 1149859, B = 662318866, arrivals 150/196. -/
theorem cell8_arrivals :
    iter 150 662318866 = 1 ∧ iter 196 5960869793 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 662318866 ↔ P 5960869793 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 195, value 2. -/
theorem cell8_meet : iter 195 662318866 = iter 195 5960869793 := by
  decide +kernel
/-- Cell 9 at j = 2245: u = 675 + 2245*1024 = 2299555, B = 1324543762, arrivals 86/127. -/
theorem cell9_arrivals :
    iter 86 1324543762 = 1 ∧ iter 127 11920893857 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1324543762 ↔ P 11920893857 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 1324543762 ≠ iter k 11920893857 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 2245: u = 163 + 2245*2048 = 4597923, B = 2648403730, arrivals 217/144. -/
theorem cell10_arrivals :
    iter 217 2648403730 = 1 ∧ iter 144 23835633569 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2648403730 ↔ P 23835633569 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 2648403730 ≠ iter k 23835633569 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 2245: u = 1187 + 2245*4096 = 9196707, B = 5297303314, arrivals 191/199. -/
theorem cell11_arrivals :
    iter 191 5297303314 = 1 ∧ iter 199 47675729825 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5297303314 ↔ P 47675729825 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 198, value 2. -/
theorem cell11_meet : iter 198 5297303314 = iter 198 47675729825 := by
  decide +kernel
/-- Cell 12 at j = 2245: u = 7331 + 2245*8192 = 18398371, B = 10597461778, arrivals 200/214. -/
theorem cell12_arrivals :
    iter 200 10597461778 = 1 ∧ iter 214 95377156001 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10597461778 ↔ P 95377156001 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 213, value 2. -/
theorem cell12_meet : iter 213 10597461778 = iter 213 95377156001 := by
  decide +kernel
/-- Cell 13 at j = 2245: u = 3235 + 2245*16384 = 36785315, B = 21188341522, arrivals 117/193. -/
theorem cell13_arrivals :
    iter 117 21188341522 = 1 ∧ iter 193 190695073697 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21188341522 ↔ P 190695073697 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 192, value 2. -/
theorem cell13_meet : iter 192 21188341522 = iter 192 190695073697 := by
  decide +kernel
/-- Cell 14 at j = 2245: u = 11427 + 2245*32768 = 73575587, B = 42379538194, arrivals 194/167. -/
theorem cell14_arrivals :
    iter 194 42379538194 = 1 ∧ iter 167 381415843745 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42379538194 ↔ P 381415843745 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 42379538194 ≠ iter k 381415843745 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 2245: u = 27811 + 2245*131072 = 294284451, B = 169507843858, arrivals 204/120. -/
theorem cell16_arrivals :
    iter 204 169507843858 = 1 ∧ iter 120 1525570594721 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 169507843858 ↔ P 1525570594721 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 203, value 2. -/
theorem cell16_meet : iter 203 169507843858 = iter 203 1525570594721 := by
  decide +kernel
/-- Cell 17 at j = 2245: u = 224419 + 2245*262144 = 588737699, B = 339112914706, arrivals 113/205. -/
theorem cell17_arrivals :
    iter 113 339112914706 = 1 ∧ iter 205 3052016232353 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 339112914706 ↔ P 3052016232353 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 204, value 2. -/
theorem cell17_meet : iter 204 339112914706 = iter 204 3052016232353 := by
  decide +kernel
/-- Cell 18 at j = 2245: u = 93347 + 2245*524288 = 1177119907, B = 678021066514, arrivals 133/290. -/
theorem cell18_arrivals :
    iter 133 678021066514 = 1 ∧ iter 290 6102189598625 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 678021066514 ↔ P 6102189598625 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 678021066514 ≠ iter k 6102189598625 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2245: u = 409824419 + 2245*452984832 = 1017360772259, B = 585999804821266, arrivals 141/141. -/
theorem cell28_arrivals :
    iter 141 585999804821266 = 1 ∧ iter 141 5273998243391393 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 585999804821266 ↔ P 5273998243391393 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 72, value 76647269. -/
theorem cell28_meet : iter 72 585999804821266 = iter 72 5273998243391393 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2245: [1, 7, 9, 10, 14, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5173138 ≠ iter k 46558241 ∧
    iter k 331058962 ≠ iter k 2979530657 ∧
    iter k 1324543762 ≠ iter k 11920893857 ∧
    iter k 2648403730 ≠ iter k 23835633569 ∧
    iter k 42379538194 ≠ iter k 381415843745 ∧
    iter k 678021066514 ≠ iter k 6102189598625 :=
  ⟨cell1_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell14_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2245
