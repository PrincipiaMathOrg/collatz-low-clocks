set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3409.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3409, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3409 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3409.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3409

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










/-- Cell 0 at j = 3409: u = 0 + 3409*2 = 6818, B = 3927250, arrivals 141/182. -/
theorem cell0_arrivals :
    iter 141 3927250 = 1 ∧ iter 182 35345249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3927250 ↔ P 35345249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 3927250 ≠ iter k 35345249 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 3409: u = 1 + 3409*4 = 13637, B = 7854994, arrivals 123/66. -/
theorem cell1_arrivals :
    iter 123 7854994 = 1 ∧ iter 66 70694945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7854994 ↔ P 70694945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 7854994 ≠ iter k 70694945 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 3409: u = 7 + 3409*8 = 27279, B = 15712786, arrivals 86/162. -/
theorem cell2_arrivals :
    iter 86 15712786 = 1 ∧ iter 162 141415073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15712786 ↔ P 141415073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 161, value 2. -/
theorem cell2_meet : iter 161 15712786 = iter 161 141415073 := by
  decide +kernel
/-- Cell 3 at j = 3409: u = 11 + 3409*16 = 54555, B = 31423762, arrivals 71/163. -/
theorem cell3_arrivals :
    iter 71 31423762 = 1 ∧ iter 163 282813857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31423762 ↔ P 282813857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 162, value 2. -/
theorem cell3_meet : iter 162 31423762 = iter 162 282813857 := by
  decide +kernel
/-- Cell 4 at j = 3409: u = 19 + 3409*32 = 109107, B = 62845714, arrivals 88/88. -/
theorem cell4_arrivals :
    iter 88 62845714 = 1 ∧ iter 88 565611425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 62845714 ↔ P 565611425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 27, value 6718691. -/
theorem cell4_meet : iter 27 62845714 = iter 27 565611425 := by
  decide +kernel
/-- Cell 5 at j = 3409: u = 3 + 3409*64 = 218179, B = 125671186, arrivals 192/165. -/
theorem cell5_arrivals :
    iter 192 125671186 = 1 ∧ iter 165 1131040673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 125671186 ↔ P 1131040673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 125671186 ≠ iter k 1131040673 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3409: u = 99 + 3409*128 = 436451, B = 251395858, arrivals 90/90. -/
theorem cell6_arrivals :
    iter 90 251395858 = 1 ∧ iter 90 2262562721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 251395858 ↔ P 2262562721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 22, value 31853216. -/
theorem cell6_meet : iter 22 251395858 = iter 22 2262562721 := by
  decide +kernel
/-- Cell 7 at j = 3409: u = 35 + 3409*256 = 872739, B = 502697746, arrivals 148/148. -/
theorem cell7_arrivals :
    iter 148 502697746 = 1 ∧ iter 148 4524279713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 502697746 ↔ P 4524279713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 75489806. -/
theorem cell7_meet : iter 17 502697746 = iter 17 4524279713 := by
  decide +kernel
/-- Cell 8 at j = 3409: u = 419 + 3409*512 = 1745827, B = 1005596434, arrivals 130/130. -/
theorem cell8_arrivals :
    iter 130 1005596434 = 1 ∧ iter 130 9050367905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1005596434 ↔ P 9050367905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 31, value 20157374. -/
theorem cell8_meet : iter 31 1005596434 = iter 31 9050367905 := by
  decide +kernel
/-- Cell 9 at j = 3409: u = 675 + 3409*1024 = 3491491, B = 2011098898, arrivals 142/131. -/
theorem cell9_arrivals :
    iter 142 2011098898 = 1 ∧ iter 131 18099890081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2011098898 ↔ P 18099890081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2011098898 ≠ iter k 18099890081 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3409: u = 163 + 3409*2048 = 6981795, B = 4021514002, arrivals 189/113. -/
theorem cell10_arrivals :
    iter 189 4021514002 = 1 ∧ iter 113 36193626017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4021514002 ↔ P 36193626017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 188, value 2. -/
theorem cell10_meet : iter 188 4021514002 = iter 188 36193626017 := by
  decide +kernel
/-- Cell 11 at j = 3409: u = 1187 + 3409*4096 = 13964451, B = 8043523858, arrivals 114/114. -/
theorem cell11_arrivals :
    iter 114 8043523858 = 1 ∧ iter 114 72391714721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8043523858 ↔ P 72391714721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 46, value 3587024. -/
theorem cell11_meet : iter 46 8043523858 = iter 46 72391714721 := by
  decide +kernel
/-- Cell 12 at j = 3409: u = 7331 + 3409*8192 = 27933859, B = 16089902866, arrivals 96/199. -/
theorem cell12_arrivals :
    iter 96 16089902866 = 1 ∧ iter 199 144809125793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16089902866 ↔ P 144809125793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16089902866 ≠ iter k 144809125793 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3409: u = 3235 + 3409*16384 = 55856291, B = 32173223698, arrivals 192/143. -/
theorem cell13_arrivals :
    iter 192 32173223698 = 1 ∧ iter 143 289559013281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32173223698 ↔ P 289559013281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 32173223698 ≠ iter k 289559013281 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3409: u = 11427 + 3409*32768 = 111717539, B = 64349302546, arrivals 201/196. -/
theorem cell14_arrivals :
    iter 201 64349302546 = 1 ∧ iter 196 579143722913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64349302546 ↔ P 579143722913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 64349302546 ≠ iter k 579143722913 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 3409: u = 27811 + 3409*131072 = 446852259, B = 257386901266, arrivals 203/203. -/
theorem cell16_arrivals :
    iter 203 257386901266 = 1 ∧ iter 203 2316482111393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 257386901266 ↔ P 2316482111393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 74, value 227243. -/
theorem cell16_meet : iter 74 257386901266 = iter 74 2316482111393 := by
  decide +kernel
/-- Cell 17 at j = 3409: u = 224419 + 3409*262144 = 893873315, B = 514871029522, arrivals 158/185. -/
theorem cell17_arrivals :
    iter 158 514871029522 = 1 ∧ iter 185 4633839265697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 514871029522 ↔ P 4633839265697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 514871029522 ≠ iter k 4633839265697 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3409: u = 93347 + 3409*524288 = 1787391139, B = 1029537296146, arrivals 308/205. -/
theorem cell18_arrivals :
    iter 308 1029537296146 = 1 ∧ iter 205 9265835665313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1029537296146 ↔ P 9265835665313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1029537296146 ≠ iter k 9265835665313 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3409: u = 409824419 + 3409*452984832 = 1544635116707, B = 889709827223314, arrivals 205/205. -/
theorem cell28_arrivals :
    iter 205 889709827223314 = 1 ∧ iter 205 8007388445009825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 889709827223314 ↔ P 8007388445009825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 47, value 66127931867. -/
theorem cell28_meet : iter 47 889709827223314 = iter 47 8007388445009825 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3409: [0, 1, 5, 9, 12, 13, 14, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 3927250 ≠ iter k 35345249 ∧
    iter k 7854994 ≠ iter k 70694945 ∧
    iter k 125671186 ≠ iter k 1131040673 ∧
    iter k 2011098898 ≠ iter k 18099890081 ∧
    iter k 16089902866 ≠ iter k 144809125793 ∧
    iter k 32173223698 ≠ iter k 289559013281 ∧
    iter k 64349302546 ≠ iter k 579143722913 ∧
    iter k 514871029522 ≠ iter k 4633839265697 ∧
    iter k 1029537296146 ≠ iter k 9265835665313 :=
  ⟨cell0_never_meet k, cell1_never_meet k, cell5_never_meet k, cell9_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3409
