set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2276.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2276, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2276 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2276.  For the 6 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2276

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










/-- Cell 0 at j = 2276: u = 0 + 2276*2 = 4552, B = 2622034, arrivals 207/207. -/
theorem cell0_arrivals :
    iter 207 2622034 = 1 ∧ iter 207 23598305 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2622034 ↔ P 23598305 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 76, value 34175. -/
theorem cell0_meet : iter 76 2622034 = iter 76 23598305 := by
  decide +kernel
/-- Cell 1 at j = 2276: u = 1 + 2276*4 = 9105, B = 5244562, arrivals 51/116. -/
theorem cell1_arrivals :
    iter 51 5244562 = 1 ∧ iter 116 47201057 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5244562 ↔ P 47201057 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5244562 ≠ iter k 47201057 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2276: u = 7 + 2276*8 = 18215, B = 10491922, arrivals 106/79. -/
theorem cell2_arrivals :
    iter 106 10491922 = 1 ∧ iter 79 94427297 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10491922 ↔ P 94427297 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 10491922 ≠ iter k 94427297 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2276: u = 11 + 2276*16 = 36427, B = 20982034, arrivals 186/102. -/
theorem cell3_arrivals :
    iter 186 20982034 = 1 ∧ iter 102 188838305 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 20982034 ↔ P 188838305 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 185, value 2. -/
theorem cell3_meet : iter 185 20982034 = iter 185 188838305 := by
  decide +kernel
/-- Cell 4 at j = 2276: u = 19 + 2276*32 = 72851, B = 41962258, arrivals 230/230. -/
theorem cell4_arrivals :
    iter 230 41962258 = 1 ∧ iter 230 377660321 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 41962258 ↔ P 377660321 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 19, value 1575362. -/
theorem cell4_meet : iter 19 41962258 = iter 19 377660321 := by
  decide +kernel
/-- Cell 5 at j = 2276: u = 3 + 2276*64 = 145667, B = 83904274, arrivals 166/136. -/
theorem cell5_arrivals :
    iter 166 83904274 = 1 ∧ iter 136 755138465 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 83904274 ↔ P 755138465 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 165, value 2. -/
theorem cell5_meet : iter 165 83904274 = iter 165 755138465 := by
  decide +kernel
/-- Cell 6 at j = 2276: u = 99 + 2276*128 = 291427, B = 167862034, arrivals 175/175. -/
theorem cell6_arrivals :
    iter 175 167862034 = 1 ∧ iter 175 1510758305 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 167862034 ↔ P 1510758305 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 25, value 2658629. -/
theorem cell6_meet : iter 25 167862034 = iter 25 1510758305 := by
  decide +kernel
/-- Cell 7 at j = 2276: u = 35 + 2276*256 = 582691, B = 335630098, arrivals 106/106. -/
theorem cell7_arrivals :
    iter 106 335630098 = 1 ∧ iter 106 3020670881 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 335630098 ↔ P 3020670881 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 33600908. -/
theorem cell7_meet : iter 16 335630098 = iter 16 3020670881 := by
  decide +kernel
/-- Cell 8 at j = 2276: u = 419 + 2276*512 = 1165731, B = 671461138, arrivals 112/123. -/
theorem cell8_arrivals :
    iter 112 671461138 = 1 ∧ iter 123 6043150241 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 671461138 ↔ P 6043150241 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
theorem cell8_never_meet (k : Nat) :
    iter k 671461138 ≠ iter k 6043150241 :=
  never_meet_of_arrivals cell8_arrivals.1 cell8_arrivals.2 (by decide) k
/-- Cell 9 at j = 2276: u = 675 + 2276*1024 = 2331299, B = 1342828306, arrivals 132/132. -/
theorem cell9_arrivals :
    iter 132 1342828306 = 1 ∧ iter 132 12085454753 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1342828306 ↔ P 12085454753 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 58, value 959222. -/
theorem cell9_meet : iter 58 1342828306 = iter 58 12085454753 := by
  decide +kernel
/-- Cell 10 at j = 2276: u = 163 + 2276*2048 = 4661411, B = 2684972818, arrivals 95/171. -/
theorem cell10_arrivals :
    iter 95 2684972818 = 1 ∧ iter 171 24164755361 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2684972818 ↔ P 24164755361 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 170, value 2. -/
theorem cell10_meet : iter 170 2684972818 = iter 170 24164755361 := by
  decide +kernel
/-- Cell 11 at j = 2276: u = 1187 + 2276*4096 = 9323683, B = 5370441490, arrivals 172/126. -/
theorem cell11_arrivals :
    iter 172 5370441490 = 1 ∧ iter 126 48333973409 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5370441490 ↔ P 48333973409 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 171, value 2. -/
theorem cell11_meet : iter 171 5370441490 = iter 171 48333973409 := by
  decide +kernel
/-- Cell 12 at j = 2276: u = 7331 + 2276*8192 = 18652323, B = 10743738130, arrivals 200/173. -/
theorem cell12_arrivals :
    iter 200 10743738130 = 1 ∧ iter 173 96693643169 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10743738130 ↔ P 96693643169 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10743738130 ≠ iter k 96693643169 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2276: u = 3235 + 2276*16384 = 37293219, B = 21480894226, arrivals 201/220. -/
theorem cell13_arrivals :
    iter 201 21480894226 = 1 ∧ iter 220 193328048033 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21480894226 ↔ P 193328048033 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 21480894226 ≠ iter k 193328048033 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 2276: u = 11427 + 2276*32768 = 74591395, B = 42964643602, arrivals 183/259. -/
theorem cell14_arrivals :
    iter 183 42964643602 = 1 ∧ iter 259 386681792417 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42964643602 ↔ P 386681792417 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 258, value 2. -/
theorem cell14_meet : iter 258 42964643602 = iter 258 386681792417 := by
  decide +kernel
/-- Cell 16 at j = 2276: u = 27811 + 2276*131072 = 298347683, B = 171848265490, arrivals 223/231. -/
theorem cell16_arrivals :
    iter 223 171848265490 = 1 ∧ iter 231 1546634389409 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 171848265490 ↔ P 1546634389409 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 230, value 2. -/
theorem cell16_meet : iter 230 171848265490 = iter 230 1546634389409 := by
  decide +kernel
/-- Cell 17 at j = 2276: u = 224419 + 2276*262144 = 596864163, B = 343793757970, arrivals 178/121. -/
theorem cell17_arrivals :
    iter 178 343793757970 = 1 ∧ iter 121 3094143821729 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 343793757970 ↔ P 3094143821729 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 343793757970 ≠ iter k 3094143821729 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2276: u = 93347 + 2276*524288 = 1193372835, B = 687382753042, arrivals 103/263. -/
theorem cell18_arrivals :
    iter 103 687382753042 = 1 ∧ iter 263 6186444777377 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 687382753042 ↔ P 6186444777377 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 262, value 2. -/
theorem cell18_meet : iter 262 687382753042 = iter 262 6186444777377 := by
  decide +kernel
/-- Cell 28 at j = 2276: u = 409824419 + 2276*452984832 = 1031403302051, B = 594088301981458, arrivals 379/211. -/
theorem cell28_arrivals :
    iter 379 594088301981458 = 1 ∧ iter 211 5346794717833121 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 594088301981458 ↔ P 5346794717833121 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 378, value 2. -/
theorem cell28_meet : iter 378 594088301981458 = iter 378 5346794717833121 := by
  decide +kernel
/-- The 6 opposite-parity cells at j = 2276: [1, 2, 8, 12, 13, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5244562 ≠ iter k 47201057 ∧
    iter k 10491922 ≠ iter k 94427297 ∧
    iter k 671461138 ≠ iter k 6043150241 ∧
    iter k 10743738130 ≠ iter k 96693643169 ∧
    iter k 21480894226 ≠ iter k 193328048033 ∧
    iter k 343793757970 ≠ iter k 3094143821729 :=
  ⟨cell1_never_meet k, cell2_never_meet k, cell8_never_meet k, cell12_never_meet k, cell13_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ2276
