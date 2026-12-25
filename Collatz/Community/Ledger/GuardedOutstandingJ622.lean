set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 622.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 622, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 622 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 622.  For the 11 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ622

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










/-- Cell 0 at j = 622: u = 0 + 622*2 = 1244, B = 716626, arrivals 148/129. -/
theorem cell0_arrivals :
    iter 148 716626 = 1 ∧ iter 129 6449633 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 716626 ↔ P 6449633 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 716626 ≠ iter k 6449633 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 622: u = 1 + 622*4 = 2489, B = 1433746, arrivals 111/111. -/
theorem cell1_arrivals :
    iter 111 1433746 = 1 ∧ iter 111 12903713 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1433746 ↔ P 12903713 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 33, value 2396. -/
theorem cell1_meet : iter 33 1433746 = iter 33 12903713 := by
  decide +kernel
/-- Cell 2 at j = 622: u = 7 + 622*8 = 4983, B = 2870290, arrivals 82/131. -/
theorem cell2_arrivals :
    iter 82 2870290 = 1 ∧ iter 131 25832609 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2870290 ↔ P 25832609 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 2870290 ≠ iter k 25832609 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 622: u = 11 + 622*16 = 9963, B = 5738770, arrivals 281/151. -/
theorem cell3_arrivals :
    iter 281 5738770 = 1 ∧ iter 151 51648929 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5738770 ↔ P 51648929 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 280, value 2. -/
theorem cell3_meet : iter 280 5738770 = iter 280 51648929 := by
  decide +kernel
/-- Cell 4 at j = 622: u = 19 + 622*32 = 19923, B = 11475730, arrivals 57/122. -/
theorem cell4_arrivals :
    iter 57 11475730 = 1 ∧ iter 122 103281569 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11475730 ↔ P 103281569 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 11475730 ≠ iter k 103281569 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 622: u = 3 + 622*64 = 39811, B = 22931218, arrivals 107/85. -/
theorem cell5_arrivals :
    iter 107 22931218 = 1 ∧ iter 85 206380961 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 22931218 ↔ P 206380961 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 106, value 2. -/
theorem cell5_meet : iter 106 22931218 = iter 106 206380961 := by
  decide +kernel
/-- Cell 6 at j = 622: u = 99 + 622*128 = 79715, B = 45915922, arrivals 124/227. -/
theorem cell6_arrivals :
    iter 124 45915922 = 1 ∧ iter 227 413243297 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 45915922 ↔ P 413243297 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 45915922 ≠ iter k 413243297 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 622: u = 35 + 622*256 = 159267, B = 91737874, arrivals 74/136. -/
theorem cell7_arrivals :
    iter 74 91737874 = 1 ∧ iter 136 825640865 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 91737874 ↔ P 825640865 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 135, value 2. -/
theorem cell7_meet : iter 135 91737874 = iter 135 825640865 := by
  decide +kernel
/-- Cell 8 at j = 622: u = 419 + 622*512 = 318883, B = 183676690, arrivals 202/202. -/
theorem cell8_arrivals :
    iter 202 183676690 = 1 ∧ iter 202 1653090209 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 183676690 ↔ P 1653090209 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 19, value 20686961. -/
theorem cell8_meet : iter 19 183676690 = iter 19 1653090209 := by
  decide +kernel
/-- Cell 9 at j = 622: u = 675 + 622*1024 = 637603, B = 367259410, arrivals 127/138. -/
theorem cell9_arrivals :
    iter 127 367259410 = 1 ∧ iter 138 3305334689 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 367259410 ↔ P 3305334689 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 367259410 ≠ iter k 3305334689 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 622: u = 163 + 622*2048 = 1274019, B = 733835026, arrivals 139/174. -/
theorem cell10_arrivals :
    iter 139 733835026 = 1 ∧ iter 174 6604515233 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 733835026 ↔ P 6604515233 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 733835026 ≠ iter k 6604515233 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 622: u = 1187 + 622*4096 = 2548899, B = 1468165906, arrivals 67/148. -/
theorem cell11_arrivals :
    iter 67 1468165906 = 1 ∧ iter 148 13213493153 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1468165906 ↔ P 13213493153 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 1468165906 ≠ iter k 13213493153 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 622: u = 7331 + 622*8192 = 5102755, B = 2939186962, arrivals 168/179. -/
theorem cell12_arrivals :
    iter 168 2939186962 = 1 ∧ iter 179 26452682657 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2939186962 ↔ P 26452682657 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 2939186962 ≠ iter k 26452682657 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 622: u = 3235 + 622*16384 = 10194083, B = 5871791890, arrivals 180/131. -/
theorem cell13_arrivals :
    iter 180 5871791890 = 1 ∧ iter 131 52846127009 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5871791890 ↔ P 52846127009 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 5871791890 ≠ iter k 52846127009 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 622: u = 11427 + 622*32768 = 20393123, B = 11746438930, arrivals 132/235. -/
theorem cell14_arrivals :
    iter 132 11746438930 = 1 ∧ iter 235 105717950369 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 11746438930 ↔ P 105717950369 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
theorem cell14_never_meet (k : Nat) :
    iter k 11746438930 ≠ iter k 105717950369 :=
  never_meet_of_arrivals cell14_arrivals.1 cell14_arrivals.2 (by decide) k
/-- Cell 16 at j = 622: u = 27811 + 622*131072 = 81554595, B = 46975446802, arrivals 134/134. -/
theorem cell16_arrivals :
    iter 134 46975446802 = 1 ∧ iter 134 422779021217 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 46975446802 ↔ P 422779021217 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 46, value 20948780. -/
theorem cell16_meet : iter 46 46975446802 = iter 46 422779021217 := by
  decide +kernel
/-- Cell 17 at j = 622: u = 224419 + 622*262144 = 163277987, B = 94048120594, arrivals 127/238. -/
theorem cell17_arrivals :
    iter 127 94048120594 = 1 ∧ iter 238 846433085345 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 94048120594 ↔ P 846433085345 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 94048120594 ≠ iter k 846433085345 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 622: u = 93347 + 622*524288 = 326200483, B = 187891478290, arrivals 193/193. -/
theorem cell18_arrivals :
    iter 193 187891478290 = 1 ∧ iter 193 1691023304609 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 187891478290 ↔ P 1691023304609 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 59, value 7456457. -/
theorem cell18_meet : iter 59 187891478290 = iter 59 1691023304609 := by
  decide +kernel
/-- Cell 28 at j = 622: u = 409824419 + 622*452984832 = 282166389923, B = 162527840595730, arrivals 187/171. -/
theorem cell28_arrivals :
    iter 187 162527840595730 = 1 ∧ iter 171 1462750565361569 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 162527840595730 ↔ P 1462750565361569 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 186, value 2. -/
theorem cell28_meet : iter 186 162527840595730 = iter 186 1462750565361569 := by
  decide +kernel
/-- The 11 opposite-parity cells at j = 622: [0, 2, 4, 6, 9, 10, 11, 12, 13, 14, 17]. -/
theorem never_meet_cells (k : Nat) :
    iter k 716626 ≠ iter k 6449633 ∧
    iter k 2870290 ≠ iter k 25832609 ∧
    iter k 11475730 ≠ iter k 103281569 ∧
    iter k 45915922 ≠ iter k 413243297 ∧
    iter k 367259410 ≠ iter k 3305334689 ∧
    iter k 733835026 ≠ iter k 6604515233 ∧
    iter k 1468165906 ≠ iter k 13213493153 ∧
    iter k 2939186962 ≠ iter k 26452682657 ∧
    iter k 5871791890 ≠ iter k 52846127009 ∧
    iter k 11746438930 ≠ iter k 105717950369 ∧
    iter k 94048120594 ≠ iter k 846433085345 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell4_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell12_never_meet k, cell13_never_meet k, cell14_never_meet k, cell17_never_meet k⟩

end GuardedOutstandingJ622
