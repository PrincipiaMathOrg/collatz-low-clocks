set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3676.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3676, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3676 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3676.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3676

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










/-- Cell 0 at j = 3676: u = 0 + 3676*2 = 7352, B = 4234834, arrivals 57/103. -/
theorem cell0_arrivals :
    iter 57 4234834 = 1 ∧ iter 103 38113505 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4234834 ↔ P 38113505 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 102, value 2. -/
theorem cell0_meet : iter 102 4234834 = iter 102 38113505 := by
  decide +kernel
/-- Cell 1 at j = 3676: u = 1 + 3676*4 = 14705, B = 8470162, arrivals 74/58. -/
theorem cell1_arrivals :
    iter 74 8470162 = 1 ∧ iter 58 76231457 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8470162 ↔ P 76231457 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 73, value 2. -/
theorem cell1_meet : iter 73 8470162 = iter 73 76231457 := by
  decide +kernel
/-- Cell 2 at j = 3676: u = 7 + 3676*8 = 29415, B = 16943122, arrivals 75/102. -/
theorem cell2_arrivals :
    iter 75 16943122 = 1 ∧ iter 102 152488097 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16943122 ↔ P 152488097 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 16943122 ≠ iter k 152488097 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 3676: u = 11 + 3676*16 = 58827, B = 33884434, arrivals 160/179. -/
theorem cell3_arrivals :
    iter 160 33884434 = 1 ∧ iter 179 304959905 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 33884434 ↔ P 304959905 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 33884434 ≠ iter k 304959905 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 3676: u = 19 + 3676*32 = 117651, B = 67767058, arrivals 161/161. -/
theorem cell4_arrivals :
    iter 161 67767058 = 1 ∧ iter 161 609903521 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 67767058 ↔ P 609903521 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 44, value 40295. -/
theorem cell4_meet : iter 44 67767058 = iter 44 609903521 := by
  decide +kernel
/-- Cell 5 at j = 3676: u = 3 + 3676*64 = 235267, B = 135513874, arrivals 116/108. -/
theorem cell5_arrivals :
    iter 116 135513874 = 1 ∧ iter 108 1219624865 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 135513874 ↔ P 1219624865 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 115, value 2. -/
theorem cell5_meet : iter 115 135513874 = iter 115 1219624865 := by
  decide +kernel
/-- Cell 6 at j = 3676: u = 99 + 3676*128 = 470627, B = 271081234, arrivals 125/182. -/
theorem cell6_arrivals :
    iter 125 271081234 = 1 ∧ iter 182 2439731105 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 271081234 ↔ P 2439731105 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 271081234 ≠ iter k 2439731105 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3676: u = 35 + 3676*256 = 941091, B = 542068498, arrivals 137/137. -/
theorem cell7_arrivals :
    iter 137 542068498 = 1 ∧ iter 137 4878616481 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 542068498 ↔ P 4878616481 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 16, value 54268058. -/
theorem cell7_meet : iter 16 542068498 = iter 16 4878616481 := by
  decide +kernel
/-- Cell 8 at j = 3676: u = 419 + 3676*512 = 1882531, B = 1084337938, arrivals 146/184. -/
theorem cell8_arrivals :
    iter 146 1084337938 = 1 ∧ iter 184 9759041441 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1084337938 ↔ P 9759041441 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 183, value 2. -/
theorem cell8_meet : iter 183 1084337938 = iter 183 9759041441 := by
  decide +kernel
/-- Cell 9 at j = 3676: u = 675 + 3676*1024 = 3764899, B = 2168581906, arrivals 128/109. -/
theorem cell9_arrivals :
    iter 128 2168581906 = 1 ∧ iter 109 19517237153 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2168581906 ↔ P 19517237153 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2168581906 ≠ iter k 19517237153 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3676: u = 163 + 3676*2048 = 7528611, B = 4336480018, arrivals 121/148. -/
theorem cell10_arrivals :
    iter 121 4336480018 = 1 ∧ iter 148 39028320161 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4336480018 ↔ P 39028320161 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4336480018 ≠ iter k 39028320161 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3676: u = 1187 + 3676*4096 = 15058083, B = 8673455890, arrivals 133/168. -/
theorem cell11_arrivals :
    iter 133 8673455890 = 1 ∧ iter 168 78061103009 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8673455890 ↔ P 78061103009 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 8673455890 ≠ iter k 78061103009 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 3676: u = 7331 + 3676*8192 = 30121123, B = 17349766930, arrivals 188/272. -/
theorem cell12_arrivals :
    iter 188 17349766930 = 1 ∧ iter 272 156147902369 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 17349766930 ↔ P 156147902369 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 271, value 2. -/
theorem cell12_meet : iter 271 17349766930 = iter 271 156147902369 := by
  decide +kernel
/-- Cell 13 at j = 3676: u = 3235 + 3676*16384 = 60230819, B = 34692951826, arrivals 189/170. -/
theorem cell13_arrivals :
    iter 189 34692951826 = 1 ∧ iter 170 312236566433 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 34692951826 ↔ P 312236566433 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 34692951826 ≠ iter k 312236566433 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 3676: u = 11427 + 3676*32768 = 120466595, B = 69388758802, arrivals 133/133. -/
theorem cell14_arrivals :
    iter 133 69388758802 = 1 ∧ iter 133 624498829217 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 69388758802 ↔ P 624498829217 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 49, value 313308344. -/
theorem cell14_meet : iter 49 69388758802 = iter 49 624498829217 := by
  decide +kernel
/-- Cell 16 at j = 3676: u = 27811 + 3676*131072 = 481848483, B = 277544726290, arrivals 135/192. -/
theorem cell16_arrivals :
    iter 135 277544726290 = 1 ∧ iter 192 2497902536609 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 277544726290 ↔ P 2497902536609 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 277544726290 ≠ iter k 2497902536609 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3676: u = 224419 + 3676*262144 = 963865763, B = 555186679570, arrivals 136/174. -/
theorem cell17_arrivals :
    iter 136 555186679570 = 1 ∧ iter 174 4996680116129 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 555186679570 ↔ P 4996680116129 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 173, value 2. -/
theorem cell17_meet : iter 173 555186679570 = iter 173 4996680116129 := by
  decide +kernel
/-- Cell 18 at j = 3676: u = 93347 + 3676*524288 = 1927376035, B = 1110168596242, arrivals 232/213. -/
theorem cell18_arrivals :
    iter 232 1110168596242 = 1 ∧ iter 213 9991517366177 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1110168596242 ↔ P 9991517366177 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 1110168596242 ≠ iter k 9991517366177 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 3676: u = 409824419 + 3676*452984832 = 1665582066851, B = 959375270506258, arrivals 183/183. -/
theorem cell28_arrivals :
    iter 183 959375270506258 = 1 ∧ iter 183 8634377434556321 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 959375270506258 ↔ P 8634377434556321 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 136, value 113447. -/
theorem cell28_meet : iter 136 959375270506258 = iter 136 8634377434556321 := by
  decide +kernel
/-- The 9 opposite-parity cells at j = 3676: [2, 3, 6, 9, 10, 11, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 16943122 ≠ iter k 152488097 ∧
    iter k 33884434 ≠ iter k 304959905 ∧
    iter k 271081234 ≠ iter k 2439731105 ∧
    iter k 2168581906 ≠ iter k 19517237153 ∧
    iter k 4336480018 ≠ iter k 39028320161 ∧
    iter k 8673455890 ≠ iter k 78061103009 ∧
    iter k 34692951826 ≠ iter k 312236566433 ∧
    iter k 277544726290 ≠ iter k 2497902536609 ∧
    iter k 1110168596242 ≠ iter k 9991517366177 :=
  ⟨cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell9_never_meet k, cell10_never_meet k, cell11_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ3676
