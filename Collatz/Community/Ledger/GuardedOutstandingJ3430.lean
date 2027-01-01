set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 3430.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 3430, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 3430 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 3430.  For the 9 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ3430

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










/-- Cell 0 at j = 3430: u = 0 + 3430*2 = 6860, B = 3951442, arrivals 130/84. -/
theorem cell0_arrivals :
    iter 130 3951442 = 1 ∧ iter 84 35562977 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3951442 ↔ P 35562977 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 129, value 2. -/
theorem cell0_meet : iter 129 3951442 = iter 129 35562977 := by
  decide +kernel
/-- Cell 1 at j = 3430: u = 1 + 3430*4 = 13721, B = 7903378, arrivals 99/123. -/
theorem cell1_arrivals :
    iter 99 7903378 = 1 ∧ iter 123 71130401 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 7903378 ↔ P 71130401 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 122, value 2. -/
theorem cell1_meet : iter 122 7903378 = iter 122 71130401 := by
  decide +kernel
/-- Cell 2 at j = 3430: u = 7 + 3430*8 = 27447, B = 15809554, arrivals 86/116. -/
theorem cell2_arrivals :
    iter 86 15809554 = 1 ∧ iter 116 142285985 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 15809554 ↔ P 142285985 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 115, value 2. -/
theorem cell2_meet : iter 115 15809554 = iter 115 142285985 := by
  decide +kernel
/-- Cell 3 at j = 3430: u = 11 + 3430*16 = 54891, B = 31617298, arrivals 133/117. -/
theorem cell3_arrivals :
    iter 133 31617298 = 1 ∧ iter 117 284555681 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 31617298 ↔ P 284555681 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
/-- Cell 3 first equal-clock meeting at clock 132, value 2. -/
theorem cell3_meet : iter 132 31617298 = iter 132 284555681 := by
  decide +kernel
/-- Cell 4 at j = 3430: u = 19 + 3430*32 = 109779, B = 63232786, arrivals 118/118. -/
theorem cell4_arrivals :
    iter 118 63232786 = 1 ∧ iter 118 569095073 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 63232786 ↔ P 569095073 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 60, value 33878. -/
theorem cell4_meet : iter 60 63232786 = iter 60 569095073 := by
  decide +kernel
/-- Cell 5 at j = 3430: u = 3 + 3430*64 = 219523, B = 126445330, arrivals 154/89. -/
theorem cell5_arrivals :
    iter 154 126445330 = 1 ∧ iter 89 1138007969 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 126445330 ↔ P 1138007969 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
theorem cell5_never_meet (k : Nat) :
    iter k 126445330 ≠ iter k 1138007969 :=
  never_meet_of_arrivals cell5_arrivals.1 cell5_arrivals.2 (by decide) k
/-- Cell 6 at j = 3430: u = 99 + 3430*128 = 439139, B = 252944146, arrivals 104/201. -/
theorem cell6_arrivals :
    iter 104 252944146 = 1 ∧ iter 201 2276497313 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 252944146 ↔ P 2276497313 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 252944146 ≠ iter k 2276497313 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 3430: u = 35 + 3430*256 = 878115, B = 505794322, arrivals 159/72. -/
theorem cell7_arrivals :
    iter 159 505794322 = 1 ∧ iter 72 4552148897 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 505794322 ↔ P 4552148897 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
theorem cell7_never_meet (k : Nat) :
    iter k 505794322 ≠ iter k 4552148897 :=
  never_meet_of_arrivals cell7_arrivals.1 cell7_arrivals.2 (by decide) k
/-- Cell 8 at j = 3430: u = 419 + 3430*512 = 1756579, B = 1011789586, arrivals 106/138. -/
theorem cell8_arrivals :
    iter 106 1011789586 = 1 ∧ iter 138 9106106273 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1011789586 ↔ P 9106106273 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 137, value 2. -/
theorem cell8_meet : iter 137 1011789586 = iter 137 9106106273 := by
  decide +kernel
/-- Cell 9 at j = 3430: u = 675 + 3430*1024 = 3512995, B = 2023485202, arrivals 161/242. -/
theorem cell9_arrivals :
    iter 161 2023485202 = 1 ∧ iter 242 18211366817 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2023485202 ↔ P 18211366817 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 2023485202 ≠ iter k 18211366817 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 3430: u = 163 + 3430*2048 = 7024803, B = 4046286610, arrivals 151/140. -/
theorem cell10_arrivals :
    iter 151 4046286610 = 1 ∧ iter 140 36416579489 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4046286610 ↔ P 36416579489 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
theorem cell10_never_meet (k : Nat) :
    iter k 4046286610 ≠ iter k 36416579489 :=
  never_meet_of_arrivals cell10_arrivals.1 cell10_arrivals.2 (by decide) k
/-- Cell 11 at j = 3430: u = 1187 + 3430*4096 = 14050467, B = 8093069074, arrivals 109/209. -/
theorem cell11_arrivals :
    iter 109 8093069074 = 1 ∧ iter 209 72837621665 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 8093069074 ↔ P 72837621665 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 208, value 2. -/
theorem cell11_meet : iter 208 8093069074 = iter 208 72837621665 := by
  decide +kernel
/-- Cell 12 at j = 3430: u = 7331 + 3430*8192 = 28105891, B = 16188993298, arrivals 180/161. -/
theorem cell12_arrivals :
    iter 180 16188993298 = 1 ∧ iter 161 145700939681 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 16188993298 ↔ P 145700939681 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 16188993298 ≠ iter k 145700939681 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 3430: u = 3235 + 3430*16384 = 56200355, B = 32371404562, arrivals 200/200. -/
theorem cell13_arrivals :
    iter 200 32371404562 = 1 ∧ iter 200 291342641057 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 32371404562 ↔ P 291342641057 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 67, value 1219421. -/
theorem cell13_meet : iter 67 32371404562 = iter 67 291342641057 := by
  decide +kernel
/-- Cell 14 at j = 3430: u = 11427 + 3430*32768 = 112405667, B = 64745664274, arrivals 163/163. -/
theorem cell14_arrivals :
    iter 163 64745664274 = 1 ∧ iter 163 582710978465 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 64745664274 ↔ P 582710978465 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 45, value 19248959. -/
theorem cell14_meet : iter 45 64745664274 = iter 45 582710978465 := by
  decide +kernel
/-- Cell 16 at j = 3430: u = 27811 + 3430*131072 = 449604771, B = 258972348178, arrivals 203/184. -/
theorem cell16_arrivals :
    iter 203 258972348178 = 1 ∧ iter 184 2330751133601 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 258972348178 ↔ P 2330751133601 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 258972348178 ≠ iter k 2330751133601 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 3430: u = 224419 + 3430*262144 = 899378339, B = 518041923346, arrivals 147/242. -/
theorem cell17_arrivals :
    iter 147 518041923346 = 1 ∧ iter 242 4662377310113 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 518041923346 ↔ P 4662377310113 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 518041923346 ≠ iter k 4662377310113 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 3430: u = 93347 + 3430*524288 = 1798401187, B = 1035879083794, arrivals 167/205. -/
theorem cell18_arrivals :
    iter 167 1035879083794 = 1 ∧ iter 205 9322911754145 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1035879083794 ↔ P 9322911754145 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
/-- Cell 18 first equal-clock meeting at clock 204, value 2. -/
theorem cell18_meet : iter 204 1035879083794 = iter 204 9322911754145 := by
  decide +kernel
/-- Cell 28 at j = 3430: u = 409824419 + 3430*452984832 = 1554147798179, B = 895189131751186, arrivals 221/248. -/
theorem cell28_arrivals :
    iter 221 895189131751186 = 1 ∧ iter 248 8056702185760673 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 895189131751186 ↔ P 8056702185760673 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 895189131751186 ≠ iter k 8056702185760673 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 9 opposite-parity cells at j = 3430: [5, 6, 7, 9, 10, 12, 16, 17, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 126445330 ≠ iter k 1138007969 ∧
    iter k 252944146 ≠ iter k 2276497313 ∧
    iter k 505794322 ≠ iter k 4552148897 ∧
    iter k 2023485202 ≠ iter k 18211366817 ∧
    iter k 4046286610 ≠ iter k 36416579489 ∧
    iter k 16188993298 ≠ iter k 145700939681 ∧
    iter k 258972348178 ≠ iter k 2330751133601 ∧
    iter k 518041923346 ≠ iter k 4662377310113 ∧
    iter k 895189131751186 ≠ iter k 8056702185760673 :=
  ⟨cell5_never_meet k, cell6_never_meet k, cell7_never_meet k, cell9_never_meet k, cell10_never_meet k, cell12_never_meet k, cell16_never_meet k, cell17_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ3430
