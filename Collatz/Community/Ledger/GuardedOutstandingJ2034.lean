set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2034.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2034, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2034 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2034.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2034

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










/-- Cell 0 at j = 2034: u = 0 + 2034*2 = 4068, B = 2343250, arrivals 199/126. -/
theorem cell0_arrivals :
    iter 199 2343250 = 1 ∧ iter 126 21089249 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2343250 ↔ P 21089249 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 2343250 ≠ iter k 21089249 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 2034: u = 1 + 2034*4 = 8137, B = 4686994, arrivals 127/89. -/
theorem cell1_arrivals :
    iter 127 4686994 = 1 ∧ iter 89 42182945 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4686994 ↔ P 42182945 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 126, value 2. -/
theorem cell1_meet : iter 126 4686994 = iter 126 42182945 := by
  decide +kernel
/-- Cell 2 at j = 2034: u = 7 + 2034*8 = 16279, B = 9376786, arrivals 147/104. -/
theorem cell2_arrivals :
    iter 147 9376786 = 1 ∧ iter 104 84391073 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9376786 ↔ P 84391073 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
theorem cell2_never_meet (k : Nat) :
    iter k 9376786 ≠ iter k 84391073 :=
  never_meet_of_arrivals cell2_arrivals.1 cell2_arrivals.2 (by decide) k
/-- Cell 3 at j = 2034: u = 11 + 2034*16 = 32555, B = 18751762, arrivals 72/91. -/
theorem cell3_arrivals :
    iter 72 18751762 = 1 ∧ iter 91 168765857 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 18751762 ↔ P 168765857 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 18751762 ≠ iter k 168765857 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2034: u = 19 + 2034*32 = 65107, B = 37501714, arrivals 73/203. -/
theorem cell4_arrivals :
    iter 73 37501714 = 1 ∧ iter 203 337515425 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 37501714 ↔ P 337515425 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 202, value 2. -/
theorem cell4_meet : iter 202 37501714 = iter 202 337515425 := by
  decide +kernel
/-- Cell 5 at j = 2034: u = 3 + 2034*64 = 130179, B = 74983186, arrivals 215/139. -/
theorem cell5_arrivals :
    iter 215 74983186 = 1 ∧ iter 139 674848673 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 74983186 ↔ P 674848673 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 214, value 2. -/
theorem cell5_meet : iter 214 74983186 = iter 214 674848673 := by
  decide +kernel
/-- Cell 6 at j = 2034: u = 99 + 2034*128 = 260451, B = 150019858, arrivals 94/205. -/
theorem cell6_arrivals :
    iter 94 150019858 = 1 ∧ iter 205 1350178721 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 150019858 ↔ P 1350178721 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 150019858 ≠ iter k 1350178721 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2034: u = 35 + 2034*256 = 520739, B = 299945746, arrivals 209/209. -/
theorem cell7_arrivals :
    iter 209 299945746 = 1 ∧ iter 209 2699511713 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 299945746 ↔ P 2699511713 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 84, value 412310. -/
theorem cell7_meet : iter 84 299945746 = iter 84 2699511713 := by
  decide +kernel
/-- Cell 8 at j = 2034: u = 419 + 2034*512 = 1041827, B = 600092434, arrivals 126/126. -/
theorem cell8_arrivals :
    iter 126 600092434 = 1 ∧ iter 126 5400831905 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 600092434 ↔ P 5400831905 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 101379944. -/
theorem cell8_meet : iter 20 600092434 = iter 20 5400831905 := by
  decide +kernel
/-- Cell 9 at j = 2034: u = 675 + 2034*1024 = 2083491, B = 1200090898, arrivals 97/97. -/
theorem cell9_arrivals :
    iter 97 1200090898 = 1 ∧ iter 97 10800818081 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1200090898 ↔ P 10800818081 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 26, value 28510877. -/
theorem cell9_meet : iter 26 1200090898 = iter 26 10800818081 := by
  decide +kernel
/-- Cell 10 at j = 2034: u = 163 + 2034*2048 = 4165795, B = 2399498002, arrivals 136/144. -/
theorem cell10_arrivals :
    iter 136 2399498002 = 1 ∧ iter 144 21595482017 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2399498002 ↔ P 21595482017 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 143, value 2. -/
theorem cell10_meet : iter 143 2399498002 = iter 143 21595482017 := by
  decide +kernel
/-- Cell 11 at j = 2034: u = 1187 + 2034*4096 = 8332451, B = 4799491858, arrivals 113/183. -/
theorem cell11_arrivals :
    iter 113 4799491858 = 1 ∧ iter 183 43195426721 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 4799491858 ↔ P 43195426721 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 182, value 2. -/
theorem cell11_meet : iter 182 4799491858 = iter 182 43195426721 := by
  decide +kernel
/-- Cell 12 at j = 2034: u = 7331 + 2034*8192 = 16669859, B = 9601838866, arrivals 176/130. -/
theorem cell12_arrivals :
    iter 176 9601838866 = 1 ∧ iter 130 86416549793 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 9601838866 ↔ P 86416549793 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 175, value 2. -/
theorem cell12_meet : iter 175 9601838866 = iter 175 86416549793 := by
  decide +kernel
/-- Cell 13 at j = 2034: u = 3235 + 2034*16384 = 33328291, B = 19197095698, arrivals 115/215. -/
theorem cell13_arrivals :
    iter 115 19197095698 = 1 ∧ iter 215 172773861281 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 19197095698 ↔ P 172773861281 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 214, value 2. -/
theorem cell13_meet : iter 214 19197095698 = iter 214 172773861281 := by
  decide +kernel
/-- Cell 14 at j = 2034: u = 11427 + 2034*32768 = 66661539, B = 38397046546, arrivals 148/148. -/
theorem cell14_arrivals :
    iter 148 38397046546 = 1 ∧ iter 148 345573418913 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 38397046546 ↔ P 345573418913 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 64, value 3857078. -/
theorem cell14_meet : iter 64 38397046546 = iter 64 345573418913 := by
  decide +kernel
/-- Cell 16 at j = 2034: u = 27811 + 2034*131072 = 266628259, B = 153577877266, arrivals 118/207. -/
theorem cell16_arrivals :
    iter 118 153577877266 = 1 ∧ iter 207 1382200895393 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 153577877266 ↔ P 1382200895393 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 153577877266 ≠ iter k 1382200895393 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 2034: u = 224419 + 2034*262144 = 533425315, B = 307252981522, arrivals 162/349. -/
theorem cell17_arrivals :
    iter 162 307252981522 = 1 ∧ iter 349 2765276833697 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 307252981522 ↔ P 2765276833697 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
theorem cell17_never_meet (k : Nat) :
    iter k 307252981522 ≠ iter k 2765276833697 :=
  never_meet_of_arrivals cell17_arrivals.1 cell17_arrivals.2 (by decide) k
/-- Cell 18 at j = 2034: u = 93347 + 2034*524288 = 1066495139, B = 614301200146, arrivals 236/171. -/
theorem cell18_arrivals :
    iter 236 614301200146 = 1 ∧ iter 171 5528710801313 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 614301200146 ↔ P 5528710801313 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 614301200146 ≠ iter k 5528710801313 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2034: u = 409824419 + 2034*452984832 = 921780972707, B = 530945840279314, arrivals 125/225. -/
theorem cell28_arrivals :
    iter 125 530945840279314 = 1 ∧ iter 225 4778512562513825 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 530945840279314 ↔ P 4778512562513825 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 224, value 2. -/
theorem cell28_meet : iter 224 530945840279314 = iter 224 4778512562513825 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 2034: [0, 2, 3, 6, 16, 17, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 2343250 ≠ iter k 21089249 ∧
    iter k 9376786 ≠ iter k 84391073 ∧
    iter k 18751762 ≠ iter k 168765857 ∧
    iter k 150019858 ≠ iter k 1350178721 ∧
    iter k 153577877266 ≠ iter k 1382200895393 ∧
    iter k 307252981522 ≠ iter k 2765276833697 ∧
    iter k 614301200146 ≠ iter k 5528710801313 :=
  ⟨cell0_never_meet k, cell2_never_meet k, cell3_never_meet k, cell6_never_meet k, cell16_never_meet k, cell17_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ2034
