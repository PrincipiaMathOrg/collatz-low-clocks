set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 2313.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 2313, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 2313 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 2313.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ2313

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










/-- Cell 0 at j = 2313: u = 0 + 2313*2 = 4626, B = 2664658, arrivals 80/80. -/
theorem cell0_arrivals :
    iter 80 2664658 = 1 ∧ iter 80 23981921 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2664658 ↔ P 23981921 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
/-- Cell 0 first equal-clock meeting at clock 29, value 71219. -/
theorem cell0_meet : iter 29 2664658 = iter 29 23981921 := by
  decide +kernel
/-- Cell 1 at j = 2313: u = 1 + 2313*4 = 9253, B = 5329810, arrivals 124/143. -/
theorem cell1_arrivals :
    iter 124 5329810 = 1 ∧ iter 143 47968289 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5329810 ↔ P 47968289 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
theorem cell1_never_meet (k : Nat) :
    iter k 5329810 ≠ iter k 47968289 :=
  never_meet_of_arrivals cell1_arrivals.1 cell1_arrivals.2 (by decide) k
/-- Cell 2 at j = 2313: u = 7 + 2313*8 = 18511, B = 10662418, arrivals 114/114. -/
theorem cell2_arrivals :
    iter 114 10662418 = 1 ∧ iter 114 95961761 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10662418 ↔ P 95961761 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 28, value 189983. -/
theorem cell2_meet : iter 28 10662418 = iter 28 95961761 := by
  decide +kernel
/-- Cell 3 at j = 2313: u = 11 + 2313*16 = 37019, B = 21323026, arrivals 88/83. -/
theorem cell3_arrivals :
    iter 88 21323026 = 1 ∧ iter 83 191907233 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21323026 ↔ P 191907233 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 21323026 ≠ iter k 191907233 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 2313: u = 19 + 2313*32 = 74035, B = 42644242, arrivals 200/116. -/
theorem cell4_arrivals :
    iter 200 42644242 = 1 ∧ iter 116 383798177 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 42644242 ↔ P 383798177 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
/-- Cell 4 first equal-clock meeting at clock 199, value 2. -/
theorem cell4_meet : iter 199 42644242 = iter 199 383798177 := by
  decide +kernel
/-- Cell 5 at j = 2313: u = 3 + 2313*64 = 148035, B = 85268242, arrivals 155/155. -/
theorem cell5_arrivals :
    iter 155 85268242 = 1 ∧ iter 155 767414177 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 85268242 ↔ P 767414177 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 20, value 14405264. -/
theorem cell5_meet : iter 20 85268242 = iter 20 767414177 := by
  decide +kernel
/-- Cell 6 at j = 2313: u = 99 + 2313*128 = 296163, B = 170589970, arrivals 156/175. -/
theorem cell6_arrivals :
    iter 156 170589970 = 1 ∧ iter 175 1535309729 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 170589970 ↔ P 1535309729 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
theorem cell6_never_meet (k : Nat) :
    iter k 170589970 ≠ iter k 1535309729 :=
  never_meet_of_arrivals cell6_arrivals.1 cell6_arrivals.2 (by decide) k
/-- Cell 7 at j = 2313: u = 35 + 2313*256 = 592163, B = 341085970, arrivals 122/122. -/
theorem cell7_arrivals :
    iter 122 341085970 = 1 ∧ iter 122 3069773729 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 341085970 ↔ P 3069773729 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 17, value 51220667. -/
theorem cell7_meet : iter 17 341085970 = iter 17 3069773729 := by
  decide +kernel
/-- Cell 8 at j = 2313: u = 419 + 2313*512 = 1184675, B = 682372882, arrivals 104/104. -/
theorem cell8_arrivals :
    iter 104 682372882 = 1 ∧ iter 104 6141355937 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 682372882 ↔ P 6141355937 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 20, value 38426816. -/
theorem cell8_meet : iter 20 682372882 = iter 20 6141355937 := by
  decide +kernel
/-- Cell 9 at j = 2313: u = 675 + 2313*1024 = 2369187, B = 1364651794, arrivals 105/105. -/
theorem cell9_arrivals :
    iter 105 1364651794 = 1 ∧ iter 105 12281866145 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1364651794 ↔ P 12281866145 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
/-- Cell 9 first equal-clock meeting at clock 21, value 38424170. -/
theorem cell9_meet : iter 21 1364651794 = iter 21 12281866145 := by
  decide +kernel
/-- Cell 10 at j = 2313: u = 163 + 2313*2048 = 4737187, B = 2728619794, arrivals 206/206. -/
theorem cell10_arrivals :
    iter 206 2728619794 = 1 ∧ iter 206 24557578145 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 2728619794 ↔ P 24557578145 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 164, value 1019. -/
theorem cell10_meet : iter 164 2728619794 = iter 164 24557578145 := by
  decide +kernel
/-- Cell 11 at j = 2313: u = 1187 + 2313*4096 = 9475235, B = 5457735442, arrivals 91/142. -/
theorem cell11_arrivals :
    iter 91 5457735442 = 1 ∧ iter 142 49119618977 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 5457735442 ↔ P 49119618977 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
theorem cell11_never_meet (k : Nat) :
    iter k 5457735442 ≠ iter k 49119618977 :=
  never_meet_of_arrivals cell11_arrivals.1 cell11_arrivals.2 (by decide) k
/-- Cell 12 at j = 2313: u = 7331 + 2313*8192 = 18955427, B = 10918326034, arrivals 108/127. -/
theorem cell12_arrivals :
    iter 108 10918326034 = 1 ∧ iter 127 98264934305 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 10918326034 ↔ P 98264934305 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
theorem cell12_never_meet (k : Nat) :
    iter k 10918326034 ≠ iter k 98264934305 :=
  never_meet_of_arrivals cell12_arrivals.1 cell12_arrivals.2 (by decide) k
/-- Cell 13 at j = 2313: u = 3235 + 2313*16384 = 37899427, B = 21830070034, arrivals 163/163. -/
theorem cell13_arrivals :
    iter 163 21830070034 = 1 ∧ iter 163 196470630305 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 21830070034 ↔ P 196470630305 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
/-- Cell 13 first equal-clock meeting at clock 45, value 175232828. -/
theorem cell13_meet : iter 45 21830070034 = iter 45 196470630305 := by
  decide +kernel
/-- Cell 14 at j = 2313: u = 11427 + 2313*32768 = 75803811, B = 43662995218, arrivals 267/275. -/
theorem cell14_arrivals :
    iter 267 43662995218 = 1 ∧ iter 275 392966956961 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 43662995218 ↔ P 392966956961 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 274, value 2. -/
theorem cell14_meet : iter 274 43662995218 = iter 274 392966956961 := by
  decide +kernel
/-- Cell 16 at j = 2313: u = 27811 + 2313*131072 = 303197347, B = 174641671954, arrivals 158/158. -/
theorem cell16_arrivals :
    iter 158 174641671954 = 1 ∧ iter 158 1571775047585 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 174641671954 ↔ P 1571775047585 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
/-- Cell 16 first equal-clock meeting at clock 83, value 2711. -/
theorem cell16_meet : iter 83 174641671954 = iter 83 1571775047585 := by
  decide +kernel
/-- Cell 17 at j = 2313: u = 224419 + 2313*262144 = 606563491, B = 349380570898, arrivals 167/167. -/
theorem cell17_arrivals :
    iter 167 349380570898 = 1 ∧ iter 167 3144425138081 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 349380570898 ↔ P 3144425138081 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 57, value 6162284. -/
theorem cell17_meet : iter 57 349380570898 = iter 57 3144425138081 := by
  decide +kernel
/-- Cell 18 at j = 2313: u = 93347 + 2313*524288 = 1212771491, B = 698556378898, arrivals 133/160. -/
theorem cell18_arrivals :
    iter 133 698556378898 = 1 ∧ iter 160 6287007410081 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 698556378898 ↔ P 6287007410081 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 698556378898 ≠ iter k 6287007410081 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 2313: u = 409824419 + 2313*452984832 = 1048163740835, B = 603742314721042, arrivals 219/138. -/
theorem cell28_arrivals :
    iter 219 603742314721042 = 1 ∧ iter 138 5433680832489377 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 603742314721042 ↔ P 5433680832489377 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
theorem cell28_never_meet (k : Nat) :
    iter k 603742314721042 ≠ iter k 5433680832489377 :=
  never_meet_of_arrivals cell28_arrivals.1 cell28_arrivals.2 (by decide) k
/-- The 7 opposite-parity cells at j = 2313: [1, 3, 6, 11, 12, 18, 28]. -/
theorem never_meet_cells (k : Nat) :
    iter k 5329810 ≠ iter k 47968289 ∧
    iter k 21323026 ≠ iter k 191907233 ∧
    iter k 170589970 ≠ iter k 1535309729 ∧
    iter k 5457735442 ≠ iter k 49119618977 ∧
    iter k 10918326034 ≠ iter k 98264934305 ∧
    iter k 698556378898 ≠ iter k 6287007410081 ∧
    iter k 603742314721042 ≠ iter k 5433680832489377 :=
  ⟨cell1_never_meet k, cell3_never_meet k, cell6_never_meet k, cell11_never_meet k, cell12_never_meet k, cell18_never_meet k, cell28_never_meet k⟩

end GuardedOutstandingJ2313
