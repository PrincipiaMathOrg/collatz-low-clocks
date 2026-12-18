set_option maxRecDepth 10000
/- Guarded Height-1 outstanding cells at cofactor j = 354.

Source table: n-9e1770b73d (19 outstanding Fin34 indices
0-14, 16, 17, 18, 28; buyer B = 82 + 576*u at j = 354, companion 9*B - 1).
Arm relations for general j were formalized separately
(GuardedOutstandingArms / GuardedDeepTileArms); this file is the
j = 354 pointwise slice only.

For every one of the 19 cells both arms reach 1 (exact arrival clocks
below), so under an explicit shortcut-invariance hypothesis `hinv`
the comparison P B <-> P (9*B - 1) holds at j = 354.  For the 7 cells
whose arrival clocks have opposite parity the arms never meet at
equal clocks, at any clock: after arrival they cycle 1, 2, 1, 2, ...
out of phase.  This does not close any cell for general j, Guarded
40/40, either callback, or Collatz. -/

namespace GuardedOutstandingJ354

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










/-- Cell 0 at j = 354: u = 0 + 354*2 = 708, B = 407890, arrivals 133/114. -/
theorem cell0_arrivals :
    iter 133 407890 = 1 ∧ iter 114 3671009 = 1 := by
  constructor <;> decide +kernel

theorem cell0_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 407890 ↔ P 3671009 :=
  q_of_arrivals hinv cell0_arrivals.1 cell0_arrivals.2
theorem cell0_never_meet (k : Nat) :
    iter k 407890 ≠ iter k 3671009 :=
  never_meet_of_arrivals cell0_arrivals.1 cell0_arrivals.2 (by decide) k
/-- Cell 1 at j = 354: u = 1 + 354*4 = 1417, B = 816274, arrivals 61/77. -/
theorem cell1_arrivals :
    iter 61 816274 = 1 ∧ iter 77 7346465 = 1 := by
  constructor <;> decide +kernel

theorem cell1_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 816274 ↔ P 7346465 :=
  q_of_arrivals hinv cell1_arrivals.1 cell1_arrivals.2
/-- Cell 1 first equal-clock meeting at clock 76, value 2. -/
theorem cell1_meet : iter 76 816274 = iter 76 7346465 := by
  decide +kernel
/-- Cell 2 at j = 354: u = 7 + 354*8 = 2839, B = 1635346, arrivals 116/200. -/
theorem cell2_arrivals :
    iter 116 1635346 = 1 ∧ iter 200 14718113 = 1 := by
  constructor <;> decide +kernel

theorem cell2_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1635346 ↔ P 14718113 :=
  q_of_arrivals hinv cell2_arrivals.1 cell2_arrivals.2
/-- Cell 2 first equal-clock meeting at clock 199, value 2. -/
theorem cell2_meet : iter 199 1635346 = iter 199 14718113 := by
  decide +kernel
/-- Cell 3 at j = 354: u = 11 + 354*16 = 5675, B = 3268882, arrivals 155/136. -/
theorem cell3_arrivals :
    iter 155 3268882 = 1 ∧ iter 136 29419937 = 1 := by
  constructor <;> decide +kernel

theorem cell3_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3268882 ↔ P 29419937 :=
  q_of_arrivals hinv cell3_arrivals.1 cell3_arrivals.2
theorem cell3_never_meet (k : Nat) :
    iter k 3268882 ≠ iter k 29419937 :=
  never_meet_of_arrivals cell3_arrivals.1 cell3_arrivals.2 (by decide) k
/-- Cell 4 at j = 354: u = 19 + 354*32 = 11347, B = 6535954, arrivals 202/145. -/
theorem cell4_arrivals :
    iter 202 6535954 = 1 ∧ iter 145 58823585 = 1 := by
  constructor <;> decide +kernel

theorem cell4_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6535954 ↔ P 58823585 :=
  q_of_arrivals hinv cell4_arrivals.1 cell4_arrivals.2
theorem cell4_never_meet (k : Nat) :
    iter k 6535954 ≠ iter k 58823585 :=
  never_meet_of_arrivals cell4_arrivals.1 cell4_arrivals.2 (by decide) k
/-- Cell 5 at j = 354: u = 3 + 354*64 = 22659, B = 13051666, arrivals 157/157. -/
theorem cell5_arrivals :
    iter 157 13051666 = 1 ∧ iter 157 117464993 = 1 := by
  constructor <;> decide +kernel

theorem cell5_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 13051666 ↔ P 117464993 :=
  q_of_arrivals hinv cell5_arrivals.1 cell5_arrivals.2
/-- Cell 5 first equal-clock meeting at clock 23, value 826859. -/
theorem cell5_meet : iter 23 13051666 = iter 23 117464993 := by
  decide +kernel
/-- Cell 6 at j = 354: u = 99 + 354*128 = 45411, B = 26156818, arrivals 120/120. -/
theorem cell6_arrivals :
    iter 120 26156818 = 1 ∧ iter 120 235411361 = 1 := by
  constructor <;> decide +kernel

theorem cell6_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26156818 ↔ P 235411361 :=
  q_of_arrivals hinv cell6_arrivals.1 cell6_arrivals.2
/-- Cell 6 first equal-clock meeting at clock 55, value 49826. -/
theorem cell6_meet : iter 55 26156818 = iter 55 235411361 := by
  decide +kernel
/-- Cell 7 at j = 354: u = 35 + 354*256 = 90659, B = 52219666, arrivals 178/140. -/
theorem cell7_arrivals :
    iter 178 52219666 = 1 ∧ iter 140 469976993 = 1 := by
  constructor <;> decide +kernel

theorem cell7_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 52219666 ↔ P 469976993 :=
  q_of_arrivals hinv cell7_arrivals.1 cell7_arrivals.2
/-- Cell 7 first equal-clock meeting at clock 177, value 2. -/
theorem cell7_meet : iter 177 52219666 = iter 177 469976993 := by
  decide +kernel
/-- Cell 8 at j = 354: u = 419 + 354*512 = 181667, B = 104640274, arrivals 103/103. -/
theorem cell8_arrivals :
    iter 103 104640274 = 1 ∧ iter 103 941762465 = 1 := by
  constructor <;> decide +kernel

theorem cell8_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 104640274 ↔ P 941762465 :=
  q_of_arrivals hinv cell8_arrivals.1 cell8_arrivals.2
/-- Cell 8 first equal-clock meeting at clock 93, value 11. -/
theorem cell8_meet : iter 93 104640274 = iter 93 941762465 := by
  decide +kernel
/-- Cell 9 at j = 354: u = 675 + 354*1024 = 363171, B = 209186578, arrivals 123/188. -/
theorem cell9_arrivals :
    iter 123 209186578 = 1 ∧ iter 188 1882679201 = 1 := by
  constructor <;> decide +kernel

theorem cell9_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 209186578 ↔ P 1882679201 :=
  q_of_arrivals hinv cell9_arrivals.1 cell9_arrivals.2
theorem cell9_never_meet (k : Nat) :
    iter k 209186578 ≠ iter k 1882679201 :=
  never_meet_of_arrivals cell9_arrivals.1 cell9_arrivals.2 (by decide) k
/-- Cell 10 at j = 354: u = 163 + 354*2048 = 725155, B = 417689362, arrivals 143/151. -/
theorem cell10_arrivals :
    iter 143 417689362 = 1 ∧ iter 151 3759204257 = 1 := by
  constructor <;> decide +kernel

theorem cell10_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 417689362 ↔ P 3759204257 :=
  q_of_arrivals hinv cell10_arrivals.1 cell10_arrivals.2
/-- Cell 10 first equal-clock meeting at clock 150, value 2. -/
theorem cell10_meet : iter 150 417689362 = iter 150 3759204257 := by
  decide +kernel
/-- Cell 11 at j = 354: u = 1187 + 354*4096 = 1451171, B = 835874578, arrivals 125/125. -/
theorem cell11_arrivals :
    iter 125 835874578 = 1 ∧ iter 125 7522871201 = 1 := by
  constructor <;> decide +kernel

theorem cell11_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 835874578 ↔ P 7522871201 :=
  q_of_arrivals hinv cell11_arrivals.1 cell11_arrivals.2
/-- Cell 11 first equal-clock meeting at clock 32, value 8377634. -/
theorem cell11_meet : iter 32 835874578 = iter 32 7522871201 := by
  decide +kernel
/-- Cell 12 at j = 354: u = 7331 + 354*8192 = 2907299, B = 1674604306, arrivals 183/205. -/
theorem cell12_arrivals :
    iter 183 1674604306 = 1 ∧ iter 205 15071438753 = 1 := by
  constructor <;> decide +kernel

theorem cell12_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 1674604306 ↔ P 15071438753 :=
  q_of_arrivals hinv cell12_arrivals.1 cell12_arrivals.2
/-- Cell 12 first equal-clock meeting at clock 204, value 2. -/
theorem cell12_meet : iter 204 1674604306 = iter 204 15071438753 := by
  decide +kernel
/-- Cell 13 at j = 354: u = 3235 + 354*16384 = 5803171, B = 3342626578, arrivals 138/211. -/
theorem cell13_arrivals :
    iter 138 3342626578 = 1 ∧ iter 211 30083639201 = 1 := by
  constructor <;> decide +kernel

theorem cell13_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 3342626578 ↔ P 30083639201 :=
  q_of_arrivals hinv cell13_arrivals.1 cell13_arrivals.2
theorem cell13_never_meet (k : Nat) :
    iter k 3342626578 ≠ iter k 30083639201 :=
  never_meet_of_arrivals cell13_arrivals.1 cell13_arrivals.2 (by decide) k
/-- Cell 14 at j = 354: u = 11427 + 354*32768 = 11611299, B = 6688108306, arrivals 93/155. -/
theorem cell14_arrivals :
    iter 93 6688108306 = 1 ∧ iter 155 60192974753 = 1 := by
  constructor <;> decide +kernel

theorem cell14_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 6688108306 ↔ P 60192974753 :=
  q_of_arrivals hinv cell14_arrivals.1 cell14_arrivals.2
/-- Cell 14 first equal-clock meeting at clock 154, value 2. -/
theorem cell14_meet : iter 154 6688108306 = iter 154 60192974753 := by
  decide +kernel
/-- Cell 16 at j = 354: u = 27811 + 354*131072 = 46427299, B = 26742124306, arrivals 233/130. -/
theorem cell16_arrivals :
    iter 233 26742124306 = 1 ∧ iter 130 240679118753 = 1 := by
  constructor <;> decide +kernel

theorem cell16_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 26742124306 ↔ P 240679118753 :=
  q_of_arrivals hinv cell16_arrivals.1 cell16_arrivals.2
theorem cell16_never_meet (k : Nat) :
    iter k 26742124306 ≠ iter k 240679118753 :=
  never_meet_of_arrivals cell16_arrivals.1 cell16_arrivals.2 (by decide) k
/-- Cell 17 at j = 354: u = 224419 + 354*262144 = 93023395, B = 53581475602, arrivals 234/112. -/
theorem cell17_arrivals :
    iter 234 53581475602 = 1 ∧ iter 112 482233280417 = 1 := by
  constructor <;> decide +kernel

theorem cell17_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 53581475602 ↔ P 482233280417 :=
  q_of_arrivals hinv cell17_arrivals.1 cell17_arrivals.2
/-- Cell 17 first equal-clock meeting at clock 233, value 2. -/
theorem cell17_meet : iter 233 53581475602 = iter 233 482233280417 := by
  decide +kernel
/-- Cell 18 at j = 354: u = 93347 + 354*524288 = 185691299, B = 106958188306, arrivals 132/197. -/
theorem cell18_arrivals :
    iter 132 106958188306 = 1 ∧ iter 197 962623694753 = 1 := by
  constructor <;> decide +kernel

theorem cell18_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 106958188306 ↔ P 962623694753 :=
  q_of_arrivals hinv cell18_arrivals.1 cell18_arrivals.2
theorem cell18_never_meet (k : Nat) :
    iter k 106958188306 ≠ iter k 962623694753 :=
  never_meet_of_arrivals cell18_arrivals.1 cell18_arrivals.2 (by decide) k
/-- Cell 28 at j = 354: u = 409824419 + 354*452984832 = 160766454947, B = 92601478049554, arrivals 156/286. -/
theorem cell28_arrivals :
    iter 156 92601478049554 = 1 ∧ iter 286 833413302445985 = 1 := by
  constructor <;> decide +kernel

theorem cell28_q {P : Nat → Prop}
    (hinv : ∀ n, P n ↔ P (T n)) : P 92601478049554 ↔ P 833413302445985 :=
  q_of_arrivals hinv cell28_arrivals.1 cell28_arrivals.2
/-- Cell 28 first equal-clock meeting at clock 285, value 2. -/
theorem cell28_meet : iter 285 92601478049554 = iter 285 833413302445985 := by
  decide +kernel
/-- The 7 opposite-parity cells at j = 354: [0, 3, 4, 9, 13, 16, 18]. -/
theorem never_meet_cells (k : Nat) :
    iter k 407890 ≠ iter k 3671009 ∧
    iter k 3268882 ≠ iter k 29419937 ∧
    iter k 6535954 ≠ iter k 58823585 ∧
    iter k 209186578 ≠ iter k 1882679201 ∧
    iter k 3342626578 ≠ iter k 30083639201 ∧
    iter k 26742124306 ≠ iter k 240679118753 ∧
    iter k 106958188306 ≠ iter k 962623694753 :=
  ⟨cell0_never_meet k, cell3_never_meet k, cell4_never_meet k, cell9_never_meet k, cell13_never_meet k, cell16_never_meet k, cell18_never_meet k⟩

end GuardedOutstandingJ354
