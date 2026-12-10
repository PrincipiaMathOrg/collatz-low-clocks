import Collatz.Community.Ledger.TriplingSparseRowZero

/-!
# Deep Mersenne tower parents: the row-zero source window pays no gate

Lean part lean-b400411d5ca7 (row-zero case). Fix `L ≥ 78`, `s > 0`, `e = 2·3^(L+1)·s`,
`3^(L+2)·w + 1 = 2^e`, `243k + 17 = 2^L·w` and `B = 10 + 144k`. The original row-zero
request (the head `⟨615,576,154,144⟩` of `paperRequests`) has its source at
`n = 4B - 1 = 39 + 576k`. Its full shortcut orbit through the binary-length window is
explicit:

* `n, 59+864k, 9B-1, 8t-2` with `t = 17+243k = 2^L w`;
* `3^j·2^(L+2-j)·w - 1` for `j ≤ L+2` (from `4t-1`), ending at `2^e - 2`;
* `3^j·2^(e-1-j) - 1` for `j ≤ e-1` (from `2^(e-1)-1`), and `Nat.size n ≤ L+6+e`.

Results:
* `live`: the source `4B-1` survives its whole binary-length test, so `S B`.
* `window_bounds`: every window point `x` has `B < 196609·x`, and for every `c > 0`
  with `c ≡ 1 (mod 9)` and original rank `< B`, `x ≠ c` and `x ≠ 9c - 1`.
* `all_rows_of_classification`: the same exclusion for EVERY original row, under the
  explicit (unproved here) hypothesis that row zero is the only original row with a live
  source at parent `B`.
-/

namespace CollatzConjecture.TriplingDeepRowZeroWindow
open Function TriplingAffineRoute TriplingOneFamilySparseRequests

private theorem step_mod (n : ℕ) :
    shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  show (if Even n then n / 2 else (3 * n + 1) / 2) = _
  simp only [Nat.even_iff]

theorem stepOdd {x : ℕ} (h : x % 2 = 1) : shortcutStep x = (3 * x + 1) / 2 := by
  rw [step_mod]; split <;> omega

theorem stepEven {x : ℕ} (h : x % 2 = 0) : shortcutStep x = x / 2 := by
  rw [step_mod]; split <;> omega

theorem stepPos {x : ℕ} (h : 0 < x) : 0 < shortcutStep x := by
  rw [step_mod]; split <;> omega

theorem iteratePos {x : ℕ} (h : 0 < x) : ∀ i, 0 < shortcutStep^[i] x
  | 0 => h
  | i+1 => by rw [iterate_succ_apply']; exact stepPos (iteratePos h i)

/-- The bounded descent test fails exactly when no iterate in the window is a
positive number below the threshold. -/
theorem dropsFalseIff (n : ℕ) : ∀ f x, drops n f x = false ↔
    ∀ i ≤ f, ¬ (0 < shortcutStep^[i] x ∧ shortcutStep^[i] x < n)
  | 0, x => by
      simp only [drops, decide_eq_false_iff_not]
      constructor
      · intro h i hi
        obtain rfl : i = 0 := by omega
        simpa using h
      · intro h; simpa using h 0 le_rfl
  | f+1, x => by
      simp only [drops, Bool.or_eq_false_iff, decide_eq_false_iff_not, dropsFalseIff n f]
      constructor
      · rintro ⟨h0, h⟩ i hi
        cases i with
        | zero => simpa using h0
        | succ j => exact h j (by omega)
      · intro h
        exact ⟨by simpa using h 0 (by omega), fun j hj => h (j+1) (by omega)⟩

/-- The odd tower: `2^a m - 1` runs through `3^i 2^(a-i) m - 1`. -/
theorem oddTower (m a : ℕ) (hm : 0 < m) : ∀ i, i ≤ a →
    shortcutStep^[i] (2^a * m - 1) = 3^i * 2^(a-i) * m - 1
  | 0, _ => by simp
  | i+1, hi => by
      rw [iterate_succ_apply', oddTower m a hm i (by omega)]
      have hb : a - i = (a - (i+1)) + 1 := by omega
      have Ppos : 0 < 3^i * 2^(a-(i+1)) * m := Nat.mul_pos (by positivity) hm
      set P := 3^i * 2^(a-(i+1)) * m with hP
      have e1 : 3^i * 2^(a-i) * m = 2 * P := by rw [hb, pow_succ, hP]; ring
      have e2 : 3^(i+1) * 2^(a-(i+1)) * m = 3 * P := by rw [hP]; ring
      rw [e1, e2, step_mod]; split <;> omega

/-- A point `Y - 1` with `16 ∣ Y` or `81 ∣ Y` is neither `≡ 10 (mod 144)` nor `≡ 89 (mod 1296)`. -/
theorem goodOfDvd {Y : ℕ} (hY : 0 < Y) (h : 16 ∣ Y ∨ 81 ∣ Y) :
    (Y - 1) % 144 ≠ 10 ∧ (Y - 1) % 1296 ≠ 89 := by
  rcases h with ⟨q, rfl⟩ | ⟨q, rfl⟩ <;> omega

theorem goodTower {a b m : ℕ} (hm : 0 < m) (hab : 8 ≤ a + b) :
    (3^a * 2^b * m - 1) % 144 ≠ 10 ∧ (3^a * 2^b * m - 1) % 1296 ≠ 89 := by
  apply goodOfDvd (Nat.mul_pos (by positivity) hm)
  by_cases hb : 4 ≤ b
  · left
    have : (16:ℕ) ∣ 2^b := by
      have := pow_dvd_pow 2 hb; simpa using this
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_left this _) _
  · right
    have : (81:ℕ) ∣ 3^a := by
      have := pow_dvd_pow 3 (show 4 ≤ a by omega); simpa using this
    exact Dvd.dvd.mul_right (Dvd.dvd.mul_right this _) _

/-- Lower bound for the tower points. -/
theorem towerGe (i b m : ℕ) : 2^(i+b) * m ≤ 3^i * 2^b * m := by
  have : 2^i ≤ 3^i := Nat.pow_le_pow_left (by norm_num) i
  rw [pow_add]
  gcongr

section Family
variable {L s e w k B : ℕ}

/-- The explicit window of the row-zero source. Every point `x` in the window satisfies
`x = 9B-1` or (`x ≢ 10 (mod 144)` and `x ≢ 89 (mod 1296)`), and `n ≤ x`. -/
theorem window (hL : 78 ≤ L) (hs : 0 < s) (he : e = 2*3^(L+1)*s)
    (hw : 3^(L+2)*w+1 = 2^e) (hk : 243*k+17 = 2^L*w) (hB : B = 10+144*k) :
    Nat.size (4*B-1) ≤ L+6+e ∧ ∀ i ≤ L+6+e,
      4*B-1 ≤ shortcutStep^[i] (4*B-1) ∧
      (shortcutStep^[i] (4*B-1) = 9*B-1 ∨
        (shortcutStep^[i] (4*B-1) % 144 ≠ 10 ∧ shortcutStep^[i] (4*B-1) % 1296 ≠ 89)) := by
  subst hB
  have wpos : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · simp at hk
    · exact h
  have e9 : 9 ≤ e := by
    have h27 : 27 ≤ 3^(L+1) := by
      calc 27 = 3^3 := by norm_num
        _ ≤ 3^(L+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hm : 27 ≤ 3^(L+1)*s := le_trans h27 (Nat.le_mul_of_pos_right _ hs)
    have he' : e = 2*(3^(L+1)*s) := by rw [he]; ring
    omega
  have n_eq : 4*(10+144*k)-1 = 39+576*k := by omega
  rw [n_eq]
  -- the first four steps
  have s1 : shortcutStep (39+576*k) = 59+864*k := by rw [step_mod]; split <;> omega
  have s2 : shortcutStep (59+864*k) = 89+1296*k := by rw [step_mod]; split <;> omega
  have s3 : shortcutStep (89+1296*k) = 134+1944*k := by rw [step_mod]; split <;> omega
  have s4 : shortcutStep (134+1944*k) = 67+972*k := by rw [step_mod]; split <;> omega
  have f0 : shortcutStep^[0] (39+576*k) = 39+576*k := rfl
  have f1 : shortcutStep^[1] (39+576*k) = 59+864*k := s1
  have f2 : shortcutStep^[2] (39+576*k) = 89+1296*k := by
    show shortcutStep (shortcutStep (39+576*k)) = _; rw [s1, s2]
  have f3 : shortcutStep^[3] (39+576*k) = 134+1944*k := by
    show shortcutStep (shortcutStep (shortcutStep (39+576*k))) = _; rw [s1, s2, s3]
  have i4 : shortcutStep^[4] (39+576*k) = 2^(L+2)*w - 1 := by
    show shortcutStep (shortcutStep (shortcutStep (shortcutStep (39+576*k)))) = _
    rw [s1, s2, s3, s4]
    have : 2^(L+2)*w = 4*(2^L*w) := by ring
    omega
  -- the first tower, then the drop to the Mersenne tower
  have A : ∀ j ≤ L+2, shortcutStep^[4+j] (39+576*k) = 3^j*2^(L+2-j)*w - 1 := by
    intro j hj
    rw [show 4+j = j+4 by omega, iterate_add_apply, i4, oddTower w (L+2) wpos j hj]
  have top : shortcutStep^[4+(L+2)] (39+576*k) = 2^e - 2 := by
    rw [A _ le_rfl, Nat.sub_self, pow_zero, mul_one]; omega
  have i7 : shortcutStep^[L+7] (39+576*k) = 2^(e-1)*1 - 1 := by
    rw [show L+7 = 1+(4+(L+2)) by omega, iterate_add_apply, top]
    have ee : 2^e = 2*2^(e-1) := by
      rw [← pow_succ']; congr 1; omega
    have : 0 < 2^(e-1) := by positivity
    rw [iterate_one, step_mod]; split <;> omega
  have M : ∀ j ≤ e-1, shortcutStep^[L+7+j] (39+576*k) = 3^j*2^(e-1-j)*1 - 1 := by
    intro j hj
    rw [show L+7+j = j+(L+7) by omega, iterate_add_apply, i7, oddTower 1 (e-1) one_pos j hj]
  -- sizes
  have w_lt : w < 2^e := by
    have : 1 ≤ 3^(L+2) := Nat.one_le_pow _ _ (by norm_num)
    nlinarith
  have AwE : 2^L*w < 2^L*2^e := by gcongr
  have p4 : 2^(L+2)*w = 4*(2^L*w) := by ring
  refine ⟨?_, ?_⟩
  · rw [Nat.size_le]
    have : 2^(L+6+e) = 64*(2^L*2^e) := by rw [pow_add, pow_add]; ring
    rw [this]; omega
  intro i hi
  -- lower bound n ≤ 4t - 1 = 2^(L+2) w - 1
  have low1 : ∀ j ≤ L+2, 39+576*k ≤ 3^j*2^(L+2-j)*w - 1 := by
    intro j hj
    have t1 := towerGe j (L+2-j) w
    rw [show j + (L+2-j) = L+2 by omega] at t1
    omega
  have low2 : ∀ j ≤ e-1, 39+576*k ≤ 3^j*2^(e-1-j)*1 - 1 := by
    intro j hj
    have t2 := towerGe j (e-1-j) 1
    rw [show j + (e-1-j) = e-1 by omega] at t2
    have ee2 : 2^e = 2*2^(e-1) := by
      rw [← pow_succ']; congr 1; omega
    have h32 : 2^L ≤ 3^L := Nat.pow_le_pow_left (by norm_num) L
    have h3 : 9*2^L ≤ 3^(L+2) := by rw [pow_add]; nlinarith
    have h4 : 9*(2^L*w) ≤ 3^(L+2)*w := by
      calc 9*(2^L*w) = (9*2^L)*w := by ring
        _ ≤ 3^(L+2)*w := by gcongr
    omega
  rcases (show i ≤ 3 ∨ (4 ≤ i ∧ i ≤ L+6) ∨ L+7 ≤ i by omega) with h | ⟨h1, h2⟩ | h
  · rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · rw [f0]; omega
    · rw [f1]; omega
    · rw [f2]; omega
    · rw [f3]; omega
  · obtain ⟨j, rfl⟩ : ∃ j, i = 4+j := ⟨i-4, by omega⟩
    rw [A j (by omega)]
    exact ⟨low1 j (by omega), Or.inr (goodTower wpos (by omega))⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = L+7+j := ⟨i-(L+7), by omega⟩
    rw [M j (by omega)]
    exact ⟨low2 j (by omega), Or.inr (goodTower one_pos (by omega))⟩

/-- The row-zero source `4B-1` survives its full binary-length test, so `B ∈ S`. -/
theorem live (hL : 78 ≤ L) (hs : 0 < s) (he : e = 2*3^(L+1)*s)
    (hw : 3^(L+2)*w+1 = 2^e) (hk : 243*k+17 = 2^L*w) (hB : B = 10+144*k) :
    drops (4*B-1) (Nat.size (4*B-1)) (4*B-1) = false := by
  obtain ⟨hsz, hwin⟩ := window hL hs he hw hk hB
  rw [dropsFalseIff]
  rintro i hi ⟨_, lt⟩
  have := (hwin i (by omega)).1
  omega

theorem sparse_parent (hL : 78 ≤ L) (hs : 0 < s) (he : e = 2*3^(L+1)*s)
    (hw : 3^(L+2)*w+1 = 2^e) (hk : 243*k+17 = 2^L*w) (hB : B = 10+144*k) :
    TriplingMersenneSupport.S B := by
  have lv := live hL hs he hw hk hB
  apply TriplingMersenneSupport.sparse_of_row_zero B (by omega) ?_ lv
  have wpos : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | h
    · simp at hk
    · exact h
  have h1 : 2^10 ≤ 2^L := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2^10 ≤ 2^L*w := le_trans h1 (Nat.le_mul_of_pos_right _ wpos)
  norm_num at h2
  omega

/-- The original rank never undercuts its argument. -/
theorem leRank (c : ℕ) : c ≤ rank Nat.size TriplingMersenneSupport.paperRequests 196609 c := by
  unfold rank; split <;> omega

/-- **Row-zero window exclusion.** Every point of the binary-length window of the row-zero
source `4B-1` is worth more than `B/196609`, and is neither a gate `c` nor `9c-1` for any
`c > 0`, `c ≡ 1 (mod 9)`, of original rank below `B`. -/
theorem row_zero_window_bounds (hL : 78 ≤ L) (hs : 0 < s) (he : e = 2*3^(L+1)*s)
    (hw : 3^(L+2)*w+1 = 2^e) (hk : 243*k+17 = 2^L*w) (hB : B = 10+144*k)
    {i : ℕ} (hi : i ≤ Nat.size (4*B-1)) :
    B < 196609 * shortcutStep^[i] (4*B-1) ∧
    ∀ c, 0 < c → c % 9 = 1 →
      rank Nat.size TriplingMersenneSupport.paperRequests 196609 c < B →
      shortcutStep^[i] (4*B-1) ≠ c ∧ shortcutStep^[i] (4*B-1) ≠ 9*c-1 := by
  obtain ⟨hsz, hwin⟩ := window hL hs he hw hk hB
  obtain ⟨ge, cls⟩ := hwin i (by omega)
  have Bpos : 10 ≤ B := by omega
  refine ⟨by omega, fun c cpos c9 rk => ?_⟩
  have cB : c < B := lt_of_le_of_lt (leRank c) rk
  by_cases hs' : TriplingMersenneSupport.S c
  · -- sparse gates satisfy c ≡ 10 (mod 144)
    have prof : c % 144 = 10 :=
      sparse_profile (show sparse Nat.size TriplingMersenneSupport.paperRequests c = true from hs')
    rcases cls with h | ⟨h1, h2⟩ <;> constructor <;> omega
  · -- non-sparse gates are priced at 9·196609·c, far below the window
    have r : rank Nat.size TriplingMersenneSupport.paperRequests 196609 c = 9*196609*c := by
      simp only [TriplingMersenneSupport.S] at hs'; simp [rank, hs']
    rw [r] at rk
    constructor <;> omega

/-- **All original rows, conditional on the row-zero classification.** If every original
request with parent `B` and a live source has its source at `4B-1` (the classification
asked for in n-80af98848d, NOT proved here), then no live original source window at the
deep tower parent `B` contains a cheaper gate or its `9c-1` partner. -/
theorem all_rows_of_classification (hL : 78 ≤ L) (hs : 0 < s) (he : e = 2*3^(L+1)*s)
    (hw : 3^(L+2)*w+1 = 2^e) (hk : 243*k+17 = 2^L*w) (hB : B = 10+144*k)
    (classification : ∀ r ∈ TriplingMersenneSupport.paperRequests, ∀ u, parent r u = B →
      drops (source r u) (Nat.size (source r u)) (source r u) = false →
      source r u = 4*B-1) :
    ∀ r ∈ TriplingMersenneSupport.paperRequests, ∀ u, parent r u = B →
      drops (source r u) (Nat.size (source r u)) (source r u) = false →
      ∀ i ≤ Nat.size (source r u),
        B < 196609 * shortcutStep^[i] (source r u) ∧
        ∀ c, 0 < c → c % 9 = 1 →
          rank Nat.size TriplingMersenneSupport.paperRequests 196609 c < B →
          shortcutStep^[i] (source r u) ≠ c ∧ shortcutStep^[i] (source r u) ≠ 9*c-1 := by
  intro r mem u par lv i hi
  rw [classification r mem u par lv] at hi ⊢
  exact row_zero_window_bounds hL hs he hw hk hB hi

end Family

#print axioms window
#print axioms live
#print axioms sparse_parent
#print axioms row_zero_window_bounds
#print axioms all_rows_of_classification
end CollatzConjecture.TriplingDeepRowZeroWindow
