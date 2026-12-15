import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Ledger.ShortcutForkFirstContact

/-!
# Forward-excursion receiver at the (3;1,3) two-halving exit

For `A = 3^n*m` with `n >= 7` and `A % 2^18` equal to `101941` or `13653`, the
forward orbit of the two-halving exit `(A-1)/4` meets, after exactly sixteen
shortcut steps, the orbit of the original parent `2^(n-7)*m - 1` after exactly
`n+11` shortcut steps, and the receiver stays inside the budget
`1026*(2^(n-7)*m - 1) < 16*(2^n*m) - 14`.

The route is: the odd run `adaptive_odd_shift` carries `2^(n-7)*m - 1` to
`3^(n-7)*m - 1` in `n-7` steps, and the remaining eighteen steps merge with the
sixteen steps on the exit side.  Writing `N = 3^(n-7)*m` we have `2187*N = 3^n*m`,
and `A % 2^18 = 101941` forces `N % 2^18 = 56383` (resp. `13653` forces `169375`).
On each of those two dyadic classes both sides reach the same affine form
`3^10*t + 12701` (resp. `3^10*t + 38153`), which is the merge proved below.

This pays two explicit dyadic classes of `A`.  It does not close the profile
`(3;1,3)`: all other classes of `A`, the callback's side conditions and the other
same-rank callbacks stay unproved.
-/

namespace CollatzConjecture

namespace TriplingThreeOneThreeForwardExcursion

/-- One halving step, with the result supplied in normal form. -/
private theorem evenStep (n k : ℕ) (h : n = 2 * k) : shortcutStep n = k := by
  have h1 := shortcutFork_halvings 1 k
  rw [Function.iterate_one, pow_one] at h1
  rw [h, h1]

/-- One tripling step, with the halved input and the result supplied in normal form. -/
private theorem oddStep (n k r : ℕ) (h : n = 2 * k + 1) (hr : 3 * k + 2 = r) :
    shortcutStep n = r := by
  have h1 := adaptive_odd_shift 1 (k + 1) (Nat.succ_pos k)
  rw [Function.iterate_one, pow_one, pow_one] at h1
  have e1 : 2 * (k + 1) - 1 = n := by omega
  have e2 : 3 * (k + 1) - 1 = r := by omega
  rw [e1, e2] at h1
  exact h1

set_option maxHeartbeats 1000000 in
private theorem merge101941 (t : ℕ) :
    shortcutStep^[16] (143327232 * t + 30827405) = shortcutStep^[18] (262144 * t + 56382) := by
  rw [Function.iterate_succ_apply,
    oddStep (143327232 * t + 30827405) (71663616 * t + 15413702) (214990848 * t + 46241108) (by ring) (by ring),
    Function.iterate_succ_apply,
    evenStep (214990848 * t + 46241108) (107495424 * t + 23120554) (by ring),
    Function.iterate_succ_apply,
    evenStep (107495424 * t + 23120554) (53747712 * t + 11560277) (by ring),
    Function.iterate_succ_apply,
    oddStep (53747712 * t + 11560277) (26873856 * t + 5780138) (80621568 * t + 17340416) (by ring) (by ring),
    Function.iterate_succ_apply,
    evenStep (80621568 * t + 17340416) (40310784 * t + 8670208) (by ring),
    Function.iterate_succ_apply,
    evenStep (40310784 * t + 8670208) (20155392 * t + 4335104) (by ring),
    Function.iterate_succ_apply,
    evenStep (20155392 * t + 4335104) (10077696 * t + 2167552) (by ring),
    Function.iterate_succ_apply,
    evenStep (10077696 * t + 2167552) (5038848 * t + 1083776) (by ring),
    Function.iterate_succ_apply,
    evenStep (5038848 * t + 1083776) (2519424 * t + 541888) (by ring),
    Function.iterate_succ_apply,
    evenStep (2519424 * t + 541888) (1259712 * t + 270944) (by ring),
    Function.iterate_succ_apply,
    evenStep (1259712 * t + 270944) (629856 * t + 135472) (by ring),
    Function.iterate_succ_apply,
    evenStep (629856 * t + 135472) (314928 * t + 67736) (by ring),
    Function.iterate_succ_apply,
    evenStep (314928 * t + 67736) (157464 * t + 33868) (by ring),
    Function.iterate_succ_apply,
    evenStep (157464 * t + 33868) (78732 * t + 16934) (by ring),
    Function.iterate_succ_apply,
    evenStep (78732 * t + 16934) (39366 * t + 8467) (by ring),
    Function.iterate_succ_apply,
    oddStep (39366 * t + 8467) (19683 * t + 4233) (59049 * t + 12701) (by ring) (by ring),
    Function.iterate_zero_apply,
    Function.iterate_succ_apply,
    evenStep (262144 * t + 56382) (131072 * t + 28191) (by ring),
    Function.iterate_succ_apply,
    oddStep (131072 * t + 28191) (65536 * t + 14095) (196608 * t + 42287) (by ring) (by ring),
    Function.iterate_succ_apply,
    oddStep (196608 * t + 42287) (98304 * t + 21143) (294912 * t + 63431) (by ring) (by ring),
    Function.iterate_succ_apply,
    oddStep (294912 * t + 63431) (147456 * t + 31715) (442368 * t + 95147) (by ring) (by ring),
    Function.iterate_succ_apply,
    oddStep (442368 * t + 95147) (221184 * t + 47573) (663552 * t + 142721) (by ring) (by ring),
    Function.iterate_succ_apply,
    oddStep (663552 * t + 142721) (331776 * t + 71360) (995328 * t + 214082) (by ring) (by ring),
    Function.iterate_succ_apply,
    evenStep (995328 * t + 214082) (497664 * t + 107041) (by ring),
    Function.iterate_succ_apply,
    oddStep (497664 * t + 107041) (248832 * t + 53520) (746496 * t + 160562) (by ring) (by ring),
    Function.iterate_succ_apply,
    evenStep (746496 * t + 160562) (373248 * t + 80281) (by ring),
    Function.iterate_succ_apply,
    oddStep (373248 * t + 80281) (186624 * t + 40140) (559872 * t + 120422) (by ring) (by ring),
    Function.iterate_succ_apply,
    evenStep (559872 * t + 120422) (279936 * t + 60211) (by ring),
    Function.iterate_succ_apply,
    oddStep (279936 * t + 60211) (139968 * t + 30105) (419904 * t + 90317) (by ring) (by ring),
    Function.iterate_succ_apply,
    oddStep (419904 * t + 90317) (209952 * t + 45158) (629856 * t + 135476) (by ring) (by ring),
    Function.iterate_succ_apply,
    evenStep (629856 * t + 135476) (314928 * t + 67738) (by ring),
    Function.iterate_succ_apply,
    evenStep (314928 * t + 67738) (157464 * t + 33869) (by ring),
    Function.iterate_succ_apply,
    oddStep (157464 * t + 33869) (78732 * t + 16934) (236196 * t + 50804) (by ring) (by ring),
    Function.iterate_succ_apply,
    evenStep (236196 * t + 50804) (118098 * t + 25402) (by ring),
    Function.iterate_succ_apply,
    evenStep (118098 * t + 25402) (59049 * t + 12701) (by ring),
    Function.iterate_zero_apply]

set_option maxHeartbeats 1000000 in
private theorem merge13653 (t : ℕ) :
    shortcutStep^[16] (143327232 * t + 92605781) = shortcutStep^[18] (262144 * t + 169374) := by
  rw [Function.iterate_succ_apply,
    oddStep (143327232 * t + 92605781) (71663616 * t + 46302890) (214990848 * t + 138908672) (by ring) (by ring),
    Function.iterate_succ_apply,
    evenStep (214990848 * t + 138908672) (107495424 * t + 69454336) (by ring),
    Function.iterate_succ_apply,
    evenStep (107495424 * t + 69454336) (53747712 * t + 34727168) (by ring),
    Function.iterate_succ_apply,
    evenStep (53747712 * t + 34727168) (26873856 * t + 17363584) (by ring),
    Function.iterate_succ_apply,
    evenStep (26873856 * t + 17363584) (13436928 * t + 8681792) (by ring),
    Function.iterate_succ_apply,
    evenStep (13436928 * t + 8681792) (6718464 * t + 4340896) (by ring),
    Function.iterate_succ_apply,
    evenStep (6718464 * t + 4340896) (3359232 * t + 2170448) (by ring),
    Function.iterate_succ_apply,
    evenStep (3359232 * t + 2170448) (1679616 * t + 1085224) (by ring),
    Function.iterate_succ_apply,
    evenStep (1679616 * t + 1085224) (839808 * t + 542612) (by ring),
    Function.iterate_succ_apply,
    evenStep (839808 * t + 542612) (419904 * t + 271306) (by ring),
    Function.iterate_succ_apply,
    evenStep (419904 * t + 271306) (209952 * t + 135653) (by ring),
    Function.iterate_succ_apply,
    oddStep (209952 * t + 135653) (104976 * t + 67826) (314928 * t + 203480) (by ring) (by ring),
    Function.iterate_succ_apply,
    evenStep (314928 * t + 203480) (157464 * t + 101740) (by ring),
    Function.iterate_succ_apply,
    evenStep (157464 * t + 101740) (78732 * t + 50870) (by ring),
    Function.iterate_succ_apply,
    evenStep (78732 * t + 50870) (39366 * t + 25435) (by ring),
    Function.iterate_succ_apply,
    oddStep (39366 * t + 25435) (19683 * t + 12717) (59049 * t + 38153) (by ring) (by ring),
    Function.iterate_zero_apply,
    Function.iterate_succ_apply,
    evenStep (262144 * t + 169374) (131072 * t + 84687) (by ring),
    Function.iterate_succ_apply,
    oddStep (131072 * t + 84687) (65536 * t + 42343) (196608 * t + 127031) (by ring) (by ring),
    Function.iterate_succ_apply,
    oddStep (196608 * t + 127031) (98304 * t + 63515) (294912 * t + 190547) (by ring) (by ring),
    Function.iterate_succ_apply,
    oddStep (294912 * t + 190547) (147456 * t + 95273) (442368 * t + 285821) (by ring) (by ring),
    Function.iterate_succ_apply,
    oddStep (442368 * t + 285821) (221184 * t + 142910) (663552 * t + 428732) (by ring) (by ring),
    Function.iterate_succ_apply,
    evenStep (663552 * t + 428732) (331776 * t + 214366) (by ring),
    Function.iterate_succ_apply,
    evenStep (331776 * t + 214366) (165888 * t + 107183) (by ring),
    Function.iterate_succ_apply,
    oddStep (165888 * t + 107183) (82944 * t + 53591) (248832 * t + 160775) (by ring) (by ring),
    Function.iterate_succ_apply,
    oddStep (248832 * t + 160775) (124416 * t + 80387) (373248 * t + 241163) (by ring) (by ring),
    Function.iterate_succ_apply,
    oddStep (373248 * t + 241163) (186624 * t + 120581) (559872 * t + 361745) (by ring) (by ring),
    Function.iterate_succ_apply,
    oddStep (559872 * t + 361745) (279936 * t + 180872) (839808 * t + 542618) (by ring) (by ring),
    Function.iterate_succ_apply,
    evenStep (839808 * t + 542618) (419904 * t + 271309) (by ring),
    Function.iterate_succ_apply,
    oddStep (419904 * t + 271309) (209952 * t + 135654) (629856 * t + 406964) (by ring) (by ring),
    Function.iterate_succ_apply,
    evenStep (629856 * t + 406964) (314928 * t + 203482) (by ring),
    Function.iterate_succ_apply,
    evenStep (314928 * t + 203482) (157464 * t + 101741) (by ring),
    Function.iterate_succ_apply,
    oddStep (157464 * t + 101741) (78732 * t + 50870) (236196 * t + 152612) (by ring) (by ring),
    Function.iterate_succ_apply,
    evenStep (236196 * t + 152612) (118098 * t + 76306) (by ring),
    Function.iterate_succ_apply,
    evenStep (118098 * t + 76306) (59049 * t + 38153) (by ring),
    Function.iterate_zero_apply]

/-- Receiver identity and budget bound for `A = 3^n*m` in the class `101941 mod 2^18`. -/
theorem receiver_class101941 (n m : ℕ) (hn : 7 ≤ n)
    (hmod : 3 ^ n * m % 262144 = 101941) :
    shortcutStep^[16] ((3 ^ n * m - 1) / 4)
        = shortcutStep^[n + 11] (2 ^ (n - 7) * m - 1) ∧
      1026 * (2 ^ (n - 7) * m - 1) < 16 * (2 ^ n * m) - 14 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hmod
    · exact h
  have h37 : (3 : ℕ) ^ (k + 7) = 2187 * 3 ^ k := by
    have h7 : (3 : ℕ) ^ 7 = 2187 := by norm_num
    rw [pow_add, h7, mul_comm]
  have h27 : (2 : ℕ) ^ (k + 7) = 128 * 2 ^ k := by
    have h7 : (2 : ℕ) ^ 7 = 128 := by norm_num
    rw [pow_add, h7, mul_comm]
  have hA : (3 : ℕ) ^ (k + 7) * m = 2187 * (3 ^ k * m) := by rw [h37]; ring
  rw [hA] at hmod
  obtain ⟨t, ht⟩ : ∃ t, (3 : ℕ) ^ k * m = 56383 + 262144 * t :=
    ⟨3 ^ k * m / 262144, by omega⟩
  refine ⟨?_, ?_⟩
  · have he : k + 7 + 11 = 18 + k := by omega
    rw [Nat.add_sub_cancel, he, Function.iterate_add_apply,
      adaptive_odd_shift k m hm, hA, ht]
    have e1 : (2187 * (56383 + 262144 * t) - 1) / 4 = 143327232 * t + 30827405 := by omega
    have e2 : 56383 + 262144 * t - 1 = 262144 * t + 56382 := by omega
    rw [e1, e2]
    exact merge101941 t
  · rw [Nat.add_sub_cancel]
    have hb : 16 * ((2 : ℕ) ^ (k + 7) * m) = 2048 * (2 ^ k * m) := by rw [h27]; ring
    rw [hb]
    have hX : 0 < (2 : ℕ) ^ k * m := Nat.mul_pos (pow_pos (by norm_num) k) hm
    omega

/-- Receiver identity and budget bound for `A = 3^n*m` in the class `13653 mod 2^18`. -/
theorem receiver_class13653 (n m : ℕ) (hn : 7 ≤ n)
    (hmod : 3 ^ n * m % 262144 = 13653) :
    shortcutStep^[16] ((3 ^ n * m - 1) / 4)
        = shortcutStep^[n + 11] (2 ^ (n - 7) * m - 1) ∧
      1026 * (2 ^ (n - 7) * m - 1) < 16 * (2 ^ n * m) - 14 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 7 := ⟨n - 7, by omega⟩
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp at hmod
    · exact h
  have h37 : (3 : ℕ) ^ (k + 7) = 2187 * 3 ^ k := by
    have h7 : (3 : ℕ) ^ 7 = 2187 := by norm_num
    rw [pow_add, h7, mul_comm]
  have h27 : (2 : ℕ) ^ (k + 7) = 128 * 2 ^ k := by
    have h7 : (2 : ℕ) ^ 7 = 128 := by norm_num
    rw [pow_add, h7, mul_comm]
  have hA : (3 : ℕ) ^ (k + 7) * m = 2187 * (3 ^ k * m) := by rw [h37]; ring
  rw [hA] at hmod
  obtain ⟨t, ht⟩ : ∃ t, (3 : ℕ) ^ k * m = 169375 + 262144 * t :=
    ⟨3 ^ k * m / 262144, by omega⟩
  refine ⟨?_, ?_⟩
  · have he : k + 7 + 11 = 18 + k := by omega
    rw [Nat.add_sub_cancel, he, Function.iterate_add_apply,
      adaptive_odd_shift k m hm, hA, ht]
    have e1 : (2187 * (169375 + 262144 * t) - 1) / 4 = 143327232 * t + 92605781 := by omega
    have e2 : 169375 + 262144 * t - 1 = 262144 * t + 169374 := by omega
    rw [e1, e2]
    exact merge13653 t
  · rw [Nat.add_sub_cancel]
    have hb : 16 * ((2 : ℕ) ^ (k + 7) * m) = 2048 * (2 ^ k * m) := by rw [h27]; ring
    rw [hb]
    have hX : 0 < (2 : ℕ) ^ k * m := Nat.mul_pos (pow_pos (by norm_num) k) hm
    omega

end TriplingThreeOneThreeForwardExcursion

end CollatzConjecture
