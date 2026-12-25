import Mathlib
import Collatz.Community.Ledger.ShieldInterceptChunks1
import Collatz.Community.Ledger.ShieldInterceptChunks2
import Collatz.Community.Ledger.ShieldInterceptChunks3
import Collatz.Community.Ledger.ShieldInterceptChunks4

/-!
# Shield intercept enumeration: zero good residues for `v2(M) ≤ 4`

Final assembly for the union Shield contact vanishing part
(`lean-ec6662087557`, notes n-e1604fdbd5 / n-e8dd6162fb): partition of
the 725,456 reduced tuples over the eight kernel chunks landed in
`ShieldInterceptChunks1`-`4` (definitions in `ShieldInterceptDefs`),
plus the reflection theorem `no_intercept` connecting any bounded-clock
slope-plus-intercept equality to a good tuple.

Not proved here: the clock reduction itself (that a contact at arbitrary
clocks reduces to the bounded clocks), and hence contact vanishing for
arbitrary clocks / the density conclusion.
-/

namespace ShieldInterceptVanishing

open ShieldSlopePairs

theorem tuples_no_good : ∀ t ∈ tuples, goodTuple t = false := by
  have e1 : slopePairs = slopePairs.take 83 ++ slopePairs.drop 83 :=
    (List.take_append_drop 83 slopePairs).symm
  have e2 : slopePairs.drop 83
      = (slopePairs.drop 83).take 43 ++ slopePairs.drop 126 := by
    have h := List.take_append_drop 43 (slopePairs.drop 83)
    rw [List.drop_drop] at h
    exact h.symm
  have e3 : slopePairs.drop 126
      = (slopePairs.drop 126).take 54 ++ slopePairs.drop 180 := by
    have h := List.take_append_drop 54 (slopePairs.drop 126)
    rw [List.drop_drop] at h
    exact h.symm
  have e4 : slopePairs.drop 180
      = (slopePairs.drop 180).take 54 ++ slopePairs.drop 234 := by
    have h := List.take_append_drop 54 (slopePairs.drop 180)
    rw [List.drop_drop] at h
    exact h.symm
  have e5 : slopePairs.drop 234
      = (slopePairs.drop 234).take 80 ++ slopePairs.drop 314 := by
    have h := List.take_append_drop 80 (slopePairs.drop 234)
    rw [List.drop_drop] at h
    exact h.symm
  have e6 : slopePairs.drop 314
      = (slopePairs.drop 314).take 24 ++ slopePairs.drop 338 := by
    have h := List.take_append_drop 24 (slopePairs.drop 314)
    rw [List.drop_drop] at h
    exact h.symm
  have e7 : slopePairs.drop 338
      = (slopePairs.drop 338).take 82 ++ slopePairs.drop 420 := by
    have h := List.take_append_drop 82 (slopePairs.drop 338)
    rw [List.drop_drop] at h
    exact h.symm
  have e8 : slopePairs.drop 420 = (slopePairs.drop 420).take 10 := by
    have hlen : (slopePairs.drop 420).length = 10 := by
      rw [List.length_drop, slopePairs_length]
    exact (List.take_of_length_le (by rw [hlen])).symm
  have hsplit : slopePairs = slopePairs.take 83 ++ ((slopePairs.drop 83).take 43 ++ ((slopePairs.drop 126).take 54 ++ ((slopePairs.drop 180).take 54 ++ ((slopePairs.drop 234).take 80 ++ ((slopePairs.drop 314).take 24 ++ ((slopePairs.drop 338).take 82 ++ (slopePairs.drop 420).take 10)))))) := by
    conv_lhs => rw [e1, e2, e3, e4, e5, e6, e7, e8]
  intro t ht
  have ht' : t ∈ tuplesOf slopePairs := ht
  rw [hsplit] at ht'
  simp only [tuplesOf_append, List.mem_append] at ht'
  rcases ht' with h | h | h | h | h | h | h | h
  · exact chunk1 t h
  · exact chunk2 t h
  · exact chunk3 t h
  · exact chunk4 t h
  · exact chunk5 t h
  · exact chunk6 t h
  · exact chunk7 t h
  · exact chunk8 t h

/-- Reflection: a bounded-clock slope-plus-intercept equality would give a
good reduced tuple, contradicting the enumeration.  Hence none exists. -/
theorem no_intercept {k s p q a B0 : ℕ}
    (hk1 : 129 ≤ k) (hk2 : k ≤ 217) (hs1 : 1 ≤ s) (hs2 : s ≤ 217)
    (hp : p ≤ 10 + v2 k) (hq : q ≤ 9 + v2 s)
    (hclock : p + v2 s = q + 1 + v2 k)
    (hB0 : B0 % 576 = 82)
    (hslope : 2 * k * 3 ^ (wordData p (424 + 576 * k * a)).1 * 2 ^ q
      = s * 3 ^ (wordData q (B0 + 288 * s * a)).1 * 2 ^ p)
    (hinter : iter p (424 + 576 * k * a) = iter q (B0 + 288 * s * a)) :
    False := by
  set a' := a % 16 with ha'
  set r := (B0 + 288 * s * a) % 2 ^ q with hr
  have hk0 : k ≠ 0 := by omega
  have hs0 : s ≠ 0 := by omega
  have ha16 : a = a' + 16 * (a / 16) := by
    rw [ha']; omega
  -- donor word invariance under a ↦ a % 16
  have hdonor_mod : (424 + 576 * k * a) ≡ (424 + 576 * k * a') [MOD 2 ^ p] := by
    obtain ⟨c, hc⟩ := dvd_9216 hk0 hp
    have heq : 424 + 576 * k * a
        = (424 + 576 * k * a') + 2 ^ p * (c * (a / 16)) := by
      have h1 : 576 * k * a = 576 * k * a' + (9216 * k) * (a / 16) := by
        conv_lhs => rw [ha16]
        ring
      rw [h1, hc]; ring
    rw [heq]
    exact Nat.add_mul_mod_self_left _ _ _
  have hdonor : wordData p (424 + 576 * k * a)
      = wordData p (424 + 576 * k * a') := wordData_modEq hdonor_mod
  -- buyer word invariance under reduction mod 2^q
  have hbuyer : wordData q (B0 + 288 * s * a) = wordData q r := by
    apply wordData_modEq
    rw [hr]
    exact (Nat.mod_modEq _ _).symm
  -- buyer start congruence under a ↦ a % 16
  have hbuyer_mod : (B0 + 288 * s * a') ≡ (B0 + 288 * s * a) [MOD 2 ^ q] := by
    obtain ⟨c, hc⟩ := dvd_4608 hs0 hq
    have heq : B0 + 288 * s * a
        = (B0 + 288 * s * a') + 2 ^ q * (c * (a / 16)) := by
      have h1 : 288 * s * a = 288 * s * a' + (4608 * s) * (a / 16) := by
        conv_lhs => rw [ha16]
        ring
      rw [h1, hc]; ring
    rw [heq]
    exact (Nat.add_mul_mod_self_left _ _ _).symm
  -- slope equation for the reduced tuple
  have hslope' : 2 * k * 3 ^ (wordData p (424 + 576 * k * a')).1 * 2 ^ q
      = s * 3 ^ (wordData q r).1 * 2 ^ p := by
    rw [← hdonor, ← hbuyer]; exact hslope
  -- intercept equation solved for B0
  have haff_d := affine p (424 + 576 * k * a)
  have haff_b := affine q (B0 + 288 * s * a)
  rw [hdonor] at haff_d
  rw [hbuyer] at haff_b
  have hcross : 2 ^ q * (3 ^ (wordData p (424 + 576 * k * a')).1
        * (424 + 576 * k * a) + (wordData p (424 + 576 * k * a')).2)
      = 2 ^ p * (3 ^ (wordData q r).1 * (B0 + 288 * s * a)
        + (wordData q r).2) := by
    have h1 : 2 ^ q * (2 ^ p * iter p (424 + 576 * k * a))
        = 2 ^ p * (2 ^ q * iter q (B0 + 288 * s * a)) := by
      rw [hinter]; ring
    rw [haff_d, haff_b] at h1
    exact h1
  have hslope288 : 2 ^ q * (3 ^ (wordData p (424 + 576 * k * a')).1
        * (576 * k * a))
      = 2 ^ p * (3 ^ (wordData q r).1 * (288 * s * a)) := by
    calc 2 ^ q * (3 ^ (wordData p (424 + 576 * k * a')).1 * (576 * k * a))
        = (288 * a) * (2 * k * 3 ^ (wordData p (424 + 576 * k * a')).1 * 2 ^ q) := by
          ring
      _ = (288 * a) * (s * 3 ^ (wordData q r).1 * 2 ^ p) := by rw [hslope']
      _ = 2 ^ p * (3 ^ (wordData q r).1 * (288 * s * a)) := by ring
  have hEq : 2 ^ q * (3 ^ (wordData p (424 + 576 * k * a')).1 * 424
        + (wordData p (424 + 576 * k * a')).2)
      = 2 ^ p * (3 ^ (wordData q r).1 * B0 + (wordData q r).2) := by
    apply Nat.add_left_cancel (n := 2 ^ q
      * (3 ^ (wordData p (424 + 576 * k * a')).1 * (576 * k * a)))
    calc 2 ^ q * (3 ^ (wordData p (424 + 576 * k * a')).1 * (576 * k * a))
          + 2 ^ q * (3 ^ (wordData p (424 + 576 * k * a')).1 * 424
            + (wordData p (424 + 576 * k * a')).2)
        = 2 ^ q * (3 ^ (wordData p (424 + 576 * k * a')).1
            * (424 + 576 * k * a) + (wordData p (424 + 576 * k * a')).2) := by
          ring
      _ = 2 ^ p * (3 ^ (wordData q r).1 * (B0 + 288 * s * a)
            + (wordData q r).2) := hcross
      _ = 2 ^ q * (3 ^ (wordData p (424 + 576 * k * a')).1 * (576 * k * a))
            + 2 ^ p * (3 ^ (wordData q r).1 * B0 + (wordData q r).2) := by
          rw [hslope288]; ring
  -- the reduced tuple is good
  have hgood : goodTuple (k, s, p, q, a', r) = true := by
    have hnum : 2 ^ q * (3 ^ (wordData p (424 + 576 * k * a')).1 * 424
          + (wordData p (424 + 576 * k * a')).2)
        = (2 ^ p * 3 ^ (wordData q r).1) * B0 + 2 ^ p * (wordData q r).2 := by
      rw [hEq]; ring
    have hden_pos : 0 < 2 ^ p * 3 ^ (wordData q r).1 := by positivity
    have hquot : (2 ^ q * (3 ^ (wordData p (424 + 576 * k * a')).1 * 424
            + (wordData p (424 + 576 * k * a')).2)
          - 2 ^ p * (wordData q r).2) / (2 ^ p * 3 ^ (wordData q r).1) = B0 := by
      rw [hnum, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hden_pos]
    have hmod : (2 ^ q * (3 ^ (wordData p (424 + 576 * k * a')).1 * 424
            + (wordData p (424 + 576 * k * a')).2)
          - 2 ^ p * (wordData q r).2) % (2 ^ p * 3 ^ (wordData q r).1) = 0 := by
      rw [hnum, Nat.add_sub_cancel, Nat.mul_mod_right]
    have hle : 2 ^ p * (wordData q r).2
        ≤ 2 ^ q * (3 ^ (wordData p (424 + 576 * k * a')).1 * 424
          + (wordData p (424 + 576 * k * a')).2) := by
      rw [hnum]; omega
    have hr_eq : (B0 + 288 * s * a') % 2 ^ q = r := by
      have h := hbuyer_mod
      rw [Nat.ModEq] at h
      rw [h, hr]
    simp only [goodTuple]
    rw [if_pos (by simp [hslope'])]
    simp [hle, hmod, hquot, hB0, hr_eq]
  -- the reduced tuple is in the enumeration
  have hmem_pairs : (k, s) ∈ slopePairs := by
    rw [← slope_eq_iff_mem hk1 hk2 hs1 hs2]
    exact ⟨p, q, (wordData p (424 + 576 * k * a)).1,
      (wordData q (B0 + 288 * s * a)).1, hslope⟩
  have hp19 : p < 19 := by
    have : v2 k ≤ 8 := by
      simp only [v2]
      -- v2f 8 k ≤ 8 by induction on fuel
      have hgen : ∀ f n, v2f f n ≤ f := by
        intro f
        induction f with
        | zero => intro n; simp [v2f]
        | succ f ih =>
            intro n
            simp only [v2f]
            split
            · have := ih (n / 2); omega
            · omega
      exact hgen 8 k
    omega
  have hq18 : q < 18 := by
    have : v2 s ≤ 8 := by
      simp only [v2]
      have hgen : ∀ f n, v2f f n ≤ f := by
        intro f
        induction f with
        | zero => intro n; simp [v2f]
        | succ f ih =>
            intro n
            simp only [v2f]
            split
            · have := ih (n / 2); omega
            · omega
      exact hgen 8 s
    omega
  have ha'16 : a' < 16 := Nat.mod_lt _ (by norm_num)
  have hr_mem : r ∈ residues q a' s := by
    by_cases hq6 : q ≤ 6
    · have hr_eq : r = (82 + 288 * s * a') % 2 ^ q := by
        have h1 : (B0 + 288 * s * a) % 2 ^ q = (82 + 288 * s * a') % 2 ^ q := by
          have hdvd576 : 2 ^ q ∣ 576 := by
            have : 2 ^ q ∣ 2 ^ 6 := pow_dvd_pow 2 hq6
            exact dvd_trans this (by norm_num)
          have hB : B0 ≡ 82 [MOD 2 ^ q] := by
            have h := Nat.ModEq.of_dvd hdvd576
              (show B0 ≡ 82 [MOD 576] by simp [Nat.ModEq, hB0])
            exact h
          have haa : (288 * s * a) ≡ (288 * s * a') [MOD 2 ^ q] := by
            obtain ⟨c, hc⟩ := dvd_4608 hs0 hq
            have heq : 288 * s * a = (288 * s * a') + 2 ^ q * (c * (a / 16)) := by
              have h1 : 288 * s * a = 288 * s * a' + (4608 * s) * (a / 16) := by
                conv_lhs => rw [ha16]
                ring
              rw [h1, hc]; ring
            rw [heq]
            exact Nat.add_mul_mod_self_left _ _ _
          exact (hB.add haa)
        rw [hr, h1]
      simp [residues, if_pos hq6, hr_eq]
    · have hq7 : 7 ≤ q := by omega
      have hr_lt : r < 2 ^ q := Nat.mod_lt _ (by positivity)
      have hr64 : r % 64 = (18 + 32 * s * a') % 64 := by
        have h1 : r % 64 = (B0 + 288 * s * a) % 64 := by
          rw [hr, Nat.mod_mod_of_dvd _ (by
            have : 64 ∣ 2 ^ q := by
              have h : (64 : ℕ) = 2 ^ 6 := by norm_num
              rw [h]; exact pow_dvd_pow 2 (by omega)
            exact this)]
        have hB64 : B0 % 64 = 18 := by
          have h := Nat.ModEq.of_dvd (by norm_num : (64 : ℕ) ∣ 576)
            (show B0 ≡ 82 [MOD 576] by simp [Nat.ModEq, hB0])
          rw [Nat.ModEq] at h
          omega
        have h288 : (288 * s * a) % 64 = (32 * s * a') % 64 := by
          have heq : 288 * s * a = (32 * s * a') + 64 * (4 * s * a' + 72 * s * (a / 16)) := by
            conv_lhs => rw [ha16]
            ring
          rw [heq, Nat.add_mul_mod_self_left]
        rw [h1, Nat.add_mod, hB64, Nat.add_mod, h288]
        omega
      have hr_decomp : r = ((18 + 32 * s * a') % 64) + 64 * (r / 64) := by
        have hdm := Nat.div_add_mod r 64
        omega
      have hj : r / 64 < 2 ^ (q - 6) := by
        have h2q : 2 ^ q = 64 * 2 ^ (q - 6) := by
          calc 2 ^ q = 2 ^ (6 + (q - 6)) := by congr 1; omega
            _ = 64 * 2 ^ (q - 6) := by rw [pow_add]; norm_num
        omega
      simp only [residues, if_neg hq6, List.mem_map, List.mem_range]
      exact ⟨r / 64, hj, hr_decomp.symm⟩
  have hmem : (k, s, p, q, a', r) ∈ tuples := by
    unfold tuples tuplesOf
    rw [List.mem_flatMap]
    refine ⟨(k, s), hmem_pairs, ?_⟩
    dsimp only
    rw [List.mem_flatMap]
    refine ⟨p, List.mem_range.mpr hp19, ?_⟩
    rw [List.mem_flatMap]
    refine ⟨q, List.mem_range.mpr hq18, ?_⟩
    rw [if_pos ⟨hp, hq, hclock⟩, List.mem_flatMap]
    refine ⟨a', List.mem_range.mpr ha'16, ?_⟩
    rw [List.mem_map]
    exact ⟨r, hr_mem, rfl⟩
  have hfalse := tuples_no_good _ hmem
  rw [hgood] at hfalse
  exact Bool.noConfusion hfalse

end ShieldInterceptVanishing
