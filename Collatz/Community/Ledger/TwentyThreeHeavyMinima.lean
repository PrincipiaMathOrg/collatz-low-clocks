import Collatz.Community.Ledger.TwentyTwoLastShape
import Mathlib.Data.Nat.ModEq

set_option exponentiation.threshold 1000

namespace CollatzConjecture.HeavyLargeTwo

private def modulus (r e : ℕ) := 2^(e+(48-r))
private def residue (r e : ℕ) :=
  ((modulus r e + 1 - 2^e) * (((2^171+1)/3 : ℕ)^r)) % modulus r e

/-- The inverse of 3 modulo 2^171 gives one residue for each pair. Both
its congruence and its size are checked, so no inverse algorithm is trusted. -/
private theorem table : ∀ r : Fin 45, ∀ e : Fin 121, 1 ≤ r.val → 1 ≤ e.val →
    (24100000000000 < 2^r.val * residue r.val e.val ∨
      2^r.val * residue r.val e.val = 18952810503168 ∨
      2^r.val * residue r.val e.val = 12635207002112) ∧
    modulus r.val e.val ∣ 3^r.val * residue r.val e.val + (2^e.val-1) := by
  set_option maxRecDepth 40000 in
  set_option maxHeartbeats 50000000 in
  decide +kernel

set_option maxRecDepth 8000 in
private theorem first_exception : ∃ k, collatzStep^[k] 18952810503167 = 1 := by
  exact ⟨551, by decide +kernel⟩

set_option maxRecDepth 8000 in
private theorem second_exception : ∃ k, collatzStep^[k] 12635207002111 = 1 := by
  exact ⟨553, by decide +kernel⟩

/-- The two exceptional starts in the finite residue table reach one. -/
theorem first_two_runs_le {x y z r s a b : ℕ} (hx : x < 24100000000000)
    (hn : ¬ ∃ k, collatzStep^[k] x = 1)
    (hr : 1 ≤ r) (hs : 1 ≤ s) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (p₁ : AffineWord (List.replicate (r-1) 1 ++ [a]) x y)
    (p₂ : AffineWord (List.replicate (s-1) 1 ++ [b]) y z) : r+s ≤ 47 := by
  by_contra! h
  obtain ⟨q,hq⟩ := HeavyEpisode.start_dvd (by omega : 1 ≤ r) ha p₁
  have hd := HeavyEpisode.start_dvd hs hb p₂
  have hx' : 2^r ≤ x+1 := Nat.le_of_dvd (by omega) ⟨q,hq⟩
  have hr' : r < 45 := by
    by_contra! hh
    have hl : 2^45 ≤ 2^r := Nat.pow_le_pow_right (by decide) hh
    omega
  let e := a-1
  have he : 0 < e := by dsimp [e];omega
  have h₁ := HeavyEpisode.shifted_identity (by omega : 1 ≤ r) ha p₁
  rw [hq, Nat.mul_left_comm (3^r) (2^r)] at h₁
  have hmul : 2^e*y+1=3^r*q := Nat.eq_of_mul_eq_mul_left (by positivity) h₁
  have hqle : q ≤ 24100000000000 := by
    have h1 : q ≤ 2^r*q := Nat.le_mul_of_pos_left q (by positivity)
    omega
  have hyle : 1 ≤ y := by
    have hj : 2^1 ≤ 2^s := Nat.pow_le_pow_right (by decide) hs
    have h2 : 2^s ≤ y+1 := Nat.le_of_dvd (by omega) hd
    omega
  have hel : e < 121 := by
    by_contra! hh
    have h1 : 2^121 ≤ 2^e := Nat.pow_le_pow_right (by decide) hh
    have h2 : 2^e ≤ 2^e*y := Nat.le_mul_of_pos_right _ hyle
    have h3 : 3^r*q ≤ 3^44*24100000000000 := Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (by omega)) hqle
    omega
  obtain ⟨hbig,hres⟩ := table ⟨r,hr'⟩ ⟨e,hel⟩ hr he
  change (24100000000000 < 2^r * residue r e ∨
    2^r * residue r e = 18952810503168 ∨ 2^r * residue r e = 12635207002112) at hbig
  have hz : 2^(48-r) ∣ y+1 := dvd_trans (pow_dvd_pow 2 (by omega)) hd
  have hactual : modulus r e ∣ 3^r*q+(2^e-1) := by
    rw [← hmul]
    have hpow : 0 < 2^e := by positivity
    rw [show 2^e*y+1+(2^e-1)=2^e*(y+1) by rw [Nat.mul_add,Nat.mul_one]; omega]
    simpa [modulus,pow_add] using Nat.mul_dvd_mul_left (2^e) hz
  have hm := Nat.ModEq.add_right_cancel' (2^e-1)
    (hres.modEq_zero_nat.trans hactual.modEq_zero_nat.symm)
  have hc : Nat.Coprime (modulus r e) (3^r) := (by decide : Nat.Coprime 2 3).pow _ _
  have hm' := Nat.ModEq.cancel_left_of_coprime hc hm
  have hred : residue r e < modulus r e := Nat.mod_lt _ (by dsimp [modulus]; positivity)
  change residue r e % modulus r e = q % modulus r e at hm'
  rw [Nat.mod_eq_of_lt hred] at hm'
  have hlarge : 24100000000000 < 2^r * modulus r e := by
    unfold modulus
    rw [← pow_add]
    have hp : (2 : ℕ)^48 ≤ 2^(r+(e+(48-r))) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hqM : q < modulus r e := by
    by_contra! hh
    have hle := Nat.mul_le_mul_left (2^r) hh
    omega
  rw [Nat.mod_eq_of_lt hqM] at hm'
  rcases hbig with hbig | hex | hex
  · rw [hm'] at hbig
    omega
  · rw [hm'] at hex
    have heq : x = 18952810503167 := by omega
    exact hn (by simpa only [heq] using first_exception)
  · rw [hm'] at hex
    have heq : x = 12635207002111 := by omega
    exact hn (by simpa only [heq] using second_exception)

end CollatzConjecture.HeavyLargeTwo

namespace CollatzConjecture.HeavyPrefixCheck
open HeavyCyclic HeavyPrefix
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000000
attribute [local irreducible] fast screen

private theorem extended_root00 : Accepted ⟨158, 3, 36, true, 70211252, 9, 1949999⟩ := by
  constructor
  rw [← fast_eq]
  decide +kernel

private theorem extended_root010 : Accepted ⟨157, 3, 37, false, 11701876, 3, 974999⟩ := by
  constructor
  rw [← fast_eq]
  decide +kernel

private theorem extended_root011 : Accepted ⟨157, 3, 36, true, 35105633, 9, 974999⟩ := by
  constructor
  rw [← fast_eq]
  decide +kernel

private theorem extended_root01 : Accepted ⟨158, 3, 37, false, 23403752, 3, 1949999⟩ :=
  Accepted.join (d := 157) (j := 3) (k := 37) (p := false)
    (b := 23403752) (c := 3) (q := 1949999) (by decide) extended_root010 extended_root011

private theorem extended_root0 : Accepted ⟨159, 3, 37, false, 46807501, 3, 3899999⟩ :=
  Accepted.join (d := 158) (j := 3) (k := 37) (p := false)
    (b := 46807501) (c := 3) (q := 3899999) (by decide) extended_root00 extended_root01

private theorem extended_root1000 : Accepted ⟨156, 3, 35, true, 52658441, 27, 487499⟩ := by
  constructor
  rw [← fast_eq]
  decide +kernel

private theorem extended_root1001 : Accepted ⟨156, 3, 36, false, 17552818, 9, 487499⟩ := by
  constructor
  rw [← fast_eq]
  decide +kernel

private theorem extended_root100 : Accepted ⟨157, 3, 36, false, 35105627, 9, 974999⟩ :=
  Accepted.join (d := 156) (j := 3) (k := 36) (p := false)
    (b := 35105627) (c := 9) (q := 974999) (by decide) extended_root1000 extended_root1001

private theorem extended_root101 : Accepted ⟨157, 3, 35, true, 105316895, 27, 974999⟩ := by
  constructor
  rw [← fast_eq]
  decide +kernel

private theorem extended_root10 : Accepted ⟨158, 3, 36, false, 70211254, 9, 1949999⟩ :=
  Accepted.join (d := 157) (j := 3) (k := 36) (p := false)
    (b := 70211254) (c := 9) (q := 1949999) (by decide) extended_root100 extended_root101

private theorem extended_root11000 : Accepted ⟨155, 3, 35, false, 26329222, 27, 243749⟩ := by
  constructor
  rw [← fast_eq]
  decide +kernel

private theorem extended_root11001 : Accepted ⟨155, 3, 34, true, 78987707, 81, 243749⟩ := by
  constructor
  rw [← fast_eq]
  decide +kernel

private theorem extended_root1100 : Accepted ⟨156, 3, 35, false, 52658444, 27, 487499⟩ :=
  Accepted.join (d := 155) (j := 3) (k := 35) (p := false)
    (b := 52658444) (c := 27) (q := 487499) (by decide) extended_root11000 extended_root11001

private theorem extended_root1101 : Accepted ⟨156, 3, 34, true, 157975373, 81, 487499⟩ := by
  constructor
  rw [← fast_eq]
  decide +kernel

private theorem extended_root110 : Accepted ⟨157, 3, 35, false, 105316888, 27, 974999⟩ :=
  Accepted.join (d := 156) (j := 3) (k := 35) (p := false)
    (b := 105316888) (c := 27) (q := 974999) (by decide) extended_root1100 extended_root1101

private theorem extended_root111000 : Accepted ⟨154, 3, 32, true, 355444544, 729, 121874⟩ := by
  constructor
  rw [← fast_eq]
  decide +kernel

private theorem extended_root111001 : Accepted ⟨154, 3, 33, false, 118481636, 243, 121874⟩ := by
  constructor
  rw [← fast_eq]
  decide +kernel

private theorem extended_root11100 : Accepted ⟨155, 3, 33, false, 236963029, 243, 243749⟩ :=
  Accepted.join (d := 154) (j := 3) (k := 33) (p := false)
    (b := 236963029) (c := 243) (q := 243749) (by decide) extended_root111000 extended_root111001

private theorem extended_root1110100 : Accepted ⟨153, 3, 32, false, 177722363, 729, 60937⟩ := by
  constructor
  rw [← fast_eq]
  decide +kernel

private theorem extended_root1110101 : Accepted ⟨153, 3, 31, true, 533168183, 2187, 60936⟩ := by
  constructor
  rw [← fast_eq]
  decide +kernel

private theorem extended_root111010 : Accepted ⟨154, 3, 32, false, 355444726, 729, 121874⟩ :=
  Accepted.join (d := 153) (j := 3) (k := 32) (p := false)
    (b := 355444726) (c := 729) (q := 121874) (by decide) extended_root1110100 extended_root1110101

private theorem extended_root1110110 : Accepted ⟨153, 3, 31, false, 533167636, 2187, 60937⟩ := by
  constructor
  rw [← fast_eq]
  decide +kernel

private theorem extended_root111011100 : Accepted ⟨151, 3, 29, false, 1199629642, 19683, 15234⟩ := by
  constructor
  rw [← fast_eq]
  decide +kernel

private theorem extended_root1110111010 : Accepted ⟨150, 4, 27, true, 5398377677, 177147, 7616⟩ := by
  constructor
  rw [← fast_eq]
  decide +kernel

private theorem extended_root1110111011 : Accepted ⟨150, 3, 28, false, 1799488750, 59049, 7616⟩ := by
  constructor
  rw [← fast_eq]
  decide +kernel

private theorem extended_root111011101 : Accepted ⟨151, 4, 28, true, 3598918451, 59049, 15233⟩ :=
  Accepted.join (d := 150) (j := 4) (k := 28) (p := true)
    (b := 3598918451) (c := 59049) (q := 15233) (by decide) extended_root1110111010 extended_root1110111011

private theorem extended_root11101110 : Accepted ⟨152, 4, 29, true, 2399259284, 19683, 30468⟩ :=
  Accepted.join (d := 151) (j := 4) (k := 29) (p := true)
    (b := 2399259284) (c := 19683) (q := 30468) (by decide) extended_root111011100 extended_root111011101

private theorem extended_root11101111 : Accepted ⟨152, 3, 30, false, 799756375, 6561, 30467⟩ := by
  constructor
  rw [← fast_eq]
  decide +kernel

private theorem extended_root1110111 : Accepted ⟨153, 4, 30, true, 1599506189, 6561, 60936⟩ :=
  Accepted.join (d := 152) (j := 4) (k := 30) (p := true)
    (b := 1599506189) (c := 6561) (q := 60936) (by decide) extended_root11101110 extended_root11101111

private theorem extended_root111011 : Accepted ⟨154, 4, 31, true, 1066335272, 2187, 121874⟩ :=
  Accepted.join (d := 153) (j := 4) (k := 31) (p := true)
    (b := 1066335272) (c := 2187) (q := 121874) (by decide) extended_root1110110 extended_root1110111

private theorem extended_root11101 : Accepted ⟨155, 4, 32, true, 710889452, 729, 243749⟩ :=
  Accepted.join (d := 154) (j := 4) (k := 32) (p := true)
    (b := 710889452) (c := 729) (q := 243749) (by decide) extended_root111010 extended_root111011

private theorem extended_root1110 : Accepted ⟨156, 4, 33, true, 473926058, 243, 487499⟩ :=
  Accepted.join (d := 155) (j := 4) (k := 33) (p := true)
    (b := 473926058) (c := 243) (q := 487499) (by decide) extended_root11100 extended_root11101

private theorem extended_root11110 : Accepted ⟨155, 3, 33, true, 236963090, 243, 243749⟩ := by
  constructor
  rw [← fast_eq]
  decide +kernel

private theorem extended_root11111 : Accepted ⟨155, 3, 34, false, 78987737, 81, 243749⟩ := by
  constructor
  rw [← fast_eq]
  decide +kernel

private theorem extended_root1111 : Accepted ⟨156, 3, 34, false, 157975393, 81, 487499⟩ :=
  Accepted.join (d := 155) (j := 3) (k := 34) (p := false)
    (b := 157975393) (c := 81) (q := 487499) (by decide) extended_root11110 extended_root11111

private theorem extended_root111 : Accepted ⟨157, 4, 34, true, 315950705, 81, 974999⟩ :=
  Accepted.join (d := 156) (j := 4) (k := 34) (p := true)
    (b := 315950705) (c := 81) (q := 974999) (by decide) extended_root1110 extended_root1111

private theorem extended_root11 : Accepted ⟨158, 4, 35, true, 210633776, 27, 1949999⟩ :=
  Accepted.join (d := 157) (j := 4) (k := 35) (p := true)
    (b := 210633776) (c := 27) (q := 1949999) (by decide) extended_root110 extended_root111

private theorem extended_root1 : Accepted ⟨159, 4, 36, true, 140422508, 9, 3899999⟩ :=
  Accepted.join (d := 158) (j := 4) (k := 36) (p := true)
    (b := 140422508) (c := 9) (q := 3899999) (by decide) extended_root10 extended_root11

private theorem extended_root : Accepted ⟨160, 4, 37, true, 93615002, 3, 7799999⟩ :=
  Accepted.join (d := 159) (j := 4) (k := 37) (p := true)
    (b := 93615002) (c := 3) (q := 7799999) (by decide) extended_root0 extended_root1

private theorem extended_four_certificate :
    fast 160 4 37 true 93615002 3 7799999 = true := by
  rw [fast_eq]
  exact extended_root.ok

theorem actual_four_extended (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (t : Fin (heavy w).card) (hl : 1000000 < endpoint w t)
    (hu : endpoint w t ≤ 78010000) : prefixRun w t 4 ≤ 38 := by
  by_cases old : endpoint w t ≤ 62410000
  · exact actual_four w ha hd hi t hl old
  · exact prefix_after_first_odd (lo := 62410001) extended_four_certificate (by decide)
      w ha hd hi t (by omega) (by omega)

end CollatzConjecture.HeavyPrefixCheck

namespace CollatzConjecture.HeavySharpThresholds
open HeavyCyclic HeavyPrefix Finset

/-- Four certified episodes, followed by the two-episode residue bound,
control the same six actual episodes of the cycle. -/
theorem final_six_core (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) (t : Fin (heavy w).card)
    (hX : endpoint w t < 78010000) (hc : prefixRun w t 4 ≤ 38)
    (two : ∀ {x y z r s a b : ℕ}, x < 24100000000000 →
      (¬ ∃ k, collatzStep^[k] x = 1) → 1 ≤ r → 1 ≤ s → 2 ≤ a → 2 ≤ b →
      AffineWord (List.replicate (r-1) 1 ++ [a]) x y →
      AffineWord (List.replicate (s-1) 1 ++ [b]) y z → r+s ≤ 47) :
    prefixRun w t 6 ≤ 85 := by
  let i := phase t 4
  let j := finRotate (heavy w).card i
  have hfloor := prefix_height_halving w ha hd hi t 4
  have ha' : (endpoint w t : ℝ) + 2^4 ≤ 78010000 + 2^4 := by
    exact_mod_cast (show endpoint w t + 2^4 ≤ 78010000 + 2^4 by omega)
  have hlam := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3/2) hc
  have hp := hfloor.trans (mul_le_mul hlam ha' (by positivity) (by positivity))
  change (2 : ℝ)^4 * ((endpoint w i : ℝ) + 1) ≤
    (3/2 : ℝ)^38 * (78010000 + 2^4) at hp
  have hnum : (3/2 : ℝ)^38 * (78010000 + 2^4) <
      (2 : ℝ)^4 * 24100000000000 := by norm_num
  have hy : endpoint w i < 24100000000000 := by
    exact_mod_cast (show (endpoint w i : ℝ) < 24100000000000 by
      linarith [hp.trans_lt hnum])
  have hrest := two hy (endpoint_not_reachesOne w ha hd hi hne i)
    (episodeLength_pos w i) (episodeLength_pos w j) (exponent_heavy w j)
    (exponent_heavy w (finRotate _ j)) (consecutive_episode w ha hd hi i)
    (consecutive_episode w ha hd hi j)
  have hsum : prefixRun w t 6 =
      prefixRun w t 4 + episodeLength w i + episodeLength w j := by
    change _ = _ + episodeLength w (phase t 4) + episodeLength w (phase t 5)
    simp only [prefixRun, show 6 = 5+1 by decide, sum_range_succ,
      show 5 = 4+1 by decide]
  omega

theorem final_six (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) (_hm : (heavy w).card = 22)
    (t : Fin (heavy w).card) (hX : endpoint w t < 78010000) :
    prefixRun w t 6 ≤ 85 := by
  have hlow := CycleFrontierMillion.nontrivial_phase_above_million w ha hd hi hne
    (finRotate w.length (edge w t))
  have hu := HeavyPrefixCheck.actual_four_extended w ha hd hi t hlow hX.le
  exact final_six_core w ha hd hi hne t hX hu HeavyLargeTwo.first_two_runs_le

end CollatzConjecture.HeavySharpThresholds

namespace CollatzConjecture.HeavyAlternative
open HeavyCyclic HeavyPrefix

/-- Every positive integral nontrivial cycle word has at least 23 heavy edges. -/
theorem twenty_three_le_heavy (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (hne : cycleRoot w ≠ 1) : 23 ≤ w.countP (fun a => decide (2 ≤ a)) := by
  by_contra! bad
  have lo := twenty_two_le_heavy w ha hd hi hne
  have hc := card_heavy w
  have hm : (heavy w).card = 22 := by omega
  obtain ⟨_, _, t, hX, ht⟩ := twenty_two_last_shape w ha hd hi hne hm
  exact (Nat.not_lt_of_ge (HeavySharpThresholds.final_six w ha hd hi hne hm t hX)) ht

open Function HeavyActualMinima

/-- The minimum values are distinct on the specified ordinary periodic orbit,
including when its given return time repeats a shorter period. -/
theorem twenty_three_distinct_shortcut_minima {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hper : collatzStep^[p] n = n) (hbad : ¬(n = 1 ∨ n = 2 ∨ n = 4)) :
    ∃ f : Fin 23 → ℕ, Injective f ∧ ∀ i, MinimumVisited n (f i) :=
  distinct_minima_on_given_periodic_orbit hn hp hper hbad twenty_three_le_heavy

end CollatzConjecture.HeavyAlternative
