import Collatz.Community.Ledger.TwentyTwoHeavyMinima

namespace CollatzConjecture.HeavySharpThresholds
open HeavyCyclic HeavyPrefixCheck
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000000
attribute [local irreducible] HeavyPrefixCheck.fast

private theorem screen_269872 : fast 160 4 39 true 2 3 539000 = true := by decide +kernel
theorem exclude_22_269872 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=22) (t : Fin (heavy w).card)
    (hX : endpoint w t < 1078000) : w.length < 269872 := by
  have h := prefix_after_first_odd (lo:=1) screen_269872 (by decide) w ha hd hi t
    (BinaryAlphabet.phaseHeight_pos w hd _) (by omega)
  exact HeavySharpGeo.tail_22_269872 w ha hd hi hm t hX h

private theorem screen_381074 : fast 160 4 59 true 2 3 11755000 = true := by decide +kernel
theorem exclude_22_381074 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=22) (t : Fin (heavy w).card)
    (hX : endpoint w t < 23510000) : w.length < 381074 := by
  have h := prefix_after_first_odd (lo:=1) screen_381074 (by decide) w ha hd hi t
    (BinaryAlphabet.phaseHeight_pos w hd _) (by omega)
  exact HeavySharpGeo.tail_22_381074 w ha hd hi hm t hX h

private theorem screen_571611 : fast 160 3 54 true 2 3 5265000 = true := by decide +kernel
theorem exclude_22_571611 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=22) (t : Fin (heavy w).card)
    (hX : endpoint w t < 10530000) : w.length < 571611 := by
  have h := prefix_after_first_odd (lo:=1) screen_571611 (by decide) w ha hd hi t
    (BinaryAlphabet.phaseHeight_pos w hd _) (by omega)
  exact HeavySharpGeo.tail_22_571611 w ha hd hi hm t hX h

private theorem screen_762148 : fast 160 2 40 true 2 3 2806500 = true := by decide +kernel
theorem exclude_22_762148 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=22) (t : Fin (heavy w).card)
    (hX : endpoint w t < 5613000) : w.length < 762148 := by
  have h := prefix_after_first_odd (lo:=1) screen_762148 (by decide) w ha hd hi t
    (BinaryAlphabet.phaseHeight_pos w hd _) (by omega)
  exact HeavySharpGeo.tail_22_762148 w ha hd hi hm t hX h

private theorem screen_952685 : fast 160 1 23 true 2 3 1563500 = true := by decide +kernel
theorem exclude_22_952685 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=22) (t : Fin (heavy w).card)
    (hX : endpoint w t < 3127000) : w.length < 952685 := by
  have h := prefix_after_first_odd (lo:=1) screen_952685 (by decide) w ha hd hi t
    (BinaryAlphabet.phaseHeight_pos w hd _) (by omega)
  exact HeavySharpGeo.tail_22_952685 w ha hd hi hm t hX h

end CollatzConjecture.HeavySharpThresholds

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

namespace CollatzConjecture.HeavyAlternativeFinalFloor
open FiniteDescentCertificates
attribute [local irreducible] FiniteDescentCertificates.oddCheck

private theorem b0 : oddCheck 349 691499 2500 = true := by decide +kernel
private theorem b1 : oddCheck 349 693999 2500 = true := by decide +kernel
private theorem b2 : oddCheck 349 696499 2500 = true := by decide +kernel
private theorem b3 : oddCheck 349 698999 2500 = true := by decide +kernel
private theorem b4 : oddCheck 349 701499 2500 = true := by decide +kernel
private theorem b5 : oddCheck 349 703999 2500 = true := by decide +kernel
private theorem b6 : oddCheck 349 706499 2500 = true := by decide +kernel
private theorem b7 : oddCheck 349 708999 2500 = true := by decide +kernel
private theorem b8 : oddCheck 349 711499 2500 = true := by decide +kernel
private theorem b9 : oddCheck 349 713999 2500 = true := by decide +kernel
private theorem b10 : oddCheck 349 716499 2500 = true := by decide +kernel
private theorem b11 : oddCheck 349 718999 2500 = true := by decide +kernel
private theorem b12 : oddCheck 349 721499 2500 = true := by decide +kernel
private theorem b13 : oddCheck 349 723999 2500 = true := by decide +kernel
private theorem b14 : oddCheck 349 726499 2500 = true := by decide +kernel
private theorem b15 : oddCheck 349 728999 2500 = true := by decide +kernel
private theorem b16 : oddCheck 349 731499 2500 = true := by decide +kernel
private theorem b17 : oddCheck 349 733999 2500 = true := by decide +kernel
private theorem b18 : oddCheck 349 736499 2500 = true := by decide +kernel
private theorem b19 : oddCheck 349 738999 2500 = true := by decide +kernel
private theorem b20 : oddCheck 349 741499 2500 = true := by decide +kernel
private theorem b21 : oddCheck 349 743999 2500 = true := by decide +kernel
private theorem b22 : oddCheck 349 746499 2500 = true := by decide +kernel
private theorem b23 : oddCheck 349 748999 2500 = true := by decide +kernel
private theorem b24 : oddCheck 349 751499 2500 = true := by decide +kernel
private theorem b25 : oddCheck 349 753999 2500 = true := by decide +kernel
private theorem b26 : oddCheck 349 756499 2500 = true := by decide +kernel
private theorem b27 : oddCheck 349 758999 2500 = true := by decide +kernel
private theorem b28 : oddCheck 349 761499 2500 = true := by decide +kernel
private theorem b29 : oddCheck 349 763999 2500 = true := by decide +kernel
private theorem b30 : oddCheck 349 766499 2500 = true := by decide +kernel
private theorem b31 : oddCheck 349 768999 2500 = true := by decide +kernel
private theorem b32 : oddCheck 349 771499 2500 = true := by decide +kernel
private theorem b33 : oddCheck 349 773999 2500 = true := by decide +kernel
private theorem b34 : oddCheck 349 776499 2500 = true := by decide +kernel
private theorem b35 : oddCheck 349 778999 2500 = true := by decide +kernel
private theorem b36 : oddCheck 349 781499 2500 = true := by decide +kernel
private theorem b37 : oddCheck 349 783999 2500 = true := by decide +kernel
private theorem b38 : oddCheck 349 786499 2500 = true := by decide +kernel
private theorem b39 : oddCheck 349 788999 2500 = true := by decide +kernel
private theorem b40 : oddCheck 349 791499 2500 = true := by decide +kernel
private theorem b41 : oddCheck 349 793999 2500 = true := by decide +kernel
private theorem b42 : oddCheck 349 796499 2500 = true := by decide +kernel
private theorem b43 : oddCheck 349 798999 2500 = true := by decide +kernel
private theorem b44 : oddCheck 349 801499 2500 = true := by decide +kernel
private theorem b45 : oddCheck 349 803999 2500 = true := by decide +kernel
private theorem b46 : oddCheck 349 806499 2500 = true := by decide +kernel
private theorem b47 : oddCheck 349 808999 2500 = true := by decide +kernel
private theorem b48 : oddCheck 349 811499 2500 = true := by decide +kernel
private theorem b49 : oddCheck 349 813999 2500 = true := by decide +kernel
private theorem b50 : oddCheck 349 816499 2500 = true := by decide +kernel
private theorem b51 : oddCheck 349 818999 2500 = true := by decide +kernel
private theorem b52 : oddCheck 349 821499 2500 = true := by decide +kernel
private theorem b53 : oddCheck 349 823999 2500 = true := by decide +kernel
private theorem b54 : oddCheck 349 826499 2500 = true := by decide +kernel

theorem check : oddCheck 349 691499 137500 = true := by
  have h1 : oddCheck 349 691499 5000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=2500) (b:=2500) b0 b1
  have h2 : oddCheck 349 691499 7500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=5000) (b:=2500) h1 b2
  have h3 : oddCheck 349 691499 10000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=7500) (b:=2500) h2 b3
  have h4 : oddCheck 349 691499 12500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=10000) (b:=2500) h3 b4
  have h5 : oddCheck 349 691499 15000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=12500) (b:=2500) h4 b5
  have h6 : oddCheck 349 691499 17500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=15000) (b:=2500) h5 b6
  have h7 : oddCheck 349 691499 20000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=17500) (b:=2500) h6 b7
  have h8 : oddCheck 349 691499 22500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=20000) (b:=2500) h7 b8
  have h9 : oddCheck 349 691499 25000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=22500) (b:=2500) h8 b9
  have h10 : oddCheck 349 691499 27500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=25000) (b:=2500) h9 b10
  have h11 : oddCheck 349 691499 30000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=27500) (b:=2500) h10 b11
  have h12 : oddCheck 349 691499 32500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=30000) (b:=2500) h11 b12
  have h13 : oddCheck 349 691499 35000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=32500) (b:=2500) h12 b13
  have h14 : oddCheck 349 691499 37500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=35000) (b:=2500) h13 b14
  have h15 : oddCheck 349 691499 40000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=37500) (b:=2500) h14 b15
  have h16 : oddCheck 349 691499 42500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=40000) (b:=2500) h15 b16
  have h17 : oddCheck 349 691499 45000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=42500) (b:=2500) h16 b17
  have h18 : oddCheck 349 691499 47500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=45000) (b:=2500) h17 b18
  have h19 : oddCheck 349 691499 50000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=47500) (b:=2500) h18 b19
  have h20 : oddCheck 349 691499 52500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=50000) (b:=2500) h19 b20
  have h21 : oddCheck 349 691499 55000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=52500) (b:=2500) h20 b21
  have h22 : oddCheck 349 691499 57500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=55000) (b:=2500) h21 b22
  have h23 : oddCheck 349 691499 60000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=57500) (b:=2500) h22 b23
  have h24 : oddCheck 349 691499 62500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=60000) (b:=2500) h23 b24
  have h25 : oddCheck 349 691499 65000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=62500) (b:=2500) h24 b25
  have h26 : oddCheck 349 691499 67500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=65000) (b:=2500) h25 b26
  have h27 : oddCheck 349 691499 70000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=67500) (b:=2500) h26 b27
  have h28 : oddCheck 349 691499 72500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=70000) (b:=2500) h27 b28
  have h29 : oddCheck 349 691499 75000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=72500) (b:=2500) h28 b29
  have h30 : oddCheck 349 691499 77500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=75000) (b:=2500) h29 b30
  have h31 : oddCheck 349 691499 80000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=77500) (b:=2500) h30 b31
  have h32 : oddCheck 349 691499 82500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=80000) (b:=2500) h31 b32
  have h33 : oddCheck 349 691499 85000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=82500) (b:=2500) h32 b33
  have h34 : oddCheck 349 691499 87500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=85000) (b:=2500) h33 b34
  have h35 : oddCheck 349 691499 90000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=87500) (b:=2500) h34 b35
  have h36 : oddCheck 349 691499 92500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=90000) (b:=2500) h35 b36
  have h37 : oddCheck 349 691499 95000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=92500) (b:=2500) h36 b37
  have h38 : oddCheck 349 691499 97500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=95000) (b:=2500) h37 b38
  have h39 : oddCheck 349 691499 100000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=97500) (b:=2500) h38 b39
  have h40 : oddCheck 349 691499 102500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=100000) (b:=2500) h39 b40
  have h41 : oddCheck 349 691499 105000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=102500) (b:=2500) h40 b41
  have h42 : oddCheck 349 691499 107500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=105000) (b:=2500) h41 b42
  have h43 : oddCheck 349 691499 110000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=107500) (b:=2500) h42 b43
  have h44 : oddCheck 349 691499 112500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=110000) (b:=2500) h43 b44
  have h45 : oddCheck 349 691499 115000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=112500) (b:=2500) h44 b45
  have h46 : oddCheck 349 691499 117500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=115000) (b:=2500) h45 b46
  have h47 : oddCheck 349 691499 120000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=117500) (b:=2500) h46 b47
  have h48 : oddCheck 349 691499 122500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=120000) (b:=2500) h47 b48
  have h49 : oddCheck 349 691499 125000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=122500) (b:=2500) h48 b49
  have h50 : oddCheck 349 691499 127500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=125000) (b:=2500) h49 b50
  have h51 : oddCheck 349 691499 130000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=127500) (b:=2500) h50 b51
  have h52 : oddCheck 349 691499 132500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=130000) (b:=2500) h51 b52
  have h53 : oddCheck 349 691499 135000 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=132500) (b:=2500) h52 b53
  have h54 : oddCheck 349 691499 137500 = true := oddCheck_concat (H:=349) (lo:=691499) (a:=135000) (b:=2500) h53 b54
  exact h54

theorem reaches_one {n : ℕ} (hn : 0< n) (hc : n< 1658000) : ReachesOne n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases old : n < 1383000
    · exact HeavyAlternativeUpperFloor.reaches_one hn old
    by_cases heven : Even n
    · obtain ⟨a,i,j,ha,han,hmeet⟩ := meetsSmaller_of_even (by omega) heven
      exact reaches_one_of_meeting hmeet (ih a han ha (by omega))
    have hodd : n%2=1 := by rw [Nat.even_iff] at heven; omega
    let j := (n-1383001)/2
    have hj : j< 137500 := by dsimp [j]; omega
    have heq : 2*(691499+j)+3=n := by dsimp [j]; omega
    obtain ⟨k,_,hp,hl⟩ := (oddCheck_spec 349 691499 137500).mp check j hj
    rw [heq] at hp hl
    exact reaches_one_of_meeting (j:=0) (by rfl) (ih _ hl hp (by omega))

end CollatzConjecture.HeavyAlternativeFinalFloor

namespace CollatzConjecture.HeavyAlternative
open HeavyCyclic Heavy22Shapes HeavySharpThresholds HeavyPrefix

/-- Two exact shapes remain at twenty-two heavy edges. The second requires six
consecutive episodes totaling at least 86 odd steps from the indicated endpoint. -/
theorem twenty_two_remaining_shapes (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0< cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (hm : (heavy w).card=22) :
    (w.length=79335 ∧ w.sum=125743 ∧ ∃ t, endpoint w t< 1658000) ∨
    (w.length=190537 ∧ w.sum=301994 ∧
      ∃ t, endpoint w t< 78010000 ∧ 85< prefixRun w t 6) := by
  rcases shape_of_twenty_two w ha hd hi hne hm with
    ⟨hk,hs⟩ | ⟨hk,hs⟩ | ⟨hk,hs⟩ | ⟨hk,hs⟩ | ⟨hk,hs⟩ | ⟨hk,hs⟩ | ⟨hk,hs⟩
  · exact .inl ⟨hk,hs,endpoint_small_79335 w ha hd hi hm hk⟩
  · obtain ⟨t,ht⟩ := endpoint_small_190537 w ha hd hi hm hk
    refine .inr ⟨hk,hs,t,ht,?_⟩
    by_contra! h
    have hu := HeavySharpGeo.tail_22_190537 w ha hd hi hm t ht h
    omega
  · obtain ⟨t,ht⟩ := endpoint_small_381074 w ha hd hi hm hk hs
    have hu := exclude_22_381074 w ha hd hi hm t ht
    omega
  · obtain ⟨t,ht⟩ := endpoint_small_571611 w ha hd hi hm hk hs
    have hu := exclude_22_571611 w ha hd hi hm t ht
    omega
  · obtain ⟨t,ht⟩ := endpoint_small_762148 w ha hd hi hm hk hs
    have hu := exclude_22_762148 w ha hd hi hm t ht
    omega
  · obtain ⟨t,ht⟩ := endpoint_small_952685 w ha hd hi hm hk hs
    have hu := exclude_22_952685 w ha hd hi hm t ht
    omega
  · obtain ⟨t,ht⟩ := endpoint_small_269872 w ha hd hi hm hk hs
    have hu := exclude_22_269872 w ha hd hi hm t ht
    omega

/-- The verified lower interval removes the first of the two remaining shapes. -/
theorem twenty_two_remaining_shape_of_floor (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0< cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (hm : (heavy w).card=22) (floor : ∀ {n : ℕ}, 0< n → n< 1658000 → ReachesOne n) :
    w.length=190537 ∧ w.sum=301994 ∧ ∃ t, endpoint w t< 78010000 ∧ 85< prefixRun w t 6 := by
  rcases twenty_two_remaining_shapes w ha hd hi hne hm with ⟨_,_,t,ht⟩ | h
  · exact (endpoint_not_reachesOne w ha hd hi hne t (floor (BinaryAlphabet.phaseHeight_pos w hd _) ht)).elim
  · exact h

end CollatzConjecture.HeavyAlternative

namespace CollatzConjecture.HeavyAlternative
open HeavyCyclic HeavyPrefix

/-- A nontrivial twenty-two-heavy word must have one exact period and exponent
sum, with a large six-episode total from a bounded endpoint on that word. -/
theorem twenty_two_last_shape (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0< cycleDenominator w) (hi : (cycleRoot w).den=1) (hne : cycleRoot w≠1)
    (hm : (heavy w).card=22) :
    w.length=190537 ∧ w.sum=301994 ∧ ∃ t, endpoint w t< 78010000 ∧ 85< prefixRun w t 6 :=
  twenty_two_remaining_shape_of_floor w ha hd hi hne hm HeavyAlternativeFinalFloor.reaches_one

end CollatzConjecture.HeavyAlternative
