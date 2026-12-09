import Collatz.Community.Ledger.TwentyOneHeavyMinima

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000000

namespace CollatzConjecture.HeavyAlternativeUpperFloor
open FiniteDescentCertificates
attribute [local irreducible] FiniteDescentCertificates.oddCheck

private theorem b0 : oddCheck 365 552999 2500 = true := by decide +kernel
private theorem b1 : oddCheck 365 555499 2500 = true := by decide +kernel
private theorem b2 : oddCheck 365 557999 2500 = true := by decide +kernel
private theorem b3 : oddCheck 365 560499 2500 = true := by decide +kernel
private theorem b4 : oddCheck 365 562999 2500 = true := by decide +kernel
private theorem b5 : oddCheck 365 565499 2500 = true := by decide +kernel
private theorem b6 : oddCheck 365 567999 2500 = true := by decide +kernel
private theorem b7 : oddCheck 365 570499 2500 = true := by decide +kernel
private theorem b8 : oddCheck 365 572999 2500 = true := by decide +kernel
private theorem b9 : oddCheck 365 575499 2500 = true := by decide +kernel
private theorem b10 : oddCheck 365 577999 2500 = true := by decide +kernel
private theorem b11 : oddCheck 365 580499 2500 = true := by decide +kernel
private theorem b12 : oddCheck 365 582999 2500 = true := by decide +kernel
private theorem b13 : oddCheck 365 585499 2500 = true := by decide +kernel
private theorem b14 : oddCheck 365 587999 2500 = true := by decide +kernel
private theorem b15 : oddCheck 365 590499 2500 = true := by decide +kernel
private theorem b16 : oddCheck 365 592999 2500 = true := by decide +kernel
private theorem b17 : oddCheck 365 595499 2500 = true := by decide +kernel
private theorem b18 : oddCheck 365 597999 2500 = true := by decide +kernel
private theorem b19 : oddCheck 365 600499 2500 = true := by decide +kernel
private theorem b20 : oddCheck 365 602999 2500 = true := by decide +kernel
private theorem b21 : oddCheck 365 605499 2500 = true := by decide +kernel
private theorem b22 : oddCheck 365 607999 2500 = true := by decide +kernel
private theorem b23 : oddCheck 365 610499 2500 = true := by decide +kernel
private theorem b24 : oddCheck 365 612999 2500 = true := by decide +kernel
private theorem b25 : oddCheck 365 615499 2500 = true := by decide +kernel
private theorem b26 : oddCheck 365 617999 2500 = true := by decide +kernel
private theorem b27 : oddCheck 365 620499 2500 = true := by decide +kernel
private theorem b28 : oddCheck 365 622999 2500 = true := by decide +kernel
private theorem b29 : oddCheck 365 625499 2500 = true := by decide +kernel
private theorem b30 : oddCheck 365 627999 2500 = true := by decide +kernel
private theorem b31 : oddCheck 365 630499 2500 = true := by decide +kernel
private theorem b32 : oddCheck 365 632999 2500 = true := by decide +kernel
private theorem b33 : oddCheck 365 635499 2500 = true := by decide +kernel
private theorem b34 : oddCheck 365 637999 2500 = true := by decide +kernel
private theorem b35 : oddCheck 365 640499 2500 = true := by decide +kernel
private theorem b36 : oddCheck 365 642999 2500 = true := by decide +kernel
private theorem b37 : oddCheck 365 645499 2500 = true := by decide +kernel
private theorem b38 : oddCheck 365 647999 2500 = true := by decide +kernel
private theorem b39 : oddCheck 365 650499 2500 = true := by decide +kernel
private theorem b40 : oddCheck 365 652999 2500 = true := by decide +kernel
private theorem b41 : oddCheck 365 655499 2500 = true := by decide +kernel
private theorem b42 : oddCheck 365 657999 2500 = true := by decide +kernel
private theorem b43 : oddCheck 365 660499 2500 = true := by decide +kernel
private theorem b44 : oddCheck 365 662999 2500 = true := by decide +kernel
private theorem b45 : oddCheck 365 665499 2500 = true := by decide +kernel
private theorem b46 : oddCheck 365 667999 2500 = true := by decide +kernel
private theorem b47 : oddCheck 365 670499 2500 = true := by decide +kernel
private theorem b48 : oddCheck 365 672999 2500 = true := by decide +kernel
private theorem b49 : oddCheck 365 675499 2500 = true := by decide +kernel
private theorem b50 : oddCheck 365 677999 2500 = true := by decide +kernel
private theorem b51 : oddCheck 365 680499 2500 = true := by decide +kernel
private theorem b52 : oddCheck 365 682999 2500 = true := by decide +kernel
private theorem b53 : oddCheck 365 685499 2500 = true := by decide +kernel
private theorem b54 : oddCheck 365 687999 2500 = true := by decide +kernel
private theorem b55 : oddCheck 365 690499 1000 = true := by decide +kernel

theorem check : oddCheck 365 552999 138500 = true := by
  have h1 : oddCheck 365 552999 5000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=2500) (b:=2500) b0 b1
  have h2 : oddCheck 365 552999 7500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=5000) (b:=2500) h1 b2
  have h3 : oddCheck 365 552999 10000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=7500) (b:=2500) h2 b3
  have h4 : oddCheck 365 552999 12500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=10000) (b:=2500) h3 b4
  have h5 : oddCheck 365 552999 15000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=12500) (b:=2500) h4 b5
  have h6 : oddCheck 365 552999 17500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=15000) (b:=2500) h5 b6
  have h7 : oddCheck 365 552999 20000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=17500) (b:=2500) h6 b7
  have h8 : oddCheck 365 552999 22500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=20000) (b:=2500) h7 b8
  have h9 : oddCheck 365 552999 25000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=22500) (b:=2500) h8 b9
  have h10 : oddCheck 365 552999 27500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=25000) (b:=2500) h9 b10
  have h11 : oddCheck 365 552999 30000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=27500) (b:=2500) h10 b11
  have h12 : oddCheck 365 552999 32500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=30000) (b:=2500) h11 b12
  have h13 : oddCheck 365 552999 35000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=32500) (b:=2500) h12 b13
  have h14 : oddCheck 365 552999 37500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=35000) (b:=2500) h13 b14
  have h15 : oddCheck 365 552999 40000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=37500) (b:=2500) h14 b15
  have h16 : oddCheck 365 552999 42500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=40000) (b:=2500) h15 b16
  have h17 : oddCheck 365 552999 45000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=42500) (b:=2500) h16 b17
  have h18 : oddCheck 365 552999 47500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=45000) (b:=2500) h17 b18
  have h19 : oddCheck 365 552999 50000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=47500) (b:=2500) h18 b19
  have h20 : oddCheck 365 552999 52500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=50000) (b:=2500) h19 b20
  have h21 : oddCheck 365 552999 55000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=52500) (b:=2500) h20 b21
  have h22 : oddCheck 365 552999 57500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=55000) (b:=2500) h21 b22
  have h23 : oddCheck 365 552999 60000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=57500) (b:=2500) h22 b23
  have h24 : oddCheck 365 552999 62500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=60000) (b:=2500) h23 b24
  have h25 : oddCheck 365 552999 65000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=62500) (b:=2500) h24 b25
  have h26 : oddCheck 365 552999 67500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=65000) (b:=2500) h25 b26
  have h27 : oddCheck 365 552999 70000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=67500) (b:=2500) h26 b27
  have h28 : oddCheck 365 552999 72500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=70000) (b:=2500) h27 b28
  have h29 : oddCheck 365 552999 75000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=72500) (b:=2500) h28 b29
  have h30 : oddCheck 365 552999 77500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=75000) (b:=2500) h29 b30
  have h31 : oddCheck 365 552999 80000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=77500) (b:=2500) h30 b31
  have h32 : oddCheck 365 552999 82500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=80000) (b:=2500) h31 b32
  have h33 : oddCheck 365 552999 85000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=82500) (b:=2500) h32 b33
  have h34 : oddCheck 365 552999 87500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=85000) (b:=2500) h33 b34
  have h35 : oddCheck 365 552999 90000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=87500) (b:=2500) h34 b35
  have h36 : oddCheck 365 552999 92500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=90000) (b:=2500) h35 b36
  have h37 : oddCheck 365 552999 95000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=92500) (b:=2500) h36 b37
  have h38 : oddCheck 365 552999 97500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=95000) (b:=2500) h37 b38
  have h39 : oddCheck 365 552999 100000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=97500) (b:=2500) h38 b39
  have h40 : oddCheck 365 552999 102500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=100000) (b:=2500) h39 b40
  have h41 : oddCheck 365 552999 105000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=102500) (b:=2500) h40 b41
  have h42 : oddCheck 365 552999 107500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=105000) (b:=2500) h41 b42
  have h43 : oddCheck 365 552999 110000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=107500) (b:=2500) h42 b43
  have h44 : oddCheck 365 552999 112500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=110000) (b:=2500) h43 b44
  have h45 : oddCheck 365 552999 115000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=112500) (b:=2500) h44 b45
  have h46 : oddCheck 365 552999 117500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=115000) (b:=2500) h45 b46
  have h47 : oddCheck 365 552999 120000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=117500) (b:=2500) h46 b47
  have h48 : oddCheck 365 552999 122500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=120000) (b:=2500) h47 b48
  have h49 : oddCheck 365 552999 125000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=122500) (b:=2500) h48 b49
  have h50 : oddCheck 365 552999 127500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=125000) (b:=2500) h49 b50
  have h51 : oddCheck 365 552999 130000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=127500) (b:=2500) h50 b51
  have h52 : oddCheck 365 552999 132500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=130000) (b:=2500) h51 b52
  have h53 : oddCheck 365 552999 135000 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=132500) (b:=2500) h52 b53
  have h54 : oddCheck 365 552999 137500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=135000) (b:=2500) h53 b54
  have h55 : oddCheck 365 552999 138500 = true := oddCheck_concat (H:=365) (lo:=552999) (a:=137500) (b:=1000) h54 b55
  exact h55

theorem reaches_one {n : ℕ} (hn : 0< n) (hc : n< 1383000) : ReachesOne n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases old : n < 1106000
    · exact HeavyAlternativeFloor.reaches_one hn old
    by_cases heven : Even n
    · obtain ⟨a,i,j,ha,han,hmeet⟩ := meetsSmaller_of_even (by omega) heven
      exact reaches_one_of_meeting hmeet (ih a han ha (by omega))
    have hodd : n%2=1 := by rw [Nat.even_iff] at heven; omega
    let j := (n-1106001)/2
    have hj : j< 138500 := by dsimp [j]; omega
    have heq : 2*(552999+j)+3=n := by dsimp [j]; omega
    obtain ⟨k,_,hp,hl⟩ := (oddCheck_spec 365 552999 138500).mp check j hj
    rw [heq] at hp hl
    exact reaches_one_of_meeting (j:=0) (by rfl) (ih _ hl hp (by omega))

end CollatzConjecture.HeavyAlternativeUpperFloor

namespace CollatzConjecture.HeavyExtraTails
open HeavyCyclic HeavyPrefix Finset
set_option exponentiation.threshold 600

theorem tail_21_79335 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=21) (t : Fin (heavy w).card)
    (hX : endpoint w t < 1383000) (hU : prefixRun w t 6 ≤ 43) : w.length < 79335 := by
  have h := tail_bound w ha hd hi t 6 15 43 1383000 183 4 (by omega) hX hU (by decide) (by norm_num)
  have hc : (43:ℝ) + ∑ j ∈ range 15, (1.585:ℝ)^j * ((183:ℝ)/4) < 79335 := by
    norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

theorem tail_21_190537 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=21) (t : Fin (heavy w).card)
    (hX : endpoint w t < 62410000) (hU : prefixRun w t 5 ≤ 74) : w.length < 190537 := by
  have h := tail_bound w ha hd hi t 5 16 74 62410000 277 4 (by omega) hX hU (by decide) (by norm_num)
  have hc : (74:ℝ) + ∑ j ∈ range 16, (1.585:ℝ)^j * ((277:ℝ)/4) < 190537 := by
    norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

theorem tail_21_381074 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=21) (t : Fin (heavy w).card)
    (hX : endpoint w t < 15670000) (hU : prefixRun w t 3 ≤ 53) : w.length < 381074 := by
  have h := tail_bound w ha hd hi t 3 18 53 15670000 220 4 (by omega) hX hU (by decide) (by norm_num)
  have hc : (53:ℝ) + ∑ j ∈ range 18, (1.585:ℝ)^j * ((220:ℝ)/4) < 381074 := by
    norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

theorem tail_21_571611 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=21) (t : Fin (heavy w).card)
    (hX : endpoint w t < 5270000) (hU : prefixRun w t 2 ≤ 32) : w.length < 571611 := by
  have h := tail_bound w ha hd hi t 2 19 32 5270000 165 4 (by omega) hX hU (by decide) (by norm_num)
  have hc : (32:ℝ) + ∑ j ∈ range 19, (1.585:ℝ)^j * ((165:ℝ)/4) < 571611 := by
    norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

theorem tail_22_79335 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=22) (t : Fin (heavy w).card)
    (hX : endpoint w t < 1658000) (hU : prefixRun w t 8 ≤ 89) : w.length < 79335 := by
  have h := tail_bound w ha hd hi t 8 14 89 1658000 291 4 (by omega) hX hU (by decide) (by norm_num)
  have hc : (89:ℝ) + ∑ j ∈ range 14, (1.585:ℝ)^j * ((291:ℝ)/4) < 79335 := by
    norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

theorem tail_22_190537 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=22) (t : Fin (heavy w).card)
    (hX : endpoint w t < 78010000) (hU : prefixRun w t 6 ≤ 74) : w.length < 190537 := by
  have h := tail_bound w ha hd hi t 6 16 74 78010000 279 4 (by omega) hX hU (by decide) (by norm_num)
  have hc : (74:ℝ) + ∑ j ∈ range 16, (1.585:ℝ)^j * ((279:ℝ)/4) < 190537 := by
    norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

theorem tail_22_269872 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=22) (t : Fin (heavy w).card)
    (hX : endpoint w t < 1078000) (hU : prefixRun w t 5 ≤ 72) : w.length < 269872 := by
  have h := tail_bound w ha hd hi t 5 17 72 1078000 249 4 (by omega) hX hU (by decide) (by norm_num)
  have hc : (72:ℝ) + ∑ j ∈ range 17, (1.585:ℝ)^j * ((249:ℝ)/4) < 269872 := by
    norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

theorem tail_22_381074 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=22) (t : Fin (heavy w).card)
    (hX : endpoint w t < 23510000) (hU : prefixRun w t 4 ≤ 52) : w.length < 381074 := by
  have h := tail_bound w ha hd hi t 4 18 52 23510000 220 4 (by omega) hX hU (by decide) (by norm_num)
  have hc : (52:ℝ) + ∑ j ∈ range 18, (1.585:ℝ)^j * ((220:ℝ)/4) < 381074 := by
    norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

theorem tail_22_571611 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=22) (t : Fin (heavy w).card)
    (hX : endpoint w t < 10530000) (hU : prefixRun w t 3 ≤ 49) : w.length < 571611 := by
  have h := tail_bound w ha hd hi t 3 19 49 10530000 208 4 (by omega) hX hU (by decide) (by norm_num)
  have hc : (49:ℝ) + ∑ j ∈ range 19, (1.585:ℝ)^j * ((208:ℝ)/4) < 571611 := by
    norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

theorem tail_22_762148 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=22) (t : Fin (heavy w).card)
    (hX : endpoint w t < 5613000) (hU : prefixRun w t 3 ≤ 81) : w.length < 762148 := by
  have h := tail_bound w ha hd hi t 3 19 81 5613000 280 4 (by omega) hX hU (by decide) (by norm_num)
  have hc : (81:ℝ) + ∑ j ∈ range 19, (1.585:ℝ)^j * ((280:ℝ)/4) < 762148 := by
    norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

theorem tail_22_952685 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=22) (t : Fin (heavy w).card)
    (hX : endpoint w t < 3127000) (hU : prefixRun w t 2 ≤ 32) : w.length < 952685 := by
  have h := tail_bound w ha hd hi t 2 20 32 3127000 162 4 (by omega) hX hU (by decide) (by norm_num)
  have hc : (32:ℝ) + ∑ j ∈ range 20, (1.585:ℝ)^j * ((162:ℝ)/4) < 952685 := by
    norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

end CollatzConjecture.HeavyExtraTails

namespace CollatzConjecture.HeavyPrefix
open HeavyCyclic Finset Fin.NatCast

private theorem phase_cast_for_tail {m : ℕ} [NeZero m] (t : Fin m) (j : ℕ) :
    phase t j = t + (j : Fin m) := by
  induction j with
  | zero => simp [phase]
  | succ j ih => simp [phase, ih, finRotate_apply, add_assoc]

private theorem full_prefix_for_tail (w : List ℕ) (t : Fin (heavy w).card) :
    prefixRun w t (heavy w).card = w.length := by
  have hpos := t.pos
  let : NeZero (heavy w).card := ⟨hpos.ne'⟩
  unfold prefixRun
  rw [← Fin.sum_univ_eq_sum_range]
  let e : Equiv.Perm (Fin (heavy w).card) := Equiv.addLeft t
  calc
    _ = ∑ i : Fin (heavy w).card, episodeLength w (e i) := by
      apply sum_congr rfl
      intro i _
      simp only [phase_cast_for_tail, Fin.cast_val_eq_self]
      rfl
    _ = ∑ i : Fin (heavy w).card, episodeLength w i := Equiv.sum_comp e _
    _ = _ := sum_episodeLength w (card_pos.mp hpos)

/-- A bound on the height after a prefix controls the remaining period. -/
theorem tail_bound_of_height_from_prefix (w : List ℕ) (ha : ∀ a ∈ w, 0 < a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den = 1)
    (t : Fin (heavy w).card) (J D U L q : ℕ)
    (hcard : J + D = (heavy w).card) (hU : prefixRun w t J ≤ U)
    (hq : 0 < q) (hs : ((endpoint w (phase t J) : ℝ) + 1)^q ≤ (2 : ℝ)^L) :
    (w.length : ℝ) ≤ U + ∑ j ∈ range D, (1.585 : ℝ)^j * ((L : ℝ) / q) := by
  have hl := Real.log_le_log (by positivity) hs
  rw [Real.log_pow, Real.log_pow] at hl
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hclock : HeavyClipActual.clock w (phase t J) ≤ (L : ℝ) / q := by
    unfold HeavyClipActual.clock
    rw [div_le_div_iff₀ h₂ hq']
    linarith
  have htail (i : ℕ) :
      HeavyClipActual.clock w (phase t (J + i)) ≤ (1.585 : ℝ)^i * ((L : ℝ) / q) := by
    induction i with
    | zero => simpa using hclock
    | succ i ih =>
      have h := HeavyClipActual.clock_step w ha hd hi (phase t (J + i))
      apply h.trans
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by norm_num)
  have hterm (i : ℕ) :
      (episodeLength w (phase t (J + i)) : ℝ) ≤ (1.585 : ℝ)^i * ((L : ℝ) / q) :=
    (HeavyClipActual.episode_le_clock w ha hd hi _).trans (htail i)
  have hsum := sum_le_sum (s := range D) (fun i _ => hterm i)
  have hfull := full_prefix_for_tail w t
  rw [← hcard, prefixRun, sum_range_add] at hfull
  have hshort : (∑ j ∈ range J, episodeLength w (phase t j)) ≤ U := hU
  have htotal : (w.length : ℝ) =
      (∑ j ∈ range J, (episodeLength w (phase t j) : ℝ)) +
      (∑ j ∈ range D, (episodeLength w (phase t (J + j)) : ℝ)) := by
    exact_mod_cast hfull.symm
  have hshort' : (∑ j ∈ range J, (episodeLength w (phase t j) : ℝ)) ≤ U := by
    exact_mod_cast hshort
  linarith

end CollatzConjecture.HeavyPrefix

namespace CollatzConjecture.HeavySharpGeo
open HeavyCyclic HeavyPrefix Finset

theorem half_tail (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (t : Fin (heavy w).card) (J D U X L q : ℕ)
    (hcard : J+D=(heavy w).card) (hX : endpoint w t< X) (hU : prefixRun w t J≤ U)
    (hq : 0< q) (hbit : (((3/2:ℝ)^U)*(X+2^J)/2^J)^q ≤ (2:ℝ)^L) :
    (w.length:ℝ) ≤ U + ∑ j ∈ range D,(1.585:ℝ)^j*((L:ℝ)/q) := by
  have h := prefix_height_halving w ha hd hi t J
  have hx' : (endpoint w t:ℝ)+2^J ≤ (X:ℝ)+2^J := by gcongr
  have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤ 3/2) hU
  have hb := h.trans (mul_le_mul hu hx' (by positivity) (by positivity))
  have he : (endpoint w (phase t J):ℝ)+1 ≤ (3/2:ℝ)^U*(X+2^J)/2^J := by
    rw [le_div_iff₀ (by positivity : (0:ℝ)< 2^J)];linarith
  exact tail_bound_of_height_from_prefix w ha hd hi t J D U L q hcard hU hq
    ((pow_le_pow_left₀ (by positivity) he q).trans hbit)
set_option exponentiation.threshold 1000

theorem tail_21_190537 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=21) (t : Fin (heavy w).card)
    (hX : endpoint w t < 62410000) (hU : prefixRun w t 4 ≤ 38) : w.length < 190537 := by
  have h := half_tail w ha hd hi t 4 17 38 62410000 353 8 (by omega) hX hU (by decide) (by norm_num)
  have hc : (38:ℝ) + ∑ i ∈ range 17, (1.585:ℝ)^i * ((353:ℝ)/8) < 190537 := by norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

theorem tail_22_79335 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=22) (t : Fin (heavy w).card)
    (hX : endpoint w t < 1658000) (hU : prefixRun w t 7 ≤ 55) : w.length < 79335 := by
  have h := half_tail w ha hd hi t 7 15 55 1658000 367 8 (by omega) hX hU (by decide) (by norm_num)
  have hc : (55:ℝ) + ∑ i ∈ range 15, (1.585:ℝ)^i * ((367:ℝ)/8) < 79335 := by norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

theorem tail_22_190537 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=22) (t : Fin (heavy w).card)
    (hX : endpoint w t < 78010000) (hU : prefixRun w t 6 ≤ 85) : w.length < 190537 := by
  have h := half_tail w ha hd hi t 6 16 85 78010000 560 8 (by omega) hX hU (by decide) (by norm_num)
  have hc : (85:ℝ) + ∑ i ∈ range 16, (1.585:ℝ)^i * ((560:ℝ)/8) < 190537 := by norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

theorem tail_22_269872 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=22) (t : Fin (heavy w).card)
    (hX : endpoint w t < 1078000) (hU : prefixRun w t 4 ≤ 40) : w.length < 269872 := by
  have h := half_tail w ha hd hi t 4 18 40 1078000 316 8 (by omega) hX hU (by decide) (by norm_num)
  have hc : (40:ℝ) + ∑ i ∈ range 18, (1.585:ℝ)^i * ((316:ℝ)/8) < 269872 := by norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

theorem tail_22_381074 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=22) (t : Fin (heavy w).card)
    (hX : endpoint w t < 23510000) (hU : prefixRun w t 4 ≤ 60) : w.length < 381074 := by
  have h := half_tail w ha hd hi t 4 18 60 23510000 445 8 (by omega) hX hU (by decide) (by norm_num)
  have hc : (60:ℝ) + ∑ i ∈ range 18, (1.585:ℝ)^i * ((445:ℝ)/8) < 381074 := by norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

theorem tail_22_571611 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=22) (t : Fin (heavy w).card)
    (hX : endpoint w t < 10530000) (hU : prefixRun w t 3 ≤ 55) : w.length < 571611 := by
  have h := half_tail w ha hd hi t 3 19 55 10530000 421 8 (by omega) hX hU (by decide) (by norm_num)
  have hc : (55:ℝ) + ∑ i ∈ range 19, (1.585:ℝ)^i * ((421:ℝ)/8) < 571611 := by norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

theorem tail_22_762148 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=22) (t : Fin (heavy w).card)
    (hX : endpoint w t < 5613000) (hU : prefixRun w t 2 ≤ 41) : w.length < 762148 := by
  have h := half_tail w ha hd hi t 2 20 41 5613000 356 8 (by omega) hX hU (by decide) (by norm_num)
  have hc : (41:ℝ) + ∑ i ∈ range 20, (1.585:ℝ)^i * ((356:ℝ)/8) < 762148 := by norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

theorem tail_22_952685 (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (hm : (heavy w).card=22) (t : Fin (heavy w).card)
    (hX : endpoint w t < 3127000) (hU : prefixRun w t 1 ≤ 24) : w.length < 952685 := by
  have h := half_tail w ha hd hi t 1 21 24 3127000 277 8 (by omega) hX hU (by decide) (by norm_num)
  have hc : (24:ℝ) + ∑ i ∈ range 21, (1.585:ℝ)^i * ((277:ℝ)/8) < 952685 := by norm_num [sum_range_succ]
  exact_mod_cast h.trans_lt hc

end CollatzConjecture.HeavySharpGeo

namespace CollatzConjecture.HeavyPrefixCheck
open HeavyCyclic HeavyPrefix

theorem actual_prefix_of_fast {d j k lo width} (hs : fast d j k false lo 1 width=true)
    (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (t : Fin (heavy w).card)
    (hl : lo≤ endpoint w t) (hu : endpoint w t≤ lo+width) : prefixRun w t j≤ k := by
  rw [fast_eq] at hs
  have ht := HeavyPrefixActual.trace_actual_prefix w ha hd hi t j
  apply screen_sound hs (i:=endpoint w t-lo) (by omega) (le_refl j)
  rwa [show lo+1*(endpoint w t-lo)=endpoint w t by omega]
end CollatzConjecture.HeavyPrefixCheck

namespace CollatzConjecture.HeavyPrefixCheck
open HeavyCyclic HeavyPrefix
theorem actual_three_37 (w : List ℕ) (ha : ∀ a ∈ w, 0 < a) (hd : 0 < cycleDenominator w)
    (hi : (cycleRoot w).den=1) (t : Fin (heavy w).card)
    (hl : 1000000 < endpoint w t) (hu : endpoint w t ≤ 46810000) : prefixRun w t 3 ≤ 37 :=
  actual_prefix_of_fast trial1 w ha hd hi t (by omega) (by omega)
end CollatzConjecture.HeavyPrefixCheck

namespace CollatzConjecture.HeavyPrefixCheck
open HeavyCyclic HeavyPrefix

theorem prefix_after_first_odd {d J K lo width : ℕ}
    (h : fast d J K true ((3*lo+1)/2) 3 width = true) (hlo : lo%2=1)
    (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (t : Fin (heavy w).card)
    (hl : lo≤ endpoint w t) (hu : endpoint w t≤ lo+2*width+1) :
    prefixRun w t J≤ K+1 := by
  rw [fast_eq] at h
  have tr := HeavyPrefixActual.trace_actual_prefix w ha hd hi t J
  have ed := HeavyEpisode.start_dvd (episodeLength_pos w t) (exponent_heavy w _)
    (consecutive_episode w ha hd hi t)
  have ev : 2 ∣ endpoint w t + 1 := dvd_trans
    (show 2^1 ∣ 2^(episodeLength w t) from pow_dvd_pow 2 (episodeLength_pos w t)) ed
  have odd : endpoint w t % 2=1 := by omega
  generalize hn : endpoint w t = n at tr odd hl hu
  generalize hv : prefixRun w t J=v at tr ⊢
  cases tr with
  | nil => omega
  | even he _ => omega
  | @odd _ _ v _ _ t' =>
    let i := (n-lo)/2
    have heq : n=lo+2*i := by dsimp [i]; omega
    have harg : (3*n+1)/2=(3*lo+1)/2+3*i := by
      rw [heq,show 3*(lo+2*i)+1=(3*lo+1)+2*(3*i) by ring]
      omega
    rw [harg] at t'
    have hb := screen_sound h (i:=i) (by omega) (le_refl _) t'
    omega

end CollatzConjecture.HeavyPrefixCheck

namespace CollatzConjecture.HeavyPrefixCheck
structure State where
  d : ℕ
  j : ℕ
  k : ℕ
  p : Bool
  b : ℕ
  c : ℕ
  q : ℕ
structure Accepted (a : State) : Prop where
  ok : screen a.d a.j a.k a.p a.b a.c a.q = true

def transition (d j k : ℕ) (p : Bool) (c z q : ℕ) : State :=
  if z%2=0 then ⟨d, if p then j-1 else j, k,false,z/2,c,q⟩
  else ⟨d,j,k-1,true,(3*z+1)/2,3*c,q⟩

private theorem pass_child {d j k p c z q} (hp : 0< k)
    (h : Accepted (transition d j k p c z q)) :
    child d j k p c z q=true := by
  have ok := h.ok
  by_cases hz : z%2=0
  · simpa [child,transition,hz] using ok
  · simpa [child,transition,hz,Nat.ne_zero_of_lt hp] using ok

theorem Accepted.join {d j k : ℕ} {p : Bool} {b c q : ℕ} (hp : 0< k)
    (hl : Accepted (transition d j k p c b (q/2)))
    (hr : Accepted (transition d j k p c (b+c) ((q-1)/2))) :
    Accepted ⟨d+1,j,k,p,b,c,q⟩ :=
  ⟨of_children (pass_child hp hl) (Or.inr (pass_child hp hr))⟩
end CollatzConjecture.HeavyPrefixCheck

namespace CollatzConjecture.HeavyPrefixCheck
open HeavyCyclic HeavyPrefix
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000000
attribute [local irreducible] fast screen
private theorem pc00 : Accepted ⟨158, 3, 36, true, 1125002, 9, 7676249⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc0100 : Accepted ⟨156, 3, 36, true, 281252, 9, 1919062⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc0101 : Accepted ⟨156, 3, 37, false, 93752, 3, 1919061⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc010 : Accepted ⟨157, 3, 37, false, 187501, 3, 3838124⟩ := Accepted.join (d:=156) (j:=3) (k:=37) (p:=false) (b:=187501) (c:=3) (q:=3838124) (by decide) pc0100 pc0101
private theorem pc011 : Accepted ⟨157, 3, 36, true, 562508, 9, 3838124⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc01 : Accepted ⟨158, 3, 37, false, 375002, 3, 7676249⟩ := Accepted.join (d:=157) (j:=3) (k:=37) (p:=false) (b:=375002) (c:=3) (q:=7676249) (by decide) pc010 pc011
private theorem pc0 : Accepted ⟨159, 3, 37, false, 750001, 3, 15352499⟩ := Accepted.join (d:=158) (j:=3) (k:=37) (p:=false) (b:=750001) (c:=3) (q:=15352499) (by decide) pc00 pc01
private theorem pc10000 : Accepted ⟨155, 3, 35, true, 421877, 27, 959531⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc10001 : Accepted ⟨155, 3, 36, false, 140630, 9, 959530⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc1000 : Accepted ⟨156, 3, 36, false, 281251, 9, 1919062⟩ := Accepted.join (d:=155) (j:=3) (k:=36) (p:=false) (b:=281251) (c:=9) (q:=1919062) (by decide) pc10000 pc10001
private theorem pc1001 : Accepted ⟨156, 3, 35, true, 843767, 27, 1919061⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc100 : Accepted ⟨157, 3, 36, false, 562502, 9, 3838124⟩ := Accepted.join (d:=156) (j:=3) (k:=36) (p:=false) (b:=562502) (c:=9) (q:=3838124) (by decide) pc1000 pc1001
private theorem pc101 : Accepted ⟨157, 3, 35, true, 1687520, 27, 3838124⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc10 : Accepted ⟨158, 3, 36, false, 1125004, 9, 7676249⟩ := Accepted.join (d:=157) (j:=3) (k:=36) (p:=false) (b:=1125004) (c:=9) (q:=7676249) (by decide) pc100 pc101
private theorem pc1100 : Accepted ⟨156, 3, 34, true, 2531270, 81, 1919062⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc11010 : Accepted ⟨155, 3, 35, false, 421885, 27, 959530⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc11011 : Accepted ⟨155, 3, 34, true, 1265696, 81, 959530⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc1101 : Accepted ⟨156, 3, 35, false, 843770, 27, 1919061⟩ := Accepted.join (d:=155) (j:=3) (k:=35) (p:=false) (b:=843770) (c:=27) (q:=1919061) (by decide) pc11010 pc11011
private theorem pc110 : Accepted ⟨157, 3, 35, false, 1687513, 27, 3838124⟩ := Accepted.join (d:=156) (j:=3) (k:=35) (p:=false) (b:=1687513) (c:=27) (q:=3838124) (by decide) pc1100 pc1101
private theorem pc111000 : Accepted ⟨154, 3, 33, true, 1898468, 243, 479765⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc111001 : Accepted ⟨154, 3, 34, false, 632863, 81, 479765⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc11100 : Accepted ⟨155, 3, 34, false, 1265645, 81, 959531⟩ := Accepted.join (d:=154) (j:=3) (k:=34) (p:=false) (b:=1265645) (c:=81) (q:=959531) (by decide) pc111000 pc111001
private theorem pc11101 : Accepted ⟨155, 3, 33, true, 3797057, 243, 959530⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc1110 : Accepted ⟨156, 3, 34, false, 2531290, 81, 1919062⟩ := Accepted.join (d:=155) (j:=3) (k:=34) (p:=false) (b:=2531290) (c:=81) (q:=1919062) (by decide) pc11100 pc11101
private theorem pc1111000 : Accepted ⟨153, 3, 33, false, 949249, 243, 239882⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc1111001 : Accepted ⟨153, 3, 32, true, 2848112, 729, 239882⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc111100 : Accepted ⟨154, 3, 33, false, 1898498, 243, 479765⟩ := Accepted.join (d:=153) (j:=3) (k:=33) (p:=false) (b:=1898498) (c:=243) (q:=479765) (by decide) pc1111000 pc1111001
private theorem pc111101 : Accepted ⟨154, 3, 32, true, 5695859, 729, 479764⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc11110 : Accepted ⟨155, 3, 33, false, 3796996, 243, 959530⟩ := Accepted.join (d:=154) (j:=3) (k:=33) (p:=false) (b:=3796996) (c:=243) (q:=959530) (by decide) pc111100 pc111101
private theorem pc11111000 : Accepted ⟨152, 3, 30, true, 12815273, 6561, 119941⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc11111001 : Accepted ⟨152, 3, 31, false, 4272851, 2187, 119940⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc1111100 : Accepted ⟨153, 3, 31, false, 8543515, 2187, 239882⟩ := Accepted.join (d:=152) (j:=3) (k:=31) (p:=false) (b:=8543515) (c:=2187) (q:=239882) (by decide) pc11111000 pc11111001
private theorem pc111110100 : Accepted ⟨151, 3, 29, true, 19225370, 19683, 59970⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc111110101 : Accepted ⟨151, 3, 30, false, 6411737, 6561, 59970⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc11111010 : Accepted ⟨152, 3, 30, false, 12816913, 6561, 119941⟩ := Accepted.join (d:=151) (j:=3) (k:=30) (p:=false) (b:=12816913) (c:=6561) (q:=119941) (by decide) pc111110100 pc111110101
private theorem pc1111101100 : Accepted ⟨150, 3, 28, false, 28845436, 59049, 29985⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc11111011010 : Accepted ⟨149, 3, 27, false, 43312441, 177147, 14992⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc111110110110 : Accepted ⟨148, 3, 26, false, 65101522, 531441, 7495⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc111110110111 : Accepted ⟨148, 4, 25, true, 196101728, 1594323, 7495⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc11111011011 : Accepted ⟨149, 4, 26, true, 130203044, 531441, 14991⟩ := Accepted.join (d:=148) (j:=4) (k:=26) (p:=true) (b:=130203044) (c:=531441) (q:=14991) (by decide) pc111110110110 pc111110110111
private theorem pc1111101101 : Accepted ⟨150, 4, 27, true, 86624882, 177147, 29984⟩ := Accepted.join (d:=149) (j:=4) (k:=27) (p:=true) (b:=86624882) (c:=177147) (q:=29984) (by decide) pc11111011010 pc11111011011
private theorem pc111110110 : Accepted ⟨151, 4, 28, true, 57690872, 59049, 59970⟩ := Accepted.join (d:=150) (j:=4) (k:=28) (p:=true) (b:=57690872) (c:=59049) (q:=59970) (by decide) pc1111101100 pc1111101101
private theorem pc111110111 : Accepted ⟨151, 3, 29, false, 19240132, 19683, 59969⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc11111011 : Accepted ⟨152, 4, 29, true, 38460581, 19683, 119940⟩ := Accepted.join (d:=151) (j:=4) (k:=29) (p:=true) (b:=38460581) (c:=19683) (q:=119940) (by decide) pc111110110 pc111110111
private theorem pc1111101 : Accepted ⟨153, 4, 30, true, 25633826, 6561, 239882⟩ := Accepted.join (d:=152) (j:=4) (k:=30) (p:=true) (b:=25633826) (c:=6561) (q:=239882) (by decide) pc11111010 pc11111011
private theorem pc111110 : Accepted ⟨154, 4, 31, true, 17087030, 2187, 479765⟩ := Accepted.join (d:=153) (j:=4) (k:=31) (p:=true) (b:=17087030) (c:=2187) (q:=479765) (by decide) pc1111100 pc1111101
private theorem pc1111110 : Accepted ⟨153, 3, 31, true, 8544062, 2187, 239882⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc1111111 : Accepted ⟨153, 3, 32, false, 2848385, 729, 239881⟩ := by
  constructor
  rw [←fast_eq]
  decide +kernel
private theorem pc111111 : Accepted ⟨154, 3, 32, false, 5696041, 729, 479764⟩ := Accepted.join (d:=153) (j:=3) (k:=32) (p:=false) (b:=5696041) (c:=729) (q:=479764) (by decide) pc1111110 pc1111111
private theorem pc11111 : Accepted ⟨155, 4, 32, true, 11391353, 729, 959530⟩ := Accepted.join (d:=154) (j:=4) (k:=32) (p:=true) (b:=11391353) (c:=729) (q:=959530) (by decide) pc111110 pc111111
private theorem pc1111 : Accepted ⟨156, 4, 33, true, 7593992, 243, 1919061⟩ := Accepted.join (d:=155) (j:=4) (k:=33) (p:=true) (b:=7593992) (c:=243) (q:=1919061) (by decide) pc11110 pc11111
private theorem pc111 : Accepted ⟨157, 4, 34, true, 5062580, 81, 3838124⟩ := Accepted.join (d:=156) (j:=4) (k:=34) (p:=true) (b:=5062580) (c:=81) (q:=3838124) (by decide) pc1110 pc1111
private theorem pc11 : Accepted ⟨158, 4, 35, true, 3375026, 27, 7676249⟩ := Accepted.join (d:=157) (j:=4) (k:=35) (p:=true) (b:=3375026) (c:=27) (q:=7676249) (by decide) pc110 pc111
private theorem pc1 : Accepted ⟨159, 4, 36, true, 2250008, 9, 15352499⟩ := Accepted.join (d:=158) (j:=4) (k:=36) (p:=true) (b:=2250008) (c:=9) (q:=15352499) (by decide) pc10 pc11
private theorem pc : Accepted ⟨160, 4, 37, true, 1500002, 3, 30704999⟩ := Accepted.join (d:=159) (j:=4) (k:=37) (p:=true) (b:=1500002) (c:=3) (q:=30704999) (by decide) pc0 pc1
theorem cert_four : fast 160 4 37 true 1500002 3 30704999=true := by rw [fast_eq]; exact pc.ok
theorem actual_four (w : List ℕ) (ha : ∀ a ∈ w, 0< a) (hd : 0< cycleDenominator w)
    (hi : (cycleRoot w).den=1) (t : Fin (heavy w).card)
    (hl : 1000000< endpoint w t) (hu : endpoint w t≤ 62410000) : prefixRun w t 4≤ 38 :=
  prefix_after_first_odd (lo:=1000001) cert_four (by decide) w ha hd hi t (by omega) (by omega)
end CollatzConjecture.HeavyPrefixCheck

namespace CollatzConjecture.HeavyAlternative
open HeavyCyclic HeavyPrefix Heavy21Shapes HeavyExtraTails

private theorem small_two_prefix (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0< cycleDenominator w) (hi : (cycleRoot w).den=1)
    (t : Fin (heavy w).card) (hx : endpoint w t< 32000000) : prefixRun w t 2≤ 32 := by
  let u := finRotate (heavy w).card t
  let v := finRotate (heavy w).card u
  have p := consecutive_episode w ha hd hi t
  have q := consecutive_episode w ha hd hi u
  have rpos := episodeLength_pos w t
  have spos := episodeLength_pos w u
  have apos := exponent_heavy w u
  have bpos := exponent_heavy w v
  have hpair : episodeLength w t+episodeLength w u≤ 32 := by
    by_cases h : episodeLength w t≤ 5
    · exact HeavyTwoEpisodeHeight.short_first_clock rpos spos apos bpos p q (by omega) h
    · exact HeavyRunScreen.first_two_runs_le hx (by omega) spos apos bpos p q
  simpa only [prefixRun,Finset.sum_range_succ,Finset.sum_range_zero,Nat.zero_add,phase,u] using hpair

/-- Three of the four possible exponent pairs for a twenty-one-heavy word
are excluded by previously verified prefix tests or convergence. -/
theorem twenty_two_le_heavy_of_190537 (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : cycleRoot w≠1)
    (crit : (heavy w).card=21 → w.length=190537 →
      ∀ t, endpoint w t< 62410000 → False) :
    22≤ w.countP (fun a => decide (2≤ a)) := by
  by_contra! hh
  have hlo := twenty_one_le_heavy w ha hd hi hne
  have hc := card_heavy w
  have hm : (heavy w).card=21 := by omega
  rcases shape_of_twenty_one w ha hd hi hne hm with ⟨hk,_⟩ | ⟨hk,_⟩ | ⟨hk,hs⟩ | ⟨hk,hs⟩
  · obtain ⟨t,ht⟩ := endpoint_small_79335 w ha hd hi hm hk
    exact endpoint_not_reachesOne w ha hd hi hne t
      (HeavyAlternativeUpperFloor.reaches_one (BinaryAlphabet.phaseHeight_pos w hd _) ht)
  · obtain ⟨t,ht⟩ := endpoint_small_190537 w ha hd hi hm hk
    exact crit hm hk t ht
  · obtain ⟨t,ht⟩ := endpoint_small_381074 w ha hd hi hm hk hs
    have hthree := HeavyPrefixCheck.actual_three_37 w ha hd hi t
      (CycleFrontierMillion.nontrivial_phase_above_million w ha hd hi hne _) (by omega)
    have h := tail_21_381074 w ha hd hi hm t ht (by omega)
    omega
  · obtain ⟨t,ht⟩ := endpoint_small_571611 w ha hd hi hm hk hs
    have h := tail_21_571611 w ha hd hi hm t ht (small_two_prefix w ha hd hi t (by omega))
    omega

end CollatzConjecture.HeavyAlternative

namespace CollatzConjecture.HeavyAlternative
open HeavyCyclic

/-- Twenty-two heavy exponents are necessary in each positive integral
nontrivial Collatz cycle word, at every period. -/
theorem twenty_two_le_heavy (w : List ℕ) (ha : ∀ a ∈ w, 0< a)
    (hd : 0 < cycleDenominator w) (hi : (cycleRoot w).den=1)
    (hne : cycleRoot w≠1) : 22≤ w.countP (fun a => decide (2≤ a)) := by
  apply twenty_two_le_heavy_of_190537 w ha hd hi hne
  intro hm hk t ht
  have hl : 1000000< endpoint w t := CycleFrontierMillion.nontrivial_phase_above_million w ha hd hi hne _
  have hu := HeavyPrefixCheck.actual_four w ha hd hi t hl ht.le
  have hp := HeavySharpGeo.tail_21_190537 w ha hd hi hm t ht hu
  omega

end CollatzConjecture.HeavyAlternative

namespace CollatzConjecture.HeavyAlternative

open Function HeavyActualMinima

/-- Every given nontrivial positive periodic orbit of the ordinary Collatz map
visits twenty-two distinct strict local minima of its shortcut trajectory. -/
theorem twenty_two_distinct_shortcut_minima {n p : ℕ} (hn : 0< n) (hp : 0< p)
    (hper : collatzStep^[p] n=n) (hbad : ¬(n=1 ∨ n=2 ∨ n=4)) :
    ∃ f : Fin 22 → ℕ, Injective f ∧ ∀ i, MinimumVisited n (f i) :=
  distinct_minima_on_given_periodic_orbit hn hp hper hbad twenty_two_le_heavy

end CollatzConjecture.HeavyAlternative
