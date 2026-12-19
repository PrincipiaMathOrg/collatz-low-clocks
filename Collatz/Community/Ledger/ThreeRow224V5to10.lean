import Collatz.Community.Ledger.ThreeRow314Height41Classes

/-! # Row 224 at the original Three wallet, heights 19 and 21, shells `V = 5..10`

Certified class tables (checked by `decide +kernel`, checker `walk`/`okH`/`walk_sound` of `ThreeRow314Height41`) cover each shell by a dyadic split tree of cofactor classes `n = r + 2^t·9·m`.

Connection to Collatz: this is a partial step result, not a proof of the conjecture. Under the sparse Below it settles the callback `P B <-> P (9B-1)` for row 224 at heights 19 and 21 in the shells `V = 5..10`, a step of the `noDivergentOrbit` / `noNontrivialCycle` chain; the other shells and heights remain separate files. -/

namespace CollatzConjecture.ThreeRow224Mid
open CollatzConjecture.TriplingNineStackedThree CollatzConjecture.ThreeGradeLadder
  CollatzConjecture.ThreeOriginalPrices CollatzConjecture.ThreeRow314Height41

abbrev Tab := List (ℕ × ℕ × List (ℕ × ℕ × ℕ))

def check (j t r : ℕ) (cert : List (ℕ × ℕ × ℕ)) : Bool :=
  let b0 := 20 + 2^(j+2)*r
  cert.all (okH b0 (2^(j+2+t)*9)) &&
    decide (walk (arm b0 (j+2+t) 2) cert = some (arm (9*b0-1) (j+2+t) 4))

def inTab (tab : Tab) (t r : ℕ) : Bool := tab.any (fun e => e.1 == t && e.2.1 == r)

def cov (tab : Tab) : ℕ → ℕ → ℕ → Bool
  | 0, t, r => inTab tab t r
  | f+1, t, r => inTab tab t r || (cov tab f (t+1) r && cov tab f (t+1) (r + 2^t*9))

theorem mod_split (n M r : ℕ) (h : n % M = r) : n % (M*2) = r ∨ n % (M*2) = r + M := by
  rw [Nat.mod_mul, h]
  rcases Nat.mod_two_eq_zero_or_one (n / M) with h0 | h1
  · left; rw [h0]; ring
  · right; rw [h1]; ring

theorem cov_sound (tab : Tab) : ∀ f t r n, cov tab f t r = true → n % (2^t*9) = r →
    ∃ e ∈ tab, n % (2^e.1*9) = e.2.1 := by
  intro f
  induction f with
  | zero =>
    intro t r n hc hn
    simp only [cov, inTab, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨e, he, h1, h2⟩ := hc
    exact ⟨e, he, by rw [h1, h2]; exact hn⟩
  | succ f ih =>
    intro t r n hc hn
    simp only [cov, Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with hc | ⟨ha, hb⟩
    · simp only [inTab, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨e, he, h1, h2⟩ := hc
      exact ⟨e, he, by rw [h1, h2]; exact hn⟩
    · have e2 : 2^(t+1)*9 = (2^t*9)*2 := by ring
      rcases mod_split n (2^t*9) r hn with h0 | h1
      · exact ih (t+1) r n ha (by rw [e2]; exact h0)
      · exact ih (t+1) (r + 2^t*9) n hb (by rw [e2]; exact h1)

set_option maxHeartbeats 4000000 in
theorem res19_5 (k n : ℕ) (hh : 56 + 72*k = 2^19*n) (hV : (3^10*n + 1) % 64 = 32) :
    n % (2^6*9) = 199 := by
  rw [show (2:ℕ)^19 = 524288 by norm_num] at hh
  rw [show (3:ℕ)^10 = 59049 by norm_num] at hV
  have h9 : n % 9 = 1 := by clear hV; omega
  have h8 : n % 64 = 7 := by clear hh; omega
  rw [show (2:ℕ)^6*9 = 576 by norm_num]; clear hh hV; omega

set_option maxHeartbeats 4000000 in
theorem res19_6 (k n : ℕ) (hh : 56 + 72*k = 2^19*n) (hV : (3^10*n + 1) % 128 = 64) :
    n % (2^7*9) = 1063 := by
  rw [show (2:ℕ)^19 = 524288 by norm_num] at hh
  rw [show (3:ℕ)^10 = 59049 by norm_num] at hV
  have h9 : n % 9 = 1 := by clear hV; omega
  have h8 : n % 128 = 39 := by clear hh; omega
  rw [show (2:ℕ)^7*9 = 1152 by norm_num]; clear hh hV; omega

set_option maxHeartbeats 4000000 in
theorem res19_7 (k n : ℕ) (hh : 56 + 72*k = 2^19*n) (hV : (3^10*n + 1) % 256 = 128) :
    n % (2^8*9) = 487 := by
  rw [show (2:ℕ)^19 = 524288 by norm_num] at hh
  rw [show (3:ℕ)^10 = 59049 by norm_num] at hV
  have h9 : n % 9 = 1 := by clear hV; omega
  have h8 : n % 256 = 231 := by clear hh; omega
  rw [show (2:ℕ)^8*9 = 2304 by norm_num]; clear hh hV; omega

set_option maxHeartbeats 4000000 in
theorem res19_8 (k n : ℕ) (hh : 56 + 72*k = 2^19*n) (hV : (3^10*n + 1) % 512 = 256) :
    n % (2^9*9) = 3943 := by
  rw [show (2:ℕ)^19 = 524288 by norm_num] at hh
  rw [show (3:ℕ)^10 = 59049 by norm_num] at hV
  have h9 : n % 9 = 1 := by clear hV; omega
  have h8 : n % 512 = 359 := by clear hh; omega
  rw [show (2:ℕ)^9*9 = 4608 by norm_num]; clear hh hV; omega

set_option maxHeartbeats 4000000 in
theorem res19_9 (k n : ℕ) (hh : 56 + 72*k = 2^19*n) (hV : (3^10*n + 1) % 1024 = 512) :
    n % (2^10*9) = 6247 := by
  rw [show (2:ℕ)^19 = 524288 by norm_num] at hh
  rw [show (3:ℕ)^10 = 59049 by norm_num] at hV
  have h9 : n % 9 = 1 := by clear hV; omega
  have h8 : n % 1024 = 103 := by clear hh; omega
  rw [show (2:ℕ)^10*9 = 9216 by norm_num]; clear hh hV; omega

set_option maxHeartbeats 4000000 in
theorem res19_10 (k n : ℕ) (hh : 56 + 72*k = 2^19*n) (hV : (3^10*n + 1) % 2048 = 1024) :
    n % (2^11*9) = 1639 := by
  rw [show (2:ℕ)^19 = 524288 by norm_num] at hh
  rw [show (3:ℕ)^10 = 59049 by norm_num] at hV
  have h9 : n % 9 = 1 := by clear hV; omega
  have h8 : n % 2048 = 1639 := by clear hh; omega
  rw [show (2:ℕ)^11*9 = 18432 by norm_num]; clear hh hV; omega

set_option maxHeartbeats 4000000 in
theorem res21_5 (k n : ℕ) (hh : 56 + 72*k = 2^21*n) (hV : (3^11*n + 1) % 64 = 32) :
    n % (2^6*9) = 493 := by
  rw [show (2:ℕ)^21 = 2097152 by norm_num] at hh
  rw [show (3:ℕ)^11 = 177147 by norm_num] at hV
  have h9 : n % 9 = 7 := by clear hV; omega
  have h8 : n % 64 = 45 := by clear hh; omega
  rw [show (2:ℕ)^6*9 = 576 by norm_num]; clear hh hV; omega

set_option maxHeartbeats 4000000 in
theorem res21_6 (k n : ℕ) (hh : 56 + 72*k = 2^21*n) (hV : (3^11*n + 1) % 128 = 64) :
    n % (2^7*9) = 781 := by
  rw [show (2:ℕ)^21 = 2097152 by norm_num] at hh
  rw [show (3:ℕ)^11 = 177147 by norm_num] at hV
  have h9 : n % 9 = 7 := by clear hV; omega
  have h8 : n % 128 = 13 := by clear hh; omega
  rw [show (2:ℕ)^7*9 = 1152 by norm_num]; clear hh hV; omega

set_option maxHeartbeats 4000000 in
theorem res21_7 (k n : ℕ) (hh : 56 + 72*k = 2^21*n) (hV : (3^11*n + 1) % 256 = 128) :
    n % (2^8*9) = 1357 := by
  rw [show (2:ℕ)^21 = 2097152 by norm_num] at hh
  rw [show (3:ℕ)^11 = 177147 by norm_num] at hV
  have h9 : n % 9 = 7 := by clear hV; omega
  have h8 : n % 256 = 77 := by clear hh; omega
  rw [show (2:ℕ)^8*9 = 2304 by norm_num]; clear hh hV; omega

set_option maxHeartbeats 4000000 in
theorem res21_8 (k n : ℕ) (hh : 56 + 72*k = 2^21*n) (hV : (3^11*n + 1) % 512 = 256) :
    n % (2^9*9) = 2509 := by
  rw [show (2:ℕ)^21 = 2097152 by norm_num] at hh
  rw [show (3:ℕ)^11 = 177147 by norm_num] at hV
  have h9 : n % 9 = 7 := by clear hV; omega
  have h8 : n % 512 = 461 := by clear hh; omega
  rw [show (2:ℕ)^9*9 = 4608 by norm_num]; clear hh hV; omega

set_option maxHeartbeats 4000000 in
theorem res21_9 (k n : ℕ) (hh : 56 + 72*k = 2^21*n) (hV : (3^11*n + 1) % 1024 = 512) :
    n % (2^10*9) = 4813 := by
  rw [show (2:ℕ)^21 = 2097152 by norm_num] at hh
  rw [show (3:ℕ)^11 = 177147 by norm_num] at hV
  have h9 : n % 9 = 7 := by clear hV; omega
  have h8 : n % 1024 = 717 := by clear hh; omega
  rw [show (2:ℕ)^10*9 = 9216 by norm_num]; clear hh hV; omega

set_option maxHeartbeats 4000000 in
theorem res21_10 (k n : ℕ) (hh : 56 + 72*k = 2^21*n) (hV : (3^11*n + 1) % 2048 = 1024) :
    n % (2^11*9) = 9421 := by
  rw [show (2:ℕ)^21 = 2097152 by norm_num] at hh
  rw [show (3:ℕ)^11 = 177147 by norm_num] at hV
  have h9 : n % 9 = 7 := by clear hV; omega
  have h8 : n % 2048 = 1229 := by clear hh; omega
  rw [show (2:ℕ)^11*9 = 18432 by norm_num]; clear hh hV; omega

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

theorem class_sound (j t r : ℕ) (cert : List (ℕ × ℕ × ℕ)) (hc : check j t r cert = true)
    (k n m : ℕ) (hh : 56 + 72*k = 2^j*n) (hm : n = r + 2^t*9*m)
    (below : TriplingAgreementBelowWith rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hall, hw⟩ := hc
  set b0 := 20 + 2^(j+2)*r with hb0
  have hb : 244 + 288*k = b0 + 2^(j+2+t)*9*m := by
    have h1 : 2^(j+2)*n = 4*(2^j*n) := by ring
    have h2 : 2^(j+2)*n = 2^(j+2)*r + 2^(j+2+t)*9*m := by rw [hm]; ring
    omega
  have hB : Bottom (b0 + 2^(j+2+t)*9*m) := by rw [← hb]; unfold Bottom; omega
  rw [hb] at below ⊢
  have lo : P (b0 + 2^(j+2+t)*9*m) ↔ P ((arm b0 (j+2+t) 2).1 + 3^(arm b0 (j+2+t) 2).2*m) := by
    rw [show b0 + 2^(j+2+t)*9*m = b0 + 2^(j+2+t)*3^2*m by norm_num]
    exact arm_iff hp _ _ _ _
  have b1 : 1 ≤ b0 := by omega
  have up : P (9*(b0 + 2^(j+2+t)*9*m) - 1) ↔
      P ((arm (9*b0-1) (j+2+t) 4).1 + 3^(arm (9*b0-1) (j+2+t) 4).2*m) := by
    have : 9*(b0 + 2^(j+2+t)*9*m) - 1 = (9*b0 - 1) + 2^(j+2+t)*3^4*m := by
      have : 9*(2^(j+2+t)*9*m) = 2^(j+2+t)*3^4*m := by ring
      omega
    rw [this]
    exact arm_iff hp _ _ _ _
  rw [lo, up]
  exact walk_sound hp b0 _ m hB below cert _ _ hall hw

def tab5_0 : Tab := [
(8,199,[(31335346,11,11),(417333259,29,2)]),
(8,1351,[(1792917748,22,6),(19943803,6,12),(1062469810,26,3),(2552807188,13,12),(1792918027,22,6),(1416625876,28,2),(212733874,11,11),(2833252363,29,2)]),
(8,1927,[(3641197780,13,12),(1438497883,18,8),(303433147,11,11),(3835994356,21,7),(2020606066,28,2),(303433138,11,11),(4041211915,29,2)]),
(10,775,[(122034610,13,11),(1625292811,31,2)]),
(10,5383,[(7143801076,24,6),(23545243,11,9),(176390155,25,2),(3013791508,18,9),(6027583051,19,9),(5644484308,30,2),(847628722,13,11),(11288969227,31,2)]),
(11,7687,[(1210425778,14,11),(16120807435,32,2)]),
(11,16903,[(22432039156,25,6),(73933723,12,9),(5323228210,15,11),(12618022420,21,8),(1330807060,13,11),(17724079828,31,2),(2661614002,14,11),(35448160267,32,2)]),
(12,3079,[(1816068187,28,4),(1723845979,20,9),(4908920779,12,15),(3228565204,32,2),(605355796,28,3),(605356363,28,3),(100892683,27,2),(2421424180,30,3),(272717812,11,13),(484831666,15,11),(6457131019,33,2)]),
(12,12295,[(16316743924,26,6),(53778331,13,9),(3223060660,30,2),(8158374100,25,6),(12892241620,32,2),(1936019890,15,11),(25784483851,33,2)]),
(12,21511,[(40646497492,17,12),(17147741131,11,15),(38063112436,28,5),(18065109844,19,10),(10705250251,23,7),(16057875547,22,8),(3387208123,15,11),(42821001460,25,7),(22555918450,32,2),(3387208114,15,11),(45111836683,33,2)]),
(12,30727,[(4838396338,15,11),(64439189515,33,2)])]

omit hp in
theorem tab5_0_ok : tab5_0.all (fun e => check 19 e.1 e.2.1 e.2.2) = true := by decide +kernel

omit hp in
theorem cov5_ok : cov tab5_0 6 6 199 = true := by decide +kernel

theorem q224_j19_V5 (k n : ℕ) (hh : 56 + 72*k = 2^19*n) (hV : (3^10*n + 1) % 64 = 32)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have hr := res19_5 k n hh hV
  obtain ⟨e, he, hre⟩ := cov_sound tab5_0 6 6 199 n cov5_ok hr
  have hc : check 19 e.1 e.2.1 e.2.2 = true := List.all_eq_true.mp tab5_0_ok e he
  have hm : n = e.2.1 + 2^e.1*9*(n / (2^e.1*9)) := by
    rw [← hre]; exact (Nat.mod_add_div n _).symm
  exact class_sound hp 19 e.1 e.2.1 e.2.2 hc k n _ hh hm below

#print axioms q224_j19_V5

def tab6_0 : Tab := [
(7,1063,[(1671954571,26,3),(278659099,25,2),(835977259,25,3),(2229272587,28,2)])]

omit hp in
theorem tab6_0_ok : tab6_0.all (fun e => check 19 e.1 e.2.1 e.2.2) = true := by decide +kernel

omit hp in
theorem cov6_ok : cov tab6_0 0 7 1063 = true := by decide +kernel

theorem q224_j19_V6 (k n : ℕ) (hh : 56 + 72*k = 2^19*n) (hV : (3^10*n + 1) % 128 = 64)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have hr := res19_6 k n hh hV
  obtain ⟨e, he, hre⟩ := cov_sound tab6_0 0 7 1063 n cov6_ok hr
  have hc : check 19 e.1 e.2.1 e.2.2 = true := List.all_eq_true.mp tab6_0_ok e he
  have hm : n = e.2.1 + 2^e.1*9*(n / (2^e.1*9)) := by
    rw [← hre]; exact (Nat.mod_add_div n _).symm
  exact class_sound hp 19 e.1 e.2.1 e.2.2 hc k n _ hh hm below

#print axioms q224_j19_V6

def tab7_0 : Tab := [
(9,487,[(765984907,28,3),(127664155,27,2),(690164875,12,13),(48527218,5,15),(510656626,29,2),(382992427,27,3),(1021313035,30,2)]),
(10,2791,[(2194931755,28,3),(5853151243,31,2)]),
(11,7399,[(61439563,5,14),(1165076155,14,11),(14728863988,24,7),(9819242740,25,6),(14728864555,24,7),(4364108020,27,4),(460276948,19,7),(5818810411,29,3),(15516827659,32,2)]),
(12,16615,[(4899962962,27,4),(1655604820,8,15),(13066567723,30,3),(34844180491,33,2)]),
(13,35047,[(66223690228,18,12),(10335780946,28,4),(3492264916,9,15),(27562082347,31,3),(73498886155,34,2)]),
(13,71911,[(31811125339,27,5),(7165585099,9,15),(120782866546,21,10),(26840637010,22,8),(14138277931,29,3),(56553111604,31,3),(128980531531,10,17),(90587149714,19,11),(150808297483,34,2)])]

omit hp in
theorem tab7_0_ok : tab7_0.all (fun e => check 19 e.1 e.2.1 e.2.2) = true := by decide +kernel

omit hp in
theorem cov7_ok : cov tab7_0 5 8 487 = true := by decide +kernel

theorem q224_j19_V7 (k n : ℕ) (hh : 56 + 72*k = 2^19*n) (hV : (3^10*n + 1) % 256 = 128)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have hr := res19_7 k n hh hV
  obtain ⟨e, he, hre⟩ := cov_sound tab7_0 5 8 487 n cov7_ok hr
  have hc : check 19 e.1 e.2.1 e.2.2 = true := List.all_eq_true.mp tab7_0_ok e he
  have hm : n = e.2.1 + 2^e.1*9*(n / (2^e.1*9)) := by
    rw [← hre]; exact (Nat.mod_add_div n _).symm
  exact class_sound hp 19 e.1 e.2.1 e.2.2 hc k n _ hh hm below

#print axioms q224_j19_V7

def tab8_0 : Tab := [
(10,3943,[(6201802891,29,3),(8269070347,31,2)]),
(10,8551,[(17022099979,23,7),(1514784043,10,13),(4483186804,29,2),(15130755316,26,5),(5674033243,23,6),(6724780075,28,3),(17932746763,31,2)])]

omit hp in
theorem tab8_0_ok : tab8_0.all (fun e => check 19 e.1 e.2.1 e.2.2) = true := by decide +kernel

omit hp in
theorem cov8_ok : cov tab8_0 1 9 3943 = true := by decide +kernel

theorem q224_j19_V8 (k n : ℕ) (hh : 56 + 72*k = 2^19*n) (hV : (3^10*n + 1) % 512 = 256)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have hr := res19_8 k n hh hV
  obtain ⟨e, he, hre⟩ := cov_sound tab8_0 1 9 3943 n cov8_ok hr
  have hc : check 19 e.1 e.2.1 e.2.2 = true := List.all_eq_true.mp tab8_0_ok e he
  have hm : n = e.2.1 + 2^e.1*9*(n / (2^e.1*9)) := by
    rw [← hre]; exact (Nat.mod_add_div n _).symm
  exact class_sound hp 19 e.1 e.2.1 e.2.2 hc k n _ hh hm below

#print axioms q224_j19_V8

def tab9_0 : Tab := [
(10,6247,[(12435628555,23,7),(11053892116,26,5),(2456420500,27,3),(11053891828,26,5),(4663360603,20,8),(4912840747,28,3),(13100908555,31,2)])]

omit hp in
theorem tab9_0_ok : tab9_0.all (fun e => check 19 e.1 e.2.1 e.2.2) = true := by decide +kernel

omit hp in
theorem cov9_ok : cov tab9_0 0 10 6247 = true := by decide +kernel

theorem q224_j19_V9 (k n : ℕ) (hh : 56 + 72*k = 2^19*n) (hV : (3^10*n + 1) % 1024 = 512)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have hr := res19_9 k n hh hV
  obtain ⟨e, he, hre⟩ := cov_sound tab9_0 0 10 6247 n cov9_ok hr
  have hc : check 19 e.1 e.2.1 e.2.2 = true := List.all_eq_true.mp tab9_0_ok e he
  have hm : n = e.2.1 + 2^e.1*9*(n / (2^e.1*9)) := by
    rw [← hre]; exact (Nat.mod_add_div n _).symm
  exact class_sound hp 19 e.1 e.2.1 e.2.2 hc k n _ hh hm below

#print axioms q224_j19_V9

def tab10_0 : Tab := [
(12,1639,[(362520658,25,5),(214827058,29,2),(2900164852,28,5),(1087561819,25,6),(1223507035,22,8),(1288962091,30,3),(3437232139,33,2)]),
(13,20071,[(4213946674,18,10),(2630746162,30,2),(5261492242,31,2),(26636304475,27,6),(23676715099,30,4),(42091937803,34,2)]),
(13,56935,[(1494202123,15,10),(4722416587,23,6),(2241303211,14,11),(119401349131,34,2)])]

omit hp in
theorem tab10_0_ok : tab10_0.all (fun e => check 19 e.1 e.2.1 e.2.2) = true := by decide +kernel

omit hp in
theorem cov10_ok : cov tab10_0 2 11 1639 = true := by decide +kernel

theorem q224_j19_V10 (k n : ℕ) (hh : 56 + 72*k = 2^19*n) (hV : (3^10*n + 1) % 2048 = 1024)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have hr := res19_10 k n hh hV
  obtain ⟨e, he, hre⟩ := cov_sound tab10_0 2 11 1639 n cov10_ok hr
  have hc : check 19 e.1 e.2.1 e.2.2 = true := List.all_eq_true.mp tab10_0_ok e he
  have hm : n = e.2.1 + 2^e.1*9*(n / (2^e.1*9)) := by
    rw [← hre]; exact (Nat.mod_add_div n _).symm
  exact class_sound hp 19 e.1 e.2.1 e.2.2 hc k n _ hh hm below

#print axioms q224_j19_V10

def t21b5_0 : Tab := [
(6,493,[(3101687947,27,3),(232889266,9,12),(4135583755,29,2)])]

omit hp in
theorem t21b5_0_ok : t21b5_0.all (fun e => check 21 e.1 e.2.1 e.2.2) = true := by decide +kernel

omit hp in
theorem c21v5_ok : cov t21b5_0 0 6 493 = true := by decide +kernel

theorem q224_j21_V5 (k n : ℕ) (hh : 56 + 72*k = 2^21*n) (hV : (3^11*n + 1) % 64 = 32)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have hr := res21_5 k n hh hV
  obtain ⟨e, he, hre⟩ := cov_sound t21b5_0 0 6 493 n c21v5_ok hr
  have hc : check 21 e.1 e.2.1 e.2.2 = true := List.all_eq_true.mp t21b5_0_ok e he
  have hm : n = e.2.1 + 2^e.1*9*(n / (2^e.1*9)) := by
    rw [← hre]; exact (Nat.mod_add_div n _).symm
  exact class_sound hp 21 e.1 e.2.1 e.2.2 hc k n _ hh hm below

#print axioms q224_j21_V5

def t21b6_0 : Tab := [
(8,1933,[(12161384875,29,3),(14610140299,15,12),(15391752715,23,7),(1520173099,26,3),(4053794932,29,2),(2026897426,28,2),(8657860690,19,9),(16215179275,31,2)]),
(9,781,[(614203435,27,3),(1637875828,30,2),(4913627284,30,3),(1660221739,11,14),(2763915355,26,5),(6551502859,32,2)]),
(9,3085,[(1364705227,23,5),(4852285300,28,3),(364332331,10,12),(25878855691,32,2)])]

omit hp in
theorem t21b6_0_ok : t21b6_0.all (fun e => check 21 e.1 e.2.1 e.2.2) = true := by decide +kernel

omit hp in
theorem c21v6_ok : cov t21b6_0 2 7 781 = true := by decide +kernel

theorem q224_j21_V6 (k n : ℕ) (hh : 56 + 72*k = 2^21*n) (hV : (3^11*n + 1) % 128 = 64)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have hr := res21_6 k n hh hV
  obtain ⟨e, he, hre⟩ := cov_sound t21b6_0 2 7 781 n c21v6_ok hr
  have hc : check 21 e.1 e.2.1 e.2.2 = true := List.all_eq_true.mp t21b6_0_ok e he
  have hm : n = e.2.1 + 2^e.1*9*(n / (2^e.1*9)) := by
    rw [← hre]; exact (Nat.mod_add_div n _).symm
  exact class_sound hp 21 e.1 e.2.1 e.2.2 hc k n _ hh hm below

#print axioms q224_j21_V6

def t21b7_0 : Tab := [
(10,1357,[(10805281291,25,7),(10805281714,25,7),(4268753227,30,3),(7203520756,26,6),(9116955892,20,10),(5691670651,32,2),(4802347099,27,5),(11383341067,33,2)]),
(10,5965,[(47497052683,25,7),(1113212116,18,8),(6254755858,30,2),(445787659,4,16),(50038046731,33,2)]),
(11,12877,[(91141964146,29,5),(76901032180,24,8),(6082991803,14,12),(86513661172,21,10),(54010052731,33,2),(45570981979,28,5),(108020105227,34,2)]),
(12,8269,[(205991515,6,15),(55554979060,22,10),(34682699899,34,2),(29263528027,29,5),(69365399563,35,2)]),
(12,17485,[(139226481163,27,7),(8259774130,15,12),(66078193042,18,12),(146674810891,35,2)]),
(12,22093,[(825547924,5,16),(185329516555,35,2)]),
(12,26701,[(212610023947,27,7),(188986688884,30,5),(67271140180,19,11),(55996055506,33,2),(94493343826,29,5),(106305011803,26,7),(56760024619,14,14),(223984222219,35,2)]),
(12,35917,[(112985112619,32,3),(203602841650,17,13),(203602841659,17,13),(135735227794,18,12),(301293633547,35,2)]),
(13,3661,[(8637382900,31,4),(10133362,7,13),(5188281355,16,13),(22161662740,7,20),(25912148059,31,5),(30710693899,36,2)]),
(13,40525,[(95610470644,31,4),(112170034,7,13),(80671334356,26,7),(245315864404,7,20),(286831411291,31,5),(339948339211,36,2)])]

omit hp in
theorem t21b7_0_ok : t21b7_0.all (fun e => check 21 e.1 e.2.1 e.2.2) = true := by decide +kernel

omit hp in
theorem c21v7_ok : cov t21b7_0 5 8 1357 = true := by decide +kernel

theorem q224_j21_V7 (k n : ℕ) (hh : 56 + 72*k = 2^21*n) (hV : (3^11*n + 1) % 256 = 128)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have hr := res21_7 k n hh hV
  obtain ⟨e, he, hre⟩ := cov_sound t21b7_0 5 8 1357 n c21v7_ok hr
  have hc : check 21 e.1 e.2.1 e.2.2 = true := List.all_eq_true.mp t21b7_0_ok e he
  have hm : n = e.2.1 + 2^e.1*9*(n / (2^e.1*9)) := by
    rw [← hre]; exact (Nat.mod_add_div n _).symm
  exact class_sound hp 21 e.1 e.2.1 e.2.2 hc k n _ hh hm below

#print axioms q224_j21_V7

def t21b8_0 : Tab := [
(11,2509,[(15785263243,32,3),(21047017483,34,2)]),
(11,7117,[(4722499666,24,6),(22388146507,31,3),(7462715410,31,2),(840503467,12,12),(59701723147,34,2)]),
(11,11725,[(56080312084,11,16),(82988237620,29,5),(972518347,21,6),(1641124756,17,9),(98356428811,34,2)]),
(11,16333,[(1070399467,27,2),(1928894635,12,12),(137011134475,34,2)])]

omit hp in
theorem t21b8_0_ok : t21b8_0.all (fun e => check 21 e.1 e.2.1 e.2.2) = true := by decide +kernel

omit hp in
theorem c21v8_ok : cov t21b8_0 2 9 2509 = true := by decide +kernel

theorem q224_j21_V8 (k n : ℕ) (hh : 56 + 72*k = 2^21*n) (hV : (3^11*n + 1) % 512 = 256)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have hr := res21_8 k n hh hV
  obtain ⟨e, he, hre⟩ := cov_sound t21b8_0 2 9 2509 n c21v8_ok hr
  have hc : check 21 e.1 e.2.1 e.2.2 = true := List.all_eq_true.mp t21b8_0_ok e he
  have hm : n = e.2.1 + 2^e.1*9*(n / (2^e.1*9)) := by
    rw [← hre]; exact (Nat.mod_add_div n _).symm
  exact class_sound hp 21 e.1 e.2.1 e.2.2 hc k n _ hh hm below

#print axioms q224_j21_V8

def t21b9_0 : Tab := [
(12,4813,[(6820868116,15,13),(18188981650,18,12),(40374370315,35,2)]),
(12,14029,[(13254374827,16,12),(7355236402,31,2),(14710472722,32,2),(117683781643,35,2)]),
(12,23245,[(73122447403,32,3),(131769024562,17,13),(2745188011,13,12),(194993192971,35,2)]),
(12,32461,[(17251106347,12,14),(218088060436,22,10),(153170215282,31,4),(232889935636,11,17),(15334316722,15,12),(1819452619,4,17),(272302604299,35,2)])]

omit hp in
theorem t21b9_0_ok : t21b9_0.all (fun e => check 21 e.1 e.2.1 e.2.2) = true := by decide +kernel

omit hp in
theorem c21v9_ok : cov t21b9_0 2 10 4813 = true := by decide +kernel

theorem q224_j21_V9 (k n : ℕ) (hh : 56 + 72*k = 2^21*n) (hV : (3^11*n + 1) % 1024 = 512)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have hr := res21_9 k n hh hV
  obtain ⟨e, he, hre⟩ := cov_sound t21b9_0 2 10 4813 n c21v9_ok hr
  have hc : check 21 e.1 e.2.1 e.2.2 = true := List.all_eq_true.mp t21b9_0_ok e he
  have hm : n = e.2.1 + 2^e.1*9*(n / (2^e.1*9)) := by
    rw [← hre]; exact (Nat.mod_add_div n _).symm
  exact class_sound hp 21 e.1 e.2.1 e.2.2 hc k n _ hh hm below

#print axioms q224_j21_V9

def t21b10_0 : Tab := [
(12,9421,[(66680783218,30,5),(37507940587,26,7),(21098216539,22,9),(79029075979,35,2)]),
(12,27853,[(87617962315,32,3),(29205987346,32,2),(147855310939,28,6),(3289383595,13,12),(233647898635,35,2)])]

omit hp in
theorem t21b10_0_ok : t21b10_0.all (fun e => check 21 e.1 e.2.1 e.2.2) = true := by decide +kernel

omit hp in
theorem c21v10_ok : cov t21b10_0 1 11 9421 = true := by decide +kernel

theorem q224_j21_V10 (k n : ℕ) (hh : 56 + 72*k = 2^21*n) (hV : (3^11*n + 1) % 2048 = 1024)
    (below : TriplingAgreementBelowWith TriplingNineStackedThree.rank P (244 + 288*k)) :
    P (244 + 288*k) ↔ P (9*(244 + 288*k) - 1) := by
  have hr := res21_10 k n hh hV
  obtain ⟨e, he, hre⟩ := cov_sound t21b10_0 1 11 9421 n c21v10_ok hr
  have hc : check 21 e.1 e.2.1 e.2.2 = true := List.all_eq_true.mp t21b10_0_ok e he
  have hm : n = e.2.1 + 2^e.1*9*(n / (2^e.1*9)) := by
    rw [← hre]; exact (Nat.mod_add_div n _).symm
  exact class_sound hp 21 e.1 e.2.1 e.2.2 hc k n _ hh hm below

#print axioms q224_j21_V10

end CollatzConjecture.ThreeRow224Mid
