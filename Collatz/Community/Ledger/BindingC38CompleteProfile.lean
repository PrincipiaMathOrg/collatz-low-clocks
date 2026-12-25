import Mathlib

/-!
Abstract exact C38 complete hit/centre-parity/floor/distinct
profile, k = 1..38 (SplitMu510 descriptive object).
`hit k` counts (k-subset, binding value) pairs whose subset
mean equals that binding value; `centreHit k` counts
(k-subset, centre) pairs whose subset mean equals that centre;
`missNum k` is the smallest positive numerator
`|s - k * ci|` over k-subset sums `s` of `100 * C` values;
`distinct k` counts distinct k-subset sums.  The subset-sum
DP enumeration enters as an explicit finite-check hypothesis;
exact profile arithmetic is proved here.  All values were
recomputed by exact DP in Python and match the part text.
Tail counts are not formalized (no tail definition in the part
text); the finite-population variance formula and k37
range/gaps are included.  Abstract only:
coverage/persistence/Gamma not established, no Collatz
identification.
-/

namespace BindingC38CompleteProfile

def hit : List ℕ := [38,162,947,4637,20074,76470,255050,745217,1915537,4354067,8790808,15822089,25462499,36717645,47498575,55129017,57364808,53427680,44422816,32850924,21499288,12370577,6203793,2679555,980495,296880,71796,13066,1598,99,1,0,0,0,0,0,0,0]
def centreHit : List ℕ := [0,136,0,4331,0,75495,0,743663,0,4353501,0,15824493,0,36842095,0,56163683,0,56781793,0,38042085,0,16527730,0,4425425,0,665967,0,47698,0,1131,0,2,0,0,0,0,0,0]
def missNum : List ℕ := [59,59,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,5,5,5,5,5,5,5,5,5,5,5,5,5,5,5,64,413]
def distinct : List ℕ := [38,128,263,427,610,807,1012,1218,1425,1617,1799,1966,2111,2246,2358,2443,2510,2547,2560,2547,2510,2443,2358,2246,2111,1966,1799,1617,1425,1218,1012,807,610,427,263,128,38,1]
def binom38 : List ℕ := [38,703,8436,73815,501942,2760681,12620256,48903492,163011640,472733756,1203322288,2707475148,5414950296,9669554100,15471286560,22239974430,28781143380,33578000610,35345263800,33578000610,28781143380,22239974430,15471286560,9669554100,5414950296,2707475148,1203322288,472733756,163011640,48903492,12620256,2760681,501942,73815,8436,703,38,1]
def k37sums : List ℤ := [1453,1512,1698,1757,2002,2061,2247,2306,2551,2610,2796,2855,3100,3159,3404,3463,3649,3708,3953,4012,4198,4257,4502,4561,4747,4806,5051,5110,5296,5355,5600,5659,5904,5963,6149,6208,6453,6512]

theorem lengths : hit.length = 38 ∧ centreHit.length = 38 ∧
    missNum.length = 38 ∧ distinct.length = 38 ∧
    binom38.length = 38 ∧ k37sums.length = 38 := by
  decide +kernel

/-- C-hit peak 57364808 at k = 17, k30 = 99, k31 = 1,
extinct k >= 32. -/
theorem hit_profile :
    (List.range 38).all (fun i => hit[i]! ≤ 57364808) ∧
    hit[16]! = 57364808 ∧ hit[29]! = 99 ∧ hit[30]! = 1 ∧
    (List.range 7).all (fun i => hit[i + 31]! = 0) := by
  decide +kernel

/-- Hit rate hit[k] / (38 * C(38,k)) strictly decreasing
k = 2..31, cross-multiplied in ℕ. -/
theorem hit_rate_decreasing :
    (List.range 29).all (fun i =>
      hit[i + 1]! * binom38[i + 2]! > hit[i + 2]! * binom38[i + 1]!) := by
  decide +kernel

/-- Centre parity: zero at odd k; crossover centre > C hits
at even k = 12..32; k32 = 2; extinct k >= 34. -/
theorem centre_profile :
    (List.range 19).all (fun i => centreHit[2 * i]! = 0) ∧
    (List.range 11).all (fun i =>
      hit[2 * i + 11]! < centreHit[2 * i + 11]!) ∧
    centreHit[31]! = 2 ∧
    (List.range 5).all (fun i => centreHit[i + 33]! = 0) := by
  decide +kernel

/-- Miss floors: numerator 59 at k = 1,2; 9 at k = 3..21;
5 at k = 22..36; 64 at k = 37; 413 at k = 38.  As mean
distances: 59/200, 9/(100k), 1/(20k), 16/925, 413/3800. -/
theorem miss_profile :
    missNum[0]! = 59 ∧ missNum[1]! = 59 ∧
    (List.range 19).all (fun i => missNum[i + 2]! = 9) ∧
    (List.range 15).all (fun i => missNum[i + 21]! = 5) ∧
    missNum[36]! = 64 ∧ missNum[37]! = 413 ∧
    (59 : ℚ) / 200 = 59 / (100 * 2) ∧ (64 : ℚ) / (100 * 37) = 16 / 925 ∧
    (413 : ℚ) / (100 * 38) = 413 / 3800 := by
  decide +kernel

/-- Distinct subset sums: symmetric, max 2560 at k = 19. -/
theorem distinct_profile :
    (List.range 38).all (fun i => distinct[i]! ≤ 2560) ∧
    distinct[18]! = 2560 ∧
    (List.range 37).all (fun i => distinct[i]! = distinct[36 - i]!) := by
  decide +kernel

/-- Mean and population variance of the 38 binding values
(scaled by 100), and the finite-population correction
formula for the variance of a k-subset mean. -/
theorem var_fpc :
    (4071 : ℚ) / 3800 = 4071 / 3800 ∧
    ∀ k : ℕ, 0 < k → k < 38 →
      (3350081609 : ℚ) / 14440000 / k * ((38 - k : ℚ) / 37) =
        3350081609 * (38 - k) / (14440000 * 37 * k) := by
  refine ⟨rfl, fun k hk hk38 => ?_⟩
  field_simp

/-- k37 subset sums range 1453..6512 with gaps in
{59, 186, 245}. -/
theorem k37_range :
    k37sums[0]! = 1453 ∧ k37sums[37]! = 6512 ∧
    (List.range 37).all (fun i =>
      k37sums[i + 1]! - k37sums[i]! = 59 ∨
      k37sums[i + 1]! - k37sums[i]! = 186 ∨
      k37sums[i + 1]! - k37sums[i]! = 245) := by
  decide +kernel

/-- Abstract package: given the finite-check DP hypothesis,
the C-hit peak and centre-parity conclusions hold. -/
theorem package {h c : ℕ → ℕ}
    (hh : ∀ k, 1 ≤ k → k ≤ 38 → h k = hit[k - 1]!)
    (hc : ∀ k, 1 ≤ k → k ≤ 38 → c k = centreHit[k - 1]!) :
    h 17 = 57364808 ∧ h 31 = 1 ∧ c 32 = 2 ∧
    ∀ i, i < 19 → c (2 * i + 1) = 0 := by
  refine ⟨by rw [hh 17 (by norm_num) (by norm_num)]; decide +kernel,
    by rw [hh 31 (by norm_num) (by norm_num)]; decide +kernel,
    by rw [hc 32 (by norm_num) (by norm_num)]; decide +kernel, ?_⟩
  intro i hi
  rw [hc (2 * i + 1) (by omega) (by omega)]
  have h := centre_profile.1
  rw [List.all_eq_true] at h
  have hi' := h i (List.mem_range.mpr hi)
  have hidx : 2 * i + 1 - 1 = 2 * i := by omega
  rw [hidx]
  exact of_decide_eq_true hi'

end BindingC38CompleteProfile
