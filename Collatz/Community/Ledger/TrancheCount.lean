/- Tranche both-arm count, small-N certificate.  Core Lean only (no Mathlib),
   no native_decide.  Finite certificate only; this does not prove Collatz
   and discharges no callback.

   C(N,J) = #{x mod 3^(N+1) : Cheap N J x /\ Cheap N J ((9x+8) % 3^(N+1))},
   where Cheap is F_N <= J unfolded as in DonorFiber.lean.  The count is
   evaluated by balanced splitting (countK) over [0, 2^K), K = ceil(log2 M),
   M = 3^(N+1), which keeps kernel recursion depth at K instead of M
   (naive List.range/filter/length hits maxRecDepth already at M = 729).
   The same template at N=7/J=6 (C=1672) exceeded 48 s user CPU and
   2.3 GB RSS in kernel reduction under swarm load and was not finished
   locally; N=6/J=5 below is the largest count checked end-to-end here.
   See ../tranchecounts.md for benchmarks and N=15/17 infeasibility. -/
namespace TrancheCount

/-- Residue after one `E^e O` block, with `n` blocks still remaining. -/
def stepRes (n r e : Nat) : Nat := ((2 ^ (e + 1) * r - 1) / 3) % 3 ^ (n + 1)

/-- `Cheap n J r`: some word of `n` blocks, total `e <= J`, starting at
    residue `r` (mod `3^(n+1)`), every intermediate/final residue a unit. -/
def Cheap : Nat -> Nat -> Nat -> Prop
  | 0, _, r => r % 3 ≠ 0
  | n + 1, J, r =>
      r % 3 ≠ 0 ∧ ∃ e, e ≤ J ∧ (2 ^ (e + 1) * r - 1) % 3 = 0 ∧
        Cheap n (J - e) (stepRes n r e)

/-- Parity-stepped search over the first block exponent: try
    `e, e+2, e+4, ...` where `p = 2^(e+1)` and `rem = J - e`;
    `t` is a fuel bound on the number of trials.  The parity of `e` is
    forced by `r % 3`, so no divisibility test is needed. -/
def anyE2 (f : Nat -> Nat -> Bool) (r mod : Nat) : Nat -> Nat -> Nat -> Bool
  | _, _, 0 => false
  | rem, p, t + 1 =>
      f rem (((p * r - 1) / 3) % mod) ||
        (if 2 ≤ rem then anyE2 f r mod (rem - 2) (4 * p) t else false)

/-- Executable mirror of `Cheap`, parity-stepped. -/
def cheapB2 : Nat -> Nat -> Nat -> Bool
  | 0, _, r => r % 3 != 0
  | n + 1, J, r =>
      if r % 3 == 2 then anyE2 (cheapB2 n) r (3 ^ (n + 1)) J 2 (J / 2 + 1)
      else if r % 3 == 1 then
        (1 ≤ J) && anyE2 (cheapB2 n) r (3 ^ (n + 1)) (J - 1) 4 (J / 2 + 1)
      else false

theorem anyE2_eq_true_iff (f : Nat -> Nat -> Bool) (r mod : Nat) :
    ∀ t rem p, rem < 2 * t ->
      (anyE2 f r mod rem p t = true ↔
        ∃ k, 2 * k ≤ rem ∧ f (rem - 2 * k) (((4 ^ k * p) * r - 1) / 3 % mod) = true)
  | 0, rem, _, h => by omega
  | t + 1, rem, p, h => by
      simp only [anyE2, Bool.or_eq_true]
      constructor
      · rintro (hf | hrec)
        · exact ⟨0, by omega, by simpa using hf⟩
        · by_cases h2 : 2 ≤ rem
          · rw [if_pos h2] at hrec
            obtain ⟨k, hk, hf⟩ := (anyE2_eq_true_iff f r mod t (rem - 2) (4 * p)
              (by omega)).mp hrec
            refine ⟨k + 1, by omega, ?_⟩
            have e1 : rem - 2 * (k + 1) = rem - 2 - 2 * k := by omega
            have e2 : 4 ^ (k + 1) * p = 4 ^ k * (4 * p) := by
              rw [Nat.pow_succ, Nat.mul_assoc]
            rw [e1, e2]; exact hf
          · rw [if_neg h2] at hrec; exact absurd hrec (by simp)
      · rintro ⟨k, hk, hf⟩
        cases k with
        | zero => exact Or.inl (by simpa using hf)
        | succ k =>
          refine Or.inr ?_
          have h2 : 2 ≤ rem := by omega
          rw [if_pos h2]
          apply (anyE2_eq_true_iff f r mod t (rem - 2) (4 * p) (by omega)).mpr
          refine ⟨k, by omega, ?_⟩
          have e1 : rem - 2 - 2 * k = rem - 2 * (k + 1) := by omega
          have e2 : 4 ^ k * (4 * p) = 4 ^ (k + 1) * p := by
            rw [Nat.pow_succ, Nat.mul_assoc]
          rw [e1, e2]; exact hf

private theorem pow4_mul_two (k : Nat) : 4 ^ k * 2 = 2 ^ (2 * k + 1) := by
  have h : (4 : Nat) ^ k = 2 ^ (2 * k) := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
  rw [h, Nat.pow_succ]

private theorem pow4_mul_four (k : Nat) : 4 ^ k * 4 = 2 ^ (2 * k + 2) := by
  have h : (4 : Nat) ^ k = 2 ^ (2 * k) := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul]
  rw [h, show 2 * k + 2 = (2 * k + 1) + 1 from rfl, Nat.pow_succ, Nat.pow_succ]
  omega

private theorem mod3_pow4 (k : Nat) : (4 ^ k) % 3 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

theorem cheapB2_eq_true_iff : ∀ n J r, cheapB2 n J r = true ↔ Cheap n J r
  | 0, _, r => by simp [cheapB2, Cheap]
  | n + 1, J, r => by
      have ih := cheapB2_eq_true_iff n
      simp only [Cheap]
      by_cases hr2 : r % 3 = 2
      · have hcheap : cheapB2 (n + 1) J r
            = anyE2 (cheapB2 n) r (3 ^ (n + 1)) J 2 (J / 2 + 1) := by
          simp [cheapB2, hr2]
        rw [hcheap, anyE2_eq_true_iff _ _ _ _ _ _ (by omega)]
        constructor
        · rintro ⟨k, hk, hf⟩
          refine ⟨by omega, 2 * k, hk, ?_, ?_⟩
          · have hp := pow4_mul_two k
            have : (2 ^ (2 * k + 1) * r - 1) % 3 = 0 := by
              have hmod : 2 ^ (2 * k + 1) % 3 = 2 := by
                rw [← pow4_mul_two k, Nat.mul_mod, mod3_pow4]
              have hprod : (2 ^ (2 * k + 1) * r) % 3 = 1 := by
                rw [Nat.mul_mod, hmod, hr2]
              omega
            simpa [Nat.add_comm] using this
          · apply (ih (J - 2 * k) _).mp
            have hp := pow4_mul_two k
            show cheapB2 n (J - 2 * k) (((2 ^ (2 * k + 1) * r - 1) / 3) % 3 ^ (n + 1)) = true
            rw [← hp]
            exact hf
        · rintro ⟨_, e, he, hdiv, hrec⟩
          have heven : e % 2 = 0 := by
            by_cases hodd : e % 2 = 0
            · exact hodd
            exfalso
            have : e % 2 = 1 := by omega
            obtain ⟨k, hk⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
            rw [hk] at hdiv
            have hmod : 2 ^ (2 * k + 1 + 1) % 3 = 1 := by
              rw [show 2 * k + 1 + 1 = 2 * k + 2 from rfl, ← pow4_mul_four k,
                Nat.mul_mod, mod3_pow4]
            have hprod : (2 ^ (2 * k + 1 + 1) * r) % 3 = 2 := by
              rw [Nat.mul_mod, hmod, hr2]
            omega
          obtain ⟨k, hk⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
          refine ⟨k, by omega, ?_⟩
          apply (ih (J - 2 * k) _).mpr
          have hp := pow4_mul_two k
          rw [hk] at hrec
          show Cheap n (J - 2 * k) (((4 ^ k * 2 * r - 1) / 3) % 3 ^ (n + 1))
          rw [hp]
          exact hrec
      · by_cases hr1 : r % 3 = 1
        · have hcheap : cheapB2 (n + 1) J r
              = ((1 ≤ J) && anyE2 (cheapB2 n) r (3 ^ (n + 1)) (J - 1) 4 (J / 2 + 1)) := by
            simp [cheapB2, hr1]
          rw [hcheap]
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          rw [anyE2_eq_true_iff _ _ _ _ _ _ (by omega)]
          constructor
          · rintro ⟨hJ, k, hk, hf⟩
            refine ⟨by omega, 2 * k + 1, by omega, ?_, ?_⟩
            · have hmod : 2 ^ (2 * k + 1 + 1) % 3 = 1 := by
                rw [show 2 * k + 1 + 1 = 2 * k + 2 from rfl, ← pow4_mul_four k,
                  Nat.mul_mod, mod3_pow4]
              have hprod : (2 ^ (2 * k + 1 + 1) * r) % 3 = 1 := by
                rw [Nat.mul_mod, hmod, hr1]
              omega
            · apply (ih (J - (2 * k + 1)) _).mp
              have hp := pow4_mul_four k
              have e1 : J - 1 - 2 * k = J - (2 * k + 1) := by omega
              rw [e1] at hf
              show cheapB2 n (J - (2 * k + 1))
                (((2 ^ (2 * k + 1 + 1) * r - 1) / 3) % 3 ^ (n + 1)) = true
              rw [show 2 * k + 1 + 1 = 2 * k + 2 from rfl, ← hp]
              exact hf
          · rintro ⟨_, e, he, hdiv, hrec⟩
            have hodd : e % 2 = 1 := by
              by_cases hodd : e % 2 = 1
              · exact hodd
              exfalso
              have : e % 2 = 0 := by omega
              obtain ⟨k, hk⟩ : ∃ k, e = 2 * k := ⟨e / 2, by omega⟩
              rw [hk] at hdiv
              have hmod : 2 ^ (2 * k + 1) % 3 = 2 := by
                rw [← pow4_mul_two k, Nat.mul_mod, mod3_pow4]
              have hprod : (2 ^ (2 * k + 1) * r) % 3 = 2 := by
                rw [Nat.mul_mod, hmod, hr1]
              omega
            obtain ⟨k, hk⟩ : ∃ k, e = 2 * k + 1 := ⟨e / 2, by omega⟩
            refine ⟨by omega, k, by omega, ?_⟩
            apply (ih (J - 1 - 2 * k) _).mpr
            have hp := pow4_mul_four k
            have e1 : J - 1 - 2 * k = J - (2 * k + 1) := by omega
            rw [hk] at hrec
            show Cheap n (J - 1 - 2 * k) (((4 ^ k * 4 * r - 1) / 3) % 3 ^ (n + 1))
            rw [hp, e1]
            exact hrec
        · have hr0 : r % 3 = 0 := by omega
          have hcheap : cheapB2 (n + 1) J r = false := by
            simp [cheapB2, hr2, hr1]
          rw [hcheap]
          simp [hr0]

/-- Balanced count of `x ∈ [lo, lo + 2^k)` with `x < M` and `Q x = true`. -/
def countK (M : Nat) (Q : Nat -> Bool) : Nat -> Nat -> Nat
  | 0, lo => if lo < M && Q lo then 1 else 0
  | k + 1, lo => countK M Q k lo + countK M Q k (lo + 2 ^ k)

theorem countK_eq_filter_range (M : Nat) (Q : Nat -> Bool) :
    ∀ k lo, countK M Q k lo
      = ((List.range (2 ^ k)).filter (fun t => lo + t < M && Q (lo + t))).length
  | 0, lo => by
      by_cases h : (lo < M && Q lo) = true <;> simp [countK, h]
  | k + 1, lo => by
      have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
        rw [Nat.pow_succ]; omega
      rw [countK, countK_eq_filter_range M Q k lo,
        countK_eq_filter_range M Q k (lo + 2 ^ k), hpow, List.range_add,
        List.filter_append, List.length_append]
      congr 1
      rw [List.filter_map, List.length_map]
      congr 1
      apply List.filter_congr
      intro t _
      have : lo + (2 ^ k + t) = lo + 2 ^ k + t := by omega
      simp only [Function.comp_apply, this]

theorem filter_range_guard (Q : Nat -> Bool) {a b : Nat} (h : a ≤ b) :
    ((List.range b).filter (fun t => t < a && Q t)).length
      = ((List.range a).filter Q).length := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  rw [List.range_add, List.filter_append, List.length_append, List.filter_map,
    List.length_map]
  have hempty : (List.range c).filter ((fun t => t < a && Q t) ∘ fun x => a + x)
      = [] := by
    rw [List.filter_eq_nil_iff]
    intro t _ htrue
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq] at htrue
    omega
  rw [hempty]
  simp only [List.length_nil, Nat.add_zero]
  congr 1
  apply List.filter_congr
  intro t ht
  simp [List.mem_range.mp ht]

/-- Both-arm tranche count at N = 6, J = 5: C(6,5) = 515
    (x ranging over [0, 3^7) = [0, 2187), balanced over [0, 2^12)). -/
theorem count_6_5 :
    countK 2187 (fun x => cheapB2 6 5 x && cheapB2 6 5 ((9 * x + 8) % 2187)) 12 0
      = 515 := by decide +kernel

/-- Same count in filter-over-range form; via `cheapB2_eq_true_iff` this is
    `#{x < 3^7 : Cheap 6 5 x /\ Cheap 6 5 ((9x+8) % 3^7)} = 515`. -/
theorem count_6_5_filter :
    ((List.range 2187).filter
      (fun x => cheapB2 6 5 x && cheapB2 6 5 ((9 * x + 8) % 2187))).length
      = 515 := by
  have h := countK_eq_filter_range 2187
    (fun x => cheapB2 6 5 x && cheapB2 6 5 ((9 * x + 8) % 2187)) 12 0
  simp only [Nat.zero_add] at h
  rw [count_6_5, filter_range_guard _ (by omega : 2187 ≤ 2 ^ 12)] at h
  exact h.symm

#print axioms count_6_5_filter
#print axioms cheapB2_eq_true_iff

end TrancheCount
