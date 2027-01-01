import Collatz.Community.Ledger.PureSignedOffsetShape

namespace CollatzConjecture.PureSignedOffsetEventuallyOdd
open Function ScaledSignedPeriodicPump PureSignedOffsetShape

theorem evenClocks_add (n m : ℕ) (x : ℤ) :
    evenClocks (n+m) x = evenClocks n x + evenClocks m ((step 1)^[n] x) := by
  induction n generalizing x with
  | zero => simp [evenClocks]
  | succ n ih =>
    rw [show n+1+m=n+m+1 by omega, evenClocks, evenClocks,
      iterate_succ_apply, ih, Nat.add_assoc]

private theorem cancelThree (n : ℕ) (z : ℤ) (h : (2:ℤ)^n ∣ 3*z) :
    (2:ℤ)^n ∣ z := by
  induction n generalizing z with
  | zero => simp
  | succ n ih =>
    obtain ⟨k, hk⟩ := h
    rw [pow_succ, show (2:ℤ)^n*2*k=2*((2:ℤ)^n*k) by ring] at hk
    have even : z % 2 = 0 := by omega
    have half : z=2*(z/2) := by omega
    have divided : 3*(z/2)=(2:ℤ)^n*k := by
      have h₂ : 2*(3*(z/2))=2*((2:ℤ)^n*k) := by
        calc
          _ = 3*(2*(z/2)) := by ring
          _ = 3*z := by rw [← half]
          _ = _ := hk
      omega
    obtain ⟨q, hq⟩ := ih (z/2) ⟨k, divided⟩
    refine ⟨q, ?_⟩
    calc
      z = 2*(z/2) := half
      _ = 2*((2:ℤ)^n*q) := by rw [hq]
      _ = (2:ℤ)^(n+1)*q := by rw [pow_succ]; ring

theorem oddPrefixDivides (n : ℕ) (x : ℤ) (h : evenClocks n x=0) :
    (2:ℤ)^n ∣ x+1 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [evenClocks] at h
    have odd : x%2≠0 := by intro even; rw [if_pos even] at h; omega
    rw [if_neg odd, zero_add] at h
    obtain ⟨z, hz⟩ := ih (step 1 x) h
    have stepEq : 2*(step 1 x+1)=3*(x+1) := by
      rw [step, if_neg odd]
      omega
    apply cancelThree
    refine ⟨z, ?_⟩
    calc
      3*(x+1) = 2*(step 1 x+1) := stepEq.symm
      _ = 2*((2:ℤ)^n*z) := by rw [hz]
      _ = (2:ℤ)^(n+1)*z := by rw [pow_succ]; ring

theorem noEvenMeansFixed (x : ℤ) (h : ∀ n, evenClocks n x=0) : x = -1 := by
  have bound (n : ℕ) : (n:ℤ)+1≤(2:ℤ)^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [pow_succ]; push_cast; omega
  let n := (x+1).natAbs
  obtain ⟨q, hq⟩ := oddPrefixDivides n x (h n)
  have range : -(n:ℤ)≤x+1 ∧ x+1≤(n:ℤ) := by
    have absolute := Int.natCast_natAbs (x+1)
    change ((x+1).natAbs:ℤ)=|x+1| at absolute
    exact ⟨by rw [show (n:ℤ)=|x+1| from absolute]; exact neg_abs_le _,
      by rw [show (n:ℤ)=|x+1| from absolute]; exact le_abs_self _⟩
  by_cases qpos : 0<q
  · have big := mul_le_mul_of_nonneg_left (show (1:ℤ)≤q by omega)
      (show 0≤(2:ℤ)^n by positivity)
    rw [mul_one, ←hq] at big
    have power := bound n
    omega
  · have qzero : q=0 := by
      by_contra neq
      have small := mul_le_mul_of_nonneg_left (show q≤(-1:ℤ) by omega)
        (show 0≤(2:ℤ)^n by positivity)
      rw [mul_neg_one, ←hq] at small
      have power := bound n
      omega
    rw [qzero, mul_zero] at hq
    omega

theorem boundedEvenReachesFixed (x : ℤ) (j : ℕ) (h : ∀ n, evenClocks n x≤j) :
    ∃ n, (step 1)^[n] x = -1 := by
  induction j with
  | zero =>
    exact ⟨0, noEvenMeansFixed x (fun n => Nat.le_zero.mp (h n))⟩
  | succ j ih =>
    by_cases reaches : ∃ n, evenClocks n x=j+1
    · obtain ⟨n, hn⟩ := reaches
      refine ⟨n, noEvenMeansFixed _ ?_⟩
      intro m
      have hm := h (n+m)
      rw [evenClocks_add, hn] at hm
      omega
    · apply ih
      intro n
      have hn := h n
      have neq : evenClocks n x ≠ j+1 := fun eq => reaches ⟨n, eq⟩
      omega

theorem cofinalBudget (d j : ℕ) (hd : 0 < d)
    (h : ∀ n, ∃ m, n ≤ m ∧ evenClocks m (-(d:ℤ)) ≤ j) :
    (∃ n, (step 1)^[n] (-(d:ℤ)) = -1) ∧ (d:ℤ) ≤ (2:ℤ)^j := by
  have budget (n : ℕ) : evenClocks n (-(d:ℤ)) ≤ j := by
    obtain ⟨m, hnm, hm⟩ := h n
    rw [show m=n+(m-n) by omega, evenClocks_add] at hm
    omega
  obtain ⟨n, arrives⟩ := boundedEvenReachesFixed (-(d:ℤ)) j budget
  exact ⟨⟨n, arrives⟩, (inverseBound n d hd arrives).trans
    (pow_le_pow_right₀ (by norm_num) (budget n))⟩

#print axioms evenClocks_add
#print axioms oddPrefixDivides
#print axioms noEvenMeansFixed
#print axioms boundedEvenReachesFixed
#print axioms cofinalBudget
end CollatzConjecture.PureSignedOffsetEventuallyOdd
