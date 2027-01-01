import Collatz.Community.Ledger.BalancedGapCylinder
import Collatz.Community.Ledger.FloorSignedAlignment
import Mathlib.Data.Nat.Prime.Basic

namespace CollatzConjecture.DenseAffineMerger

private theorem affine_hit (B b M R : ℕ) (hB : 0 < B) (hM : 0 < M)
    (cop : M.Coprime B) : ∃ c w : ℕ, 0 < c ∧ B*c+b = M*w+R := by
  let z := Nat.chineseRemainder cop R b
  let v := z.val + (M*B)*(R+b+1)
  have hm : M ∣ (M*B)*(R+b+1) := ⟨B*(R+b+1), by ring⟩
  have hb : B ∣ (M*B)*(R+b+1) := ⟨M*(R+b+1), by ring⟩
  have vR : v ≡ R [MOD M] := by
    simpa [v] using z.property.1.add hm.modEq_zero_nat
  have vb : v ≡ b [MOD B] := by
    simpa [v] using z.property.2.add hb.modEq_zero_nat
  have bound : R+b+1 ≤ (M*B)*(R+b+1) := by
    simpa using Nat.mul_le_mul_right (R+b+1) (show 1 ≤ M*B from Nat.mul_pos hM hB)
  have hvr : R ≤ v := by dsimp [v]; omega
  have hvb : b ≤ v := by dsimp [v]; omega
  obtain ⟨c,hc⟩ := (Nat.modEq_iff_exists_eq_add hvb).mp vb.symm
  obtain ⟨w,hw⟩ := (Nat.modEq_iff_exists_eq_add hvr).mp vR.symm
  refine ⟨c,w,?_, by omega⟩
  by_contra! hc0
  simp [show c = 0 by omega] at hc
  dsimp [v] at hc
  omega

private theorem halves (k v : ℕ) : shortcutStep^[k] (2^k*v) = v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, show 2^k*2*v = 2*(2^k*v) by ring, Function.iterate_succ_apply]
    have step (n : ℕ) : shortcutStep (2*n) = n := by simp [shortcutStep]
    rw [step, ih]

private theorem offset_split (h : ℤ) :
    ∃ l u : ℕ, (u : ℤ)+h = (l : ℤ) ∧ (l = 0 ∨ u = 0) := by
  by_cases hh : 0 ≤ h
  · exact ⟨h.toNat, 0, by simp [Int.toNat_of_nonneg hh], Or.inr rfl⟩
  · refine ⟨0, (-h).toNat, ?_, Or.inl rfl⟩
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ -h)]
    omega

/-- A positive dyadic subprogression of a pair of affine arms with slope ratio
`3^g` admits a common, finite merger time. The equal-slope case permits either
intercept. For a positive gap in the slope exponents, the upper intercept must
be prime to three. -/
theorem denseAffineMerger (A a b g : ℕ) (hA : Odd A)
    (unit : g = 0 ∨ ¬ 3 ∣ b) :
    ∃ d c t : ℕ, ∀ j : ℕ,
      let n := 2^d*j+c
      0 < A*n+a ∧ 0 < 3^g*A*n+b ∧
        shortcutStep^[t] (A*n+a) = shortcutStep^[t] (3^g*A*n+b) := by
  let p : ℤ := (3:ℤ)^g*a-b
  have hp (hg : 0 < g) : ¬ (3 : ℤ) ∣ p := by
    intro hdiv
    have hpow : (3:ℤ) ∣ (3:ℤ)^g := dvd_pow_self _ hg.ne'
    have hdiff := dvd_sub (dvd_mul_of_dvd_left hpow (a:ℤ)) hdiv
    have hb : (3:ℤ) ∣ (b:ℤ) := by
      convert hdiff using 1
      dsimp [p]
      ring
    exact (unit.resolve_left hg.ne') (by exact_mod_cast hb)
  obtain ⟨k,h,_,align⟩ := FloorSignedAlignment.align g p hp
  obtain ⟨l,u,hlu,zero⟩ := offset_split h
  obtain ⟨m,r,_,merge⟩ := BalancedGapCylinder.balancedGap (l+u)
  let B := 3^g*A
  have Bodd : Odd B := (show Odd (3:ℕ) by decide).pow.mul hA
  have Apos : 0 < A := by obtain ⟨q,hq⟩ := hA; omega
  have Bpos : 0 < B := by dsimp [B]; positivity
  obtain ⟨c,w,hc,hit⟩ := affine_hit B b (2^(k+m)) (2^k*(r+u)) Bpos
    (Nat.two_pow_pos _) (Bodd.coprime_two_left.pow_left _)
  refine ⟨k+m,c,m+k,fun j => ?_⟩
  let n := 2^(k+m)*j+c
  let X := A*n+a
  let Y := B*n+b
  let W := 2^m*(B*j+w)+r
  have y : Y = 2^k*(W+u) := by
    calc
      _ = 2^(k+m)*(B*j)+(B*c+b) := by dsimp only [Y,n]; ring
      _ = _ := by rw [hit,pow_add]; dsimp only [W]; ring
  have equation : (3:ℤ)^g * (X:ℤ) = 2^k * ((W+u:ℕ):ℤ) + p := by
    calc
      _ = (Y:ℤ) + p := by dsimp only [X,Y,B,p]; push_cast; ring
      _ = _ := by rw [y]; push_cast; rfl
  have xk : shortcutStep^[k] X = W+l := by
    have hx := align X (W+u) equation
    have hx' : ((shortcutStep^[k] X : ℕ) : ℤ) = ((W+l : ℕ) : ℤ) := by
      push_cast at hx ⊢
      omega
    exact_mod_cast hx'
  have yk : shortcutStep^[k] Y = W+u := by rw [y, halves]
  have equality : shortcutStep^[m] (W+l) = shortcutStep^[m] (W+u) := by
    have hm := merge (B*j+w)
    change shortcutStep^[m] W = shortcutStep^[m] (W+(l+u)) at hm
    rcases zero with rfl | rfl
    · simpa using hm
    · simpa using hm.symm
  change 0 < X ∧ 0 < Y ∧ _
  have hn : 0 < n := by dsimp [n]; omega
  refine ⟨by dsimp [X]; positivity, by dsimp [Y]; positivity, ?_⟩
  change shortcutStep^[m+k] X = shortcutStep^[m+k] Y
  simp only [Function.iterate_add_apply, xk, yk, equality]

end CollatzConjecture.DenseAffineMerger

#print axioms CollatzConjecture.DenseAffineMerger.denseAffineMerger
