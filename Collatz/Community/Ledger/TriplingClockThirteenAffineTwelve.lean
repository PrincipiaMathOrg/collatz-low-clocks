import Collatz.Community.Ledger.TriplingCrossClockSignedFold

/-! A twelve-step affine comparison for the phase-two upper clock thirteen.
On B ≡ 3727 (mod 6561) the helper's two arms reach B/8 and B/8−1. -/
namespace CollatzConjecture.TriplingClockThirteenAffineTwelve

open Function

def helper (B : ℕ) : ℕ := (512*B-4805)/729

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {x y h : ℕ} (eqn : shortcutStep^[h] x=y) : P x ↔ P y := by
  subst y
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The six-odd and four-odd words give the two affine endpoints simultaneously. -/
theorem affineTwelveSteps (j : ℕ) :
    shortcutStep^[12] (7219+36864*j) = 1286+6561*j ∧
    shortcutStep^[12] (9*(7219+36864*j)-1) = 1285+6561*j := by
  have lo : 7219+36864*j=7219+2^12*(9*j) := by omega
  have hi : 9*(7219+36864*j)-1=64970+2^12*(81*j) := by omega
  constructor
  · rw [lo,shortcutIterate_add_pow,show shortcutStep^[12] 7219=1286 by decide,
      show shortcutSlope 12 7219=729 by decide];omega
  · rw [hi,shortcutIterate_add_pow,show shortcutStep^[12] 64970=1285 by decide,
      show shortcutSlope 12 64970=81 by decide];omega

private theorem light {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {c : ℕ}
    (binary : c%16=3) (one : c%4782969≠1) (minus : c%4782969≠4782952) : W c≤c := by
  have h4 : c%4≠1 := by omega
  have h16 : c%16≠1 := by omega
  have h8 : c%8192≠2031 := by omega
  have h18 : c%262144≠194543 := by omega
  have h1 : c%1099511627776≠1099511627775 := by omega
  have h2 : c%1099511627776≠1099511627768 := by omega
  have h3 : c%1099511627776≠1099511627759 := by omega
  have h0 : c%1099511627776≠0 := by omega
  apply hw.2.2 c _ (.inl h4) h18
  simp [extendedTriplingWeight,h8,h16,h1,h2,h3,h0,one,minus]

/-- At every depth at least three, the only excluded helper residues are the
    two ternary surcharges of the original rank. -/
theorem phaseTwoAffineTwelve {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {B d u v : ℕ} (depth : 3≤d) (base : B=2^d*u)
    (physical : 3^(d+2)*u=1+2^13*v) (odd : Odd v) (band : B%6561=3727)
    (one : helper B%4782969≠1) (minus : helper B%4782969≠4782952)
    (below : TriplingAgreementBelowWith W P B) : P B ↔ P (9*B-1) := by
  let h := d-3
  let Z := 2^h*u
  have form : B=8*Z := by
    rw [base,show d=3+h by dsimp [h];omega,pow_add]
    dsimp only [Z]; ring
  let j := B/52488
  have row : B=10288+52488*j := by dsimp [j]; clear * - form band; omega
  have mid : Z=1286+6561*j := by clear * - form row;omega
  have gate : helper B=7219+36864*j := by unfold helper; clear * - row;omega
  have pay := light hw (c:=helper B) (by clear * - gate;omega) one minus
  have earlier := below (helper B) (by clear * - gate;omega) (by clear * - gate;omega)
    (pay.trans_lt ((show helper B<B by clear * - gate row;omega).trans_le
      ((extendedTriplingWeight_ge B).trans (hw.1 _))))
  have hu : 0<u := by by_contra! n; simp [Nat.eq_zero_of_le_zero n] at physical; omega
  have donor := TriplingCrossClockSignedFold.signedSite hp TriplingCrossClockSignedFold.clock13 hu odd
    (show 3^(h+5)*u=1+2^13*v by rwa [show h+5=d+2 by dsimp [h];omega])
  change P (Z-1) ↔ P v at donor
  have upper := triplingUpperHalving_upperLabel hp hu (by decide : 2≤13) (Or.inl rfl) physical
  rw [←base] at upper
  have lower : P B ↔ P Z := by
    apply label hp (h:=3)
    rw [form,show 8*Z=0+2^3*Z by omega,shortcutIterate_add_pow]
    simp [show shortcutStep^[3] 0=0 by decide, show shortcutSlope 3 0=1 by decide]
  obtain ⟨a,b⟩ := affineTwelveSteps j
  rw [←gate,←mid] at a
  rw [←gate,show 1285+6561*j=Z-1 by clear * - mid;omega] at b
  exact lower.trans ((label hp a).symm.trans
    (earlier.trans ((label hp b).trans (donor.trans upper.symm))))

#print axioms affineTwelveSteps
#print axioms phaseTwoAffineTwelve
end CollatzConjecture.TriplingClockThirteenAffineTwelve
