import Collatz.Community.Ledger.TriplingCrossClockSignedFold

/-! A paired affine descent to a strictly cheaper comparison. The two
ordinary words have distinct intercepts but the same final slope. -/
namespace CollatzConjecture.TriplingClockThirteenAffineFifteen
open Function
set_option maxHeartbeats 1200000

private theorem labels {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {x y t : ℕ} (h : shortcutStep^[t] x=y) : P x ↔ P y := by
  subst y
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The same smaller parent supplies both sides of an adjacent comparison. -/
theorem pairedSteps (k : ℕ) :
    shortcutStep^[15] (190207+294912*k)=342761+531441*k ∧
    shortcutStep^[15] (9*(190207+294912*k)-1)=342760+531441*k := by
  have lo : 190207+294912*k=26367+2^15*(5+9*k) := by ring
  have hi : 9*(190207+294912*k)-1=237302+2^15*(45+81*k) := by omega
  constructor
  · rw [lo,shortcutIterate_add_pow,
      show shortcutStep^[15] 26367=47516 by decide,
      show shortcutSlope 15 26367=59049 by decide]
    ring
  · rw [hi,shortcutIterate_add_pow,
      show shortcutStep^[15] 237302=47515 by decide,
      show shortcutSlope 15 237302=6561 by decide]
    ring

private theorem light {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W)
    {x : ℕ} (binary : x%32768=26367)
    (one : x%4782969≠1) (minus : x%4782969≠4782952) : W x≤x := by
  have h1 : x%8192≠2031 := by omega
  have h2 : x%16≠1 := by omega
  have h3 : x%1099511627776≠1099511627759 := by omega
  have h4 : x%1099511627776≠1099511627768 := by omega
  have h5 : x%1099511627776≠1099511627775 := by omega
  have h6 : x%1099511627776≠0 := by omega
  apply hw.2.2 x _ (.inl (by omega)) (by omega)
  simp [extendedTriplingWeight,h1,h2,one,minus,h3,h4,h5,h6]

private def fourFold : TriplingCrossClockSignedFold.Certificate := ⟨2225,22⟩
private theorem fourFoldValid : fourFold.Valid 13 4 := by decide +kernel

/-- On a new phase-three ternary band, one light smaller comparison pays both
original arms. Every depth and cofactor are allowed subject to the physical
clock equation; no new induction hypothesis at the helper is used. -/
theorem triplingClockThirteenPhaseThreeAffineFifteen
    {P : ℕ→Prop} {W : ℕ→ℕ} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {b d u v k : ℕ}
    (deep : 1≤d) (base : b=2^d*u) (ray : b=685522+1062882*k)
    (oddv : Odd v) (physical : 3^(d+3)*u=1+2^13*v)
    (one : (190207+294912*k)%4782969≠1)
    (minus : (190207+294912*k)%4782969≠4782952)
    (below : TriplingAgreementBelowWith W P b) : P b ↔ P (9*b-1) := by
  let H := 190207+294912*k
  let Z := 342761+531441*k
  have bZ : b=2*Z := by dsimp [Z]; omega
  have hu : 0<u := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at physical; omega
  have rank := (extendedTriplingWeight_ge b).trans (hw.1 b)
  have hbudget : W H < W b :=
    (light hw (by change (190207+294912*k)%32768=26367;omega) one minus).trans_lt
      ((by dsimp [H,Z] at *; omega : H<b).trans_le rank)
  have gate := below H (by dsimp [H];omega) (by dsimp [H];omega) hbudget
  have pair := pairedSteps k
  have first : P H ↔ P Z := labels hp pair.1
  have last : P (9*H-1) ↔ P (Z-1) := by
    exact labels hp (pair.2.trans (by dsimp [Z];omega))
  have adjacent : P Z ↔ P (Z-1) := first.symm.trans (gate.trans last)
  let h := d-1
  have bhalf : b=2*(2^h*u) := by
    rw [base,show d=1+h by dsimp [h];omega,pow_add]
    ring
  have zhalf : Z=2^h*u := by omega
  have site : P (Z-1) ↔ P v := by
    rw [zhalf]
    exact TriplingCrossClockSignedFold.signedSite hp fourFoldValid hu oddv
      (show 3^(h+4)*u=1+2^13*v by rwa [show h+4=d+3 by dsimp [h];omega])
  have upper := triplingUpperHalving_upperLabel hp hu (by decide : 2≤13) (Or.inr rfl) physical
  rw [←base] at upper
  have lower : P b ↔ P Z := by
    rw [bZ]
    exact labels hp (shortcutFork_halvings 1 Z)
  exact lower.trans (adjacent.trans (site.trans upper.symm))

#print axioms pairedSteps
#print axioms triplingClockThirteenPhaseThreeAffineFifteen
end CollatzConjecture.TriplingClockThirteenAffineFifteen
