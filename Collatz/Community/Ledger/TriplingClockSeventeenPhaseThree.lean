import Collatz.Community.Ledger.TriplingOriginalBudgetIntervalRoute

/-!
# Funding the phase d+3 clock-17 donor
For the parent b, write c=b/64 and n=4c−1. Two odd shortcuts take n to
9c−1. The original induction pays c unless it lies in one of two exceptional
ternary classes. Each exceptional class has a fixed light route from n to the
ranked initial interval. The clock-17 donor theorem then identifies the labels
of n and the actual upper cofactor.
-/
namespace CollatzConjecture.TriplingClockSeventeenPhaseThree
open TriplingAffineRoute
set_option maxHeartbeats 1500000

-- Route digits follow the public order D,H,O,I,G,R.
private def firstWord : List ℕ := [2,2,0,0,0,0,3,0,5,0,0,0,3,3,0,3,5,1,2,1,1,1]
private def secondWord : List ℕ := [2,2,0,0,0,0,0,0,3,3,3,0,3,3,0,3,3,0,3,3,3,5,1,1,1]
private theorem firstPaid : TriplingOriginalBudgetIntervalRoute.checkBudgetRoute 133923135 306110016 16 38 firstWord=true := by decide +kernel
private theorem secondPaid : TriplingOriginalBudgetIntervalRoute.checkBudgetRoute 172186815 306110016 16 38 secondWord=true := by decide +kernel

private theorem signedTwo (P : ℕ→Prop) (hp : ∀ n,P n ↔ P (shortcutStep n)) (c : ℕ)
    (hc : 0<c) : P (4*c-1) ↔ P (9*c-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  have a : shortcutStep (4*(k+1)-1)=6*k+5 := by
    rw [show 4*(k+1)-1=2*(2*k+1)+1 by omega]
    simp [shortcutStep]; omega
  have b : shortcutStep (6*k+5)=9*(k+1)-1 := by
    rw [show 6*k+5=2*(3*k+2)+1 by omega]
    simp [shortcutStep]; omega
  exact (hp _).trans ((by rw [a] : P (shortcutStep (4*(k+1)-1)) ↔ P (6*k+5)).trans
    ((hp _).trans (by rw [b])))

private theorem exceptionPaid {P : ℕ→Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    {W : ℕ→ℕ} (hw : TriplingRaisedWeightCompatible W) {b n seed : ℕ} {word : List ℕ}
    (pass : TriplingOriginalBudgetIntervalRoute.checkBudgetRoute seed 306110016 16 38 word=true)
    (hseed : seed<306110016) (binary : n ≡ seed [MOD 64]) (ternary : n ≡ seed [MOD 4782969])
    (budget : 16*n ≤ W b) (below : TriplingAgreementBelowWith W P b) : P n ↔ P 1 := by
  have m := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 64 4782969)).mp ⟨binary,ternary⟩
  change n%306110016=seed%306110016 at m
  rw [Nat.mod_eq_of_lt hseed] at m
  let k := n/306110016
  have coords : n=seed+306110016*k := by dsimp [k]; omega
  rw [coords] at budget ⊢
  obtain ⟨a,pos,small,labels⟩ := TriplingOriginalBudgetIntervalRoute.interval_route_sound_of_budget hp hw pass k budget below
  exact labels.trans (TriplingInitialInterval38.initial_interval hp hw below pos (small.trans_le budget))

private theorem stripHalvings {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (d u : ℕ) :
    P (2^d*u) ↔ P u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,Nat.mul_comm (2^d) 2,Nat.mul_assoc]
    exact (hp _).trans (by simpa [shortcutStep] using ih)

/-- The opposite phase of the clock-17 signed donor, at depths 10 through 45, with every admitted parent and every odd cofactor. -/
theorem triplingClockSeventeenEntirePhaseThreeAtDepthsTenThroughFortyFive {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {b d u v : ℕ} (hd : 10≤d) (hi : d≤45) (base : b=2^d*u) (adm : b%9=1)
    (hv : Odd v) (physical : 3^(d+3)*u=1+2^17*v)
    (below : TriplingAgreementBelowWith W P b) : P b ↔ P (9*b-1) := by
  have hu : 0<u := by by_contra! z; rw [show u=0 by omega,mul_zero] at physical; omega
  let h := d-4
  let n := 2^h*u-1
  have split : d = h+4 := by dsimp [h]; omega
  have pos : 0<2^h*u := Nat.mul_pos (by positivity) hu
  have base16 : b=16*(n+1) := by
    dsimp only [n]
    rw [Nat.sub_add_cancel pos, base, split, pow_add]
    norm_num
    ring
  let e := d-6
  let c := 2^e*u
  have ce : 0<c := Nat.mul_pos (by positivity) hu
  have hc : 2^h*u=4*c := by
    dsimp only [c]
    rw [show h=2+e by dsimp [h,e];omega,pow_add]
    ring
  have nc : n=4*c-1 := by dsimp only [n]; rw [hc]
  have parent : b=64*c := by clear * - base16 nc ce; omega
  have c9 : c%9=1 := by clear * - parent adm; omega
  have h16 : 16 ∣ c := (Nat.pow_dvd_pow 2 (show 4≤e by dsimp [e];omega)).trans (dvd_mul_right _ _)
  have c16 : c%16=0 := Nat.mod_eq_zero_of_dvd h16
  have mod64 : n%64=63 := by clear * - c16 nc ce; omega
  have rank := (extendedTriplingWeight_ge b).trans (hw.1 b)
  have budget : 16*n≤W b := by apply le_trans _ rank; omega
  have paid : P n ↔ P 1 := by
    by_cases one : c%4782969=1
    · apply exceptionPaid hp hw firstPaid (by decide) (by exact mod64) _ budget below
      change n%4782969=3
      clear * - nc ce one
      omega
    by_cases minus : c%4782969=4782952
    · apply exceptionPaid hp hw secondPaid (by decide) (by exact mod64) _ budget below
      change n%4782969=4782900
      clear * - nc ce minus
      omega
    have c40 : c%1099511627776≠0 := by
      intro zero
      have all : 1099511627776 ∣ c := Nat.dvd_of_mod_eq_zero zero
      have part : 2^e*2 ∣ 2^e*u := by
        rw [←pow_succ]
        exact (Nat.pow_dvd_pow 2 (show e+1≤40 by dsimp [e]; omega)).trans all
      have even : 2 ∣ u := Nat.dvd_of_mul_dvd_mul_left (by positivity) part
      obtain ⟨v',he⟩ := even
      have ab : Even (3^(d+3)*u) := even_iff_two_dvd.mpr (dvd_mul_of_dvd_right ⟨v',he⟩ _)
      rw [physical] at ab
      rcases ab with ⟨w,hw'⟩
      change 1+131072*v=w+w at hw'
      omega
    have light : extendedTriplingWeight c=c := by
      have a : c%8192≠2031 := by clear * - c16; omega
      have b₁ : c%16≠1 := by clear * - c16; omega
      have c₁ : c%1099511627776≠1099511627759 := by clear * - c16; omega
      have c₂ : c%1099511627776≠1099511627768 := by clear * - c16; omega
      have c₃ : c%1099511627776≠1099511627775 := by clear * - c16; omega
      simp [extendedTriplingWeight,a,b₁,one,minus,c₁,c₂,c₃,c40]
    have h4 : c%4≠1 := by clear * - c16; omega
    have h18 : c%262144≠194543 := by clear * - c16; omega
    have cost := hw.2.2 c light (.inl h4) h18
    have prior := below c ce c9 (lt_of_le_of_lt cost (lt_of_lt_of_le (by omega : c<b) rank))
    have cpaid := TriplingInitialInterval38.initial_interval hp hw below ce
      ((by omega : 38*c<b).trans_le rank)
    rw [nc]
    exact (signedTwo P hp c ce).trans (prior.symm.trans cpaid)
  have shape : 3^(h+7)*u=1+2^17*v := by rwa [show h+7=d+3 by omega]
  have upper := (TriplingOriginalBudgetIntervalRoute.donor_label hp hu hv shape).symm.trans paid
  have lower : P u ↔ P 1 := by
    apply TriplingInitialInterval38.initial_interval hp hw below hu
    apply lt_of_lt_of_le _ rank
    rw [base]
    exact Nat.mul_lt_mul_of_pos_right (lt_of_lt_of_le (by decide : 38<2^10)
      (Nat.pow_le_pow_right (by decide) hd)) hu
  rw [base] at below ⊢
  exact (stripHalvings hp d u).trans (lower.trans (upper.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by decide : 2≤17) (Or.inr rfl) physical).symm))

#print axioms triplingClockSeventeenEntirePhaseThreeAtDepthsTenThroughFortyFive
end CollatzConjecture.TriplingClockSeventeenPhaseThree
