import Collatz.Ledger.TriplingLowSecondaryShortClosure
import Collatz.Community.Ledger.TriplingJointClock26Width150

set_option maxRecDepth 12000
namespace CollatzConjecture.TriplingWidthOnePhaseOneEight

open Function TriplingAffineRoute
set_option maxHeartbeats 1400000

/-- Independent replay of the entire affine word by the public light-gate checker. -/
theorem certificate : checkLightRoute 383384859 2754990144 27
    [2,0,0,0,0,3,0,0,3,3,0,0,3,3,0,0,0,3,3,0,3,5,1,2,1,1,1,2,1,2,0,0,3,0,4,
     2,1,2,2,1,1,1,2,2,1,2,2,1,1,2,1,2,1,1,1,1,3,3] = true := by decide

private def trace : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, x, s => (x,s)
  | h+1, x, s => if x%2=0 then trace h (x/2) s else trace h ((3*x+1)/2) (3*s)

private theorem trace_eq (h x s : ℕ) :
    trace h x s = (shortcutStep^[h] x,shortcutSlope h x*s) := by
  induction h generalizing x s with
  | zero => simp [trace,shortcutSlope]
  | succ h ih => by_cases he : x%2=0 <;>
      simp [trace,ih,iterate_succ_apply,shortcutSlope,shortcutStep,
        Nat.even_iff,he,Nat.mul_assoc,Nat.mul_left_comm]

private theorem replay (a s h k : ℕ) (div : 2^h ∣ s) :
    shortcutStep^[h] (a+s*k) =
      shortcutStep^[h] a + (shortcutSlope h a*(s/2^h))*k := by
  rw [show a+s*k=a+2^h*((s/2^h)*k) by rw [←Nat.mul_assoc,Nat.mul_div_cancel' div],
      shortcutIterate_add_pow,Nat.mul_assoc]

private theorem join {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    (a s h b t l k : ℕ)
    (row : s%2^h=0 ∧ t%2^l=0 ∧ trace h a (s/2^h) = trace l b (t/2^l)) :
    P (a+s*k) ↔ P (b+t*k) := by
  have lab (x m : ℕ) : P x ↔ P (shortcutStep^[m] x) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [iterate_succ_apply']; exact ih.trans (hp _)
  obtain ⟨hu,hv,e⟩ := row
  simp only [trace_eq,Prod.mk.injEq] at e
  have meet : shortcutStep^[h] (a+s*k) = shortcutStep^[l] (b+t*k) := by
    rw [replay _ _ _ _ (Nat.dvd_of_mod_eq_zero hu),
        replay _ _ _ _ (Nat.dvd_of_mod_eq_zero hv),e.1,e.2]
  exact (lab _ h).trans (meet ▸ (lab _ l).symm)

set_option maxHeartbeats 1000000 in
/-- The full final residue k = 73955 + 3^12 j uses two strictly cheaper
    light comparisons at the original parent rank. -/
theorem donor_join (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (10905169330+78364164096*j)) :
    P (383384859+2754990144*j) ↔ P (215653983+1549681956*j) := by
  have gate (a s : ℕ) (light' : light (a,s)=true) (pos : 0<a+s*j)
      (adm : (a+s*j)%9=1) (cost : a+s*j<10905169330+78364164096*j) :
      P (a+s*j) ↔ P (9*(a+s*j)-1) := by
    have le : W (a+s*j) ≤ a+s*j := light_sound hw light' j
    exact below _ pos adm (le.trans_lt (cost.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  have g₁ := gate 10212065290 73383542784 (by decide) (by omega) (by omega) (by omega)
  have g₂ := gate 5744286730 41278242816 (by decide) (by omega) (by omega) (by omega)
  have first := join hp 383384859 2754990144 1 91908587609 660451885056 20 j (by decide)
  have middle := join hp 10212065290 73383542784 8 5744286730 41278242816 4 j (by decide)
  have last := join hp 51698580569 371504185344 21 215653983 1549681956 2 j (by decide)
  rw [show 9*(10212065290+73383542784*j)-1=91908587609+660451885056*j by omega] at g₁
  rw [show 9*(5744286730+41278242816*j)-1=51698580569+371504185344*j by omega] at g₂
  exact first.trans (g₁.symm.trans (middle.trans (g₂.trans last)))

/-- The other ternary exceptional ray is joined by a single strictly cheaper
    light gate, so neither exceptional ray needs a funded initial interval. -/
theorem negative_donor_join (P : ℕ → Prop) (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (j : ℕ)
    (below : TriplingAgreementBelowWith W P (31797177778+78364164096*j)) :
    P (1117869531+2754990144*j) ↔ P (628801611+1549681956*j) := by
  let c := 14132079010+34828517376*j
  have price : W c ≤ c := light_sound hw (c:=(14132079010,34828517376)) (by decide) j
  have g := below c (by dsimp [c]; omega) (by dsimp [c]; omega) (price.trans_lt
    ((show c < 31797177778+78364164096*j by dsimp [c]; omega).trans_le
      ((extendedTriplingWeight_ge _).trans (hw.1 _))))
  have left := join hp 1117869531 2754990144 4 14132079010 34828517376 14 j (by decide)
  have right := join hp 127188711089 313456656384 15 628801611 1549681956 1 j (by decide)
  rw [show 9*c-1=127188711089+313456656384*j by dsimp [c]; omega] at g
  exact left.trans (g.trans right)

private theorem light_two {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {c : ℕ}
    (h2 : c%4=2) (h1 : c%4782969≠1) (hm : c%4782969≠4782952) : W c ≤ c := by
  apply hw.2.2 _ _ (Or.inl (by omega)) (by omega)
  simp only [extendedTriplingWeight]
  split_ifs <;> omega


/-- At each admitted depth-one, phase-one parent of exact secondary width eight,
the two labels in its width-one replay agree at the original rank. -/
theorem labels {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (k : ℕ)
    (below : TriplingAgreementBelowWith W P (60850+147456*k)) :
    P (1+2*(1805+4374*k)) ↔ P (1805+4374*k) := by
  let c := 7606+18432*k
  have lower := join hp 1203 2916 1 1805 4374 0 k (by decide)
  have upper := join hp 2139 5184 4 3611 8748 0 k (by decide)
  rw [show 1+2*(1805+4374*k)=3611+8748*k by omega]
  by_cases h1 : c%4782969=1
  · let j := k/531441
    have eq : k=73955+531441*j := by dsimp [c,j] at *; omega
    have eB : 60850+147456*k=10905169330+78364164096*j := by omega
    have hu : 2139+5184*k=383384859+2754990144*j := by omega
    have hl : 1203+2916*k=215653983+1549681956*j := by omega
    rw [eB] at below
    rw [hu] at upper
    rw [hl] at lower
    exact upper.symm.trans ((donor_join P hp hw j below).trans lower)
  · by_cases hm : c%4782969=4782952
    · let j := k/531441
      have eq : k=215638+531441*j := by dsimp [c,j] at *; omega
      have eB : 60850+147456*k=31797177778+78364164096*j := by omega
      have hu : 2139+5184*k=1117869531+2754990144*j := by omega
      have hl : 1203+2916*k=628801611+1549681956*j := by omega
      rw [eB] at below
      rw [hu] at upper
      rw [hl] at lower
      exact upper.symm.trans ((negative_donor_join P hp hw j below).trans lower)
    · have price := light_two hw (c:=c) (by dsimp [c];omega) h1 hm
      have rank := (extendedTriplingWeight_ge (60850+147456*k)).trans (hw.1 _)
      have gate := below c (by dsimp [c];omega) (by dsimp [c];omega) (price.trans_lt
        (lt_of_lt_of_le (by dsimp [c];omega : c<60850+147456*k) rank))
      have lc := join hp 7606 18432 9 3611 8748 0 k (by decide)
      have uc := join hp 68453 165888 10 1805 4374 0 k (by decide)
      rw [show 68453+165888*k=9*c-1 by dsimp [c];omega] at uc
      exact lc.symm.trans (gate.trans uc)

private theorem param (u v w z : ℕ) (hz : w=z+z+1) (hb : (2*u)%9=1)
    (shape : 81*u=1+8*v) (width : 3*v+1=512*w) :
    w=1805+4374*(z/2187) ∧ 2*u=60850+147456*(z/2187) := by
  have urem : u%9=5 := by
    have hu := Nat.mod_lt u (by decide : 0<9)
    have h : (2*(u%9))%9=1 := by rwa [Nat.mul_mod_mod]
    clear hb width shape hz
    omega
  have qu := Nat.mod_add_div u 9
  rw [urem] at qu
  have eq : z+2187*(221*z+78)=902+2187*(59*(u/9)) := by
    linarith only [shape,width,hz,qu]
  have zr := congrArg (fun m : ℕ => m%2187) eq
  simp only [Nat.add_mul_mod_self_left] at zr
  change z%2187=902 at zr
  have qz := Nat.mod_add_div z 2187
  rw [zr] at qz
  constructor <;> linarith only [qz,shape,width,hz]

theorem agreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {u v w : ℕ}
    (hv : Odd v) (hw' : Odd w) (hb : (2*u)%9=1)
    (shape : 81*u=1+8*v) (width : 3*v+1=512*w)
    (below : TriplingAgreementBelowWith W P (2*u)) :
    P (2*u) ↔ P (9*(2*u)-1) := by
  obtain ⟨z,hz⟩ := hw'
  let k := z/2187
  have hz' : w=z+z+1 := by simpa only [two_mul] using hz
  have data := param u v w z hz' hb shape width
  rw [data.2] at below
  have h : P (1+2*w) ↔ P w := by
    rw [data.1]
    exact labels hp hw k below
  exact (triplingAgreement_iff_lowClockSecondaryWidthOne hp (d:=1) (δ:=1) (g:=3) (s:=8)
    (by decide) (by decide) (by decide) (by decide) hv shape width (by decide) (by decide)).mpr h

#print axioms agreement
end CollatzConjecture.TriplingWidthOnePhaseOneEight
