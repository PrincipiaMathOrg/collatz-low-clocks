import Collatz.Community.Ledger.ClockTwo4510NestedExit

namespace CollatzConjecture.ClockTwo4510ThirdClockNeighbor
open Function
set_option maxHeartbeats 700000

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h x : ℕ) :
    P x ↔ P (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem reject {n m k a : ℕ} (dv : k ∣ m) (bad : n%k≠a%k) : n%m≠a := by
  intro eq
  exact bad ((Nat.mod_mod_of_dvd n dv).symm.trans (congrArg (fun x => x%k) eq))

private theorem light {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {n : ℕ} (d : n%8=6) (a : n%81≠1) (b : n%81≠64) : W n ≤ n := by
  have ext : extendedTriplingWeight n=n := by
    unfold extendedTriplingWeight
    rw [ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%8192≠2031),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%16≠1),
        ite_eq_right (reject (k:=81) (by decide) a : n%4782969≠1),
        ite_eq_right (reject (k:=81) (by decide) b : n%4782969≠4782952),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%1099511627776≠1099511627759),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%1099511627776≠1099511627768),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%1099511627776≠1099511627775),
        ite_eq_right (reject (k:=8) (by decide) (by rw [d]; decide) : n%1099511627776≠0),one_mul]
  exact hw.2.2 n ext (Or.inl (by omega)) (by omega)


/-- The third valuation gives an actual variable-clock visit to its odd part. -/
theorem thirdClock (x h w : ℕ) (hh : 2 ≤ h) (shape : 9*x=1+2^h*w) :
    shortcutStep^[h] (3*x-1)=w := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hh
  rw [pow_add] at shape
  have eq1 : 9*x=1+4*(2^n*w) := by rw [shape]; ring
  have hx : x=1+4*(x/4) := by omega
  have seed : 3*x-1=2+2^2*(3*(x/4)) := by omega
  have first : shortcutStep^[2] (3*x-1)=2^n*w := by
    rw [seed,shortcutIterate_add_pow]
    have hx0 : shortcutStep^[2] 2=2 := by decide
    have hx1 : shortcutSlope 2 2=3 := by decide
    rw [hx0,hx1]
    omega
  rw [Nat.add_comm 2 n,iterate_add_apply,first,shortcutFork_halvings]

/-- Original-rank transfer to the physical parent indexed by w/9437184. -/
theorem nestedThirdClockReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (i k h u v w j : ℕ) (hu : Odd u) (hv : 0<v) (hh : 2≤h)
    (shape : 820736+839808*j=2^(3*i+2)*v)
    (inner : 3^(2*i+4)*v=1+2^(k+2)*u) (third : 9*(3^k*u)=1+2^h*w)
    (receiver : w%9437184=9222863)
    (fee : W (2*w)<W (18445726+18874368*j))
    (below : TriplingAgreementBelowWith W P (18445726+18874368*j)) :
    let B := 18445726+18874368*j
    let y := 9632+19683*(2001+2048*j)
    2*w=18445726+18874368*(w/9437184) ∧
    (P w ↔ P 1) ∧ (P B ↔ P (9*B-1)) ∧ (P y ↔ P (y+6)) := by
  dsimp only
  have row : 2*w=18445726+18874368*(w/9437184) := by
    have hm := Nat.mod_add_div w 9437184
    omega
  have cheap := fee
  rw [row] at cheap
  have low : TriplingAgreementBelowWith W P (18445726+18874368*(w/9437184)) :=
    fun n pos adm lt => below n pos adm (lt.trans cheap)
  have up := (ClockTwo4510LastExit.lowLadderPaidLower hp hw (w/9437184) low).2.2.1
  have gate := below (18445726+18874368*(w/9437184)) (by omega) (by omega) cheap
  have pc := gate.trans up
  rw [←row] at pc
  have half := label hp 1 (2*w)
  rw [show shortcutStep^[1] (2*w)=w from shortcutFork_halvings 1 w] at half
  have pw : P w ↔ P 1 := half.symm.trans pc
  have endpt := label hp h (3*(3^k*u)-1)
  rw [thirdClock _ _ _ hh third] at endpt
  have cost : 4510+9216*(2001+2048*j)=18445726+18874368*j := by omega
  have base := ClockTwo4510NestedExit.lowLadderNestedOriginalComparison hp hw i k u v j hu hv
    shape inner (cost.symm ▸ below)
  dsimp only at base
  have eqv := base.1.trans (endpt.trans pw).symm
  have orig := base.2.1.mpr eqv
  have y := base.2.2.1.mpr eqv
  rw [cost] at orig
  exact ⟨row,pw,orig,y⟩

/-- The original parent itself visits the new receiver's half. -/
theorem originalThirdClock (i k h u v w j : ℕ) (hu : 0<u) (hv : 0<v) (hh : 2≤h)
    (shape : 820736+839808*j=2^(3*i+2)*v)
    (inner : 3^(2*i+4)*v=1+2^(k+2)*u) (third : 9*(3^k*u)=1+2^h*w) :
    shortcutStep^[3*i+k+h+18] (18445726+18874368*j)=w := by
  have root : shortcutStep^[14] (18445726+18874368*j)=81*(820736+839808*j)-10 := by
    have e := shortcutIterate_add_pow 14 18445726 (1152*j)
    have ep : shortcutStep^[14] 18445726=66479606 := by decide
    have grade : shortcutSlope 14 18445726=59049 := by decide
    rw [ep,grade] at e
    rw [show 2^14=16384 by decide,
      show 18445726+16384*(1152*j)=18445726+18874368*j by ring,
      show 66479606+59049*(1152*j)=81*(820736+839808*j)-10 by clear * -; omega] at e
    exact e
  have endpt := (ClockTwo4510NestedExit.lowLadderNestedClocks _ _ i k u v hu hv
    shape rfl inner).2
  rw [show 3*i+k+h+18=h+((k+4+3*i)+14) by omega,iterate_add_apply,iterate_add_apply,
    root,endpt,thirdClock _ _ _ hh third]

private theorem clock_table : ∀ e : Fin 54, e.val%6=4 → e.val≠22 → e.val≠28 →
    ∀ z : Fin 81, (1+2^e.val*z.val)%81=0 →
    z.val%9=5 ∧ (2*z.val)%81≠1 ∧ (2*z.val)%81≠64 := by decide

private theorem phase (h k u w : ℕ) (hk : 2≤k) (ha : h%6=4)
    (hb : h%54≠22) (hc : h%54≠28) (third : 9*(3^k*u)=1+2^h*w)
    (binary : w%1048576=834255) :
    w%9437184=9222863 ∧ (2*w)%81≠1 ∧ (2*w)%81≠64 := by
  have powPeriod (n : ℕ) : 2^(54*n)%81=1 := by
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.mul_succ,pow_add,Nat.mul_mod,ih]
      decide
  have hp : 2^h %81=2^(h%54)%81 := by
    conv_lhs => rw [←Nat.mod_add_div h 54,pow_add,Nat.mul_mod,powPeriod]
    simp
  have div : 81 ∣ 9*(3^k*u) := by
    obtain ⟨t,ht⟩ := Nat.pow_dvd_pow 3 hk
    exact ⟨t*u,by rw [ht]; ring⟩
  have eq0 := (Nat.dvd_iff_mod_eq_zero.mp div)
  rw [third,Nat.add_mod,Nat.mul_mod,hp] at eq0
  have small : (1+2^(h%54)*(w%81))%81=0 := by
    simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using eq0
  have e6 : (h%54)%6=4 := (Nat.mod_mod_of_dvd h (by decide : 6∣54)).trans ha
  obtain ⟨h9,b,c⟩ := clock_table ⟨_,Nat.mod_lt h (by decide)⟩ e6 hb hc
    ⟨_,Nat.mod_lt w (by decide)⟩ small
  change (w%81)%9=5 at h9
  rw [Nat.mod_mod_of_dvd w (by decide : 9∣81)] at h9
  change (2*(w%81))%81≠1 at b
  change (2*(w%81))%81≠64 at c
  have dbl : (2*w)%81=(2*(w%81))%81 := by
    conv_lhs => rw [Nat.mul_mod]
  have full : w%9437184=9222863 := by
    have rep := Nat.mod_add_div w 1048576
    rw [binary] at rep
    have div9 : (w/1048576)%9=8 := by
      rw [←rep,Nat.add_mod,Nat.mul_mod] at h9
      norm_num at h9
      omega
    omega
  exact ⟨full,dbl ▸ b,dbl ▸ c⟩

/-- Seven third-clock phases are automatically clear of the two possible
ternary surcharges. The only free size test is at the original parent. -/
theorem nestedThirdClockLightReturn {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (i k h u v w j : ℕ) (hu : Odd u) (hv : 0<v) (hk : 2≤k)
    (shape : 820736+839808*j=2^(3*i+2)*v)
    (inner : 3^(2*i+4)*v=1+2^(k+2)*u) (third : 9*(3^k*u)=1+2^h*w)
    (ha : h%6=4) (hb : h%54≠22) (hc : h%54≠28)
    (binary : w%1048576=834255) (price : 2*w<18445726+18874368*j)
    (below : TriplingAgreementBelowWith W P (18445726+18874368*j)) :
    let B := 18445726+18874368*j
    let y := 9632+19683*(2001+2048*j)
    w/9437184<j ∧ 2*w=18445726+18874368*(w/9437184) ∧
    W (2*w)<W B ∧ (P w ↔ P 1) ∧ (P B ↔ P (9*B-1)) ∧ (P y ↔ P (y+6)) := by
  dsimp only
  obtain ⟨r,b,c⟩ := phase h k u w hk ha hb hc third binary
  have d : (2*w)%8=6 := by omega
  have fee := (light hw d b c).trans_lt (price.trans_le
    ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  have got := nestedThirdClockReturn hp hw i k h u v w j hu hv (by omega) shape inner third
    r fee below
  dsimp only at got
  obtain ⟨row,paid,outer,gap⟩ := got
  exact ⟨by omega,row,fee,paid,outer,gap⟩

end CollatzConjecture.ClockTwo4510ThirdClockNeighbor
#print axioms CollatzConjecture.ClockTwo4510ThirdClockNeighbor.nestedThirdClockReturn

#print axioms CollatzConjecture.ClockTwo4510ThirdClockNeighbor.originalThirdClock
#print axioms CollatzConjecture.ClockTwo4510ThirdClockNeighbor.nestedThirdClockLightReturn
