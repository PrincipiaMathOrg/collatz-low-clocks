import Collatz.Community.Ledger.TriplingDepthOneClockFour

/-! Two partial returns on the physical parent 3862 + 9216*k. -/
namespace CollatzConjecture.Deep3862PartialReturns
open Function
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

section Crest
variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))

include hp
private theorem half (n : ℕ) : P (2*n) ↔ P n := by
  simpa [shortcutStep,Nat.even_iff] using hp (2*n)

private theorem odd (n : ℕ) : P (2*n+1) ↔ P (3*n+2) := by
  have e : ¬ Even (2*n+1) := by simp
  simpa [shortcutStep,e,show (3*(2*n+1)+1)/2=3*n+2 by omega] using hp (2*n+1)

private theorem runOdd (r v : ℕ) (pos : 0<v) : P (2^r*v-1) ↔ P (3^r*v-1) := by
  induction r generalizing v with
  | zero => rfl
  | succ r ih =>
    have h : 0<2^r*v := Nat.mul_pos (by positivity) pos
    have a := odd hp (2^r*v-1)
    have b := ih (3*v) (by omega)
    rw [show 2^(r+1)*v=2*(2^r*v) by rw [pow_succ]; ring,
        show 3^(r+1)*v=3^r*(3*v) by rw [pow_succ]; ring]
    rw [show 2^r*(3*v)=3*(2^r*v) by ring] at b
    exact (by convert a using 2 <;> omega : P (2*(2^r*v)-1) ↔ P (3*(2^r*v)-1)).trans b

private theorem crest (k r v x : ℕ) (hv : 0<v) (hx : 34+81*k=2^r*v)
    (hc : 3^(r+3)*v=2*x+1) :
    (P (611+1458*k) ↔ P x) ∧ (P (1223+2916*k) ↔ P (3*x+1)) := by
  have l := runOdd hp (r+1) (9*v) (by omega)
  have u := runOdd hp (r+2) (9*v) (by omega)
  simp only [pow_add] at l u hc
  ring_nf at hx hc l u
  constructor
  · convert l.trans (by convert half hp x using 2; omega) using 2; omega
  · convert u.trans (by convert half hp (3*x+1) using 2; omega) using 2; omega


end Crest

private theorem affine (a c h j : ℕ) :
    shortcutStep^[h] (a+2^h*c*j) =
      shortcutStep^[h] a + shortcutSlope h a*c*j := by
  rw [Nat.mul_assoc, shortcutIterate_add_pow, Nat.mul_assoc]

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h n : ℕ) :
    P n ↔ P (shortcutStep^[h] n) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- An ordinary 20-step visitor pays the upper arm at every binary depth. -/
theorem deep3862Ternary11720UpperPaid {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (k : ℕ) (row : k%19683=11720)
    (below : TriplingAgreementBelowWith W P (3862+9216*k)) : P (1223+2916*k) ↔ P 1 := by
  let j := k/19683
  have hk : k=11720+19683*j := by dsimp [j]; omega
  let y := 2497535+4194304*j
  have meet : shortcutStep^[20] y=1223+2916*k := by
    have a := affine 2497535 4 20 j
    have b : shortcutStep^[20] 2497535=34176743 ∧ shortcutSlope 20 2497535=3^15 := by decide
    rw [b.1,b.2] at a
    change shortcutStep^[20] y=34176743+57395628*j at a
    rw [a]; omega
  have pay := TriplingInitialInterval38.initial_interval hp hw below (n:=y)
    (by dsimp [y]; omega) ((show 38*y<3862+9216*k by dsimp [y]; omega).trans_le
      ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  exact meet ▸ (label hp 20 y).symm.trans pay


private theorem postcrestMerge {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k r v t : ℕ)
    (hv : 0<v) (hx : 34+81*k=2^r*v) (hc : 3^(r+3)*v=8*t+5)
    (row : t%64=29) : P (1223+2916*k) ↔ P (611+1458*k) := by
  let j := t/64
  have ht : t=29+64*j := by dsimp [j]; omega
  obtain ⟨l,u⟩ := crest hp k r v (4*t+2) hv hx (by omega)
  have lo := half hp (2*t+1)
  have hi := odd hp (6*t+3)
  have a := affine 59 1 7 j
  have b := affine 533 9 7 j
  have ha : shortcutStep^[7] 59=38 ∧ shortcutSlope 7 59=81 := by decide
  have hb : shortcutStep^[7] 533=38 ∧ shortcutSlope 7 533=9 := by decide
  rw [ha.1,ha.2] at a
  rw [hb.1,hb.2] at b
  have meet : shortcutStep^[7] (18*t+11)=shortcutStep^[7] (2*t+1) := by
    rw [show 18*t+11=533+2^7*9*j by omega,show 2*t+1=59+2^7*1*j by omega,b,a]
  have left := label hp 7 (18*t+11)
  rw [meet] at left
  have mid := left.trans (label hp 7 (2*t+1)).symm
  rw [show 3*(4*t+2)+1=2*(6*t+3)+1 by omega] at u
  rw [show 3*(6*t+3)+2=18*t+11 by omega] at hi
  rw [show 4*t+2=2*(2*t+1) by omega] at l
  exact u.trans (hi.trans (mid.trans (lo.symm.trans l.symm)))

private theorem toParent {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k : ℕ) (labels : P (1223+2916*k) ↔ P (611+1458*k)) :
    P (3862+9216*k) ↔ P (9*(3862+9216*k)-1) := by
  have hv : Odd (6517+15552*k) := ⟨3258+7776*k,by omega⟩
  have h := (triplingAgreement_iff_lowClockSecondaryWidthOne hp
    (d:=1) (δ:=0) (g:=3) (s:=4) (u:=1931+4608*k) (v:=6517+15552*k) (w:=611+1458*k)
    (by decide) (by decide) (by decide) (by decide) hv (by omega) (by omega)
    (by decide) (by decide)).mpr
  rw [show 1223+2916*k=1+2*(611+1458*k) by omega] at labels
  simpa only [show 2^1*(1931+4608*k)=3862+9216*k by omega] using h labels


private theorem ternaryLightGate {P : ℕ → Prop} {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {B a s : ℕ} (below : TriplingAgreementBelowWith W P B) (j : ℕ)
    (hl : TriplingAffineRoute.light (a,s)=true) (hm : (a+s*j)%9=1) (hb : a+s*j<B) :
    P (a+s*j) ↔ P (9*(a+s*j)-1) :=
  below _ (by omega) hm ((TriplingAffineRoute.light_sound hw hl j).trans_lt
    (hb.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))

/-- The three shallow cofactor routes specialize to the same two gates on this ternary row. -/
private theorem ternaryLowerTwo {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (k : ℕ)
    (row : k%19683=11720) (hk : k%4=2) (below : TriplingAgreementBelowWith W P (3862+9216*k)) :
    P (611+1458*k) ↔ P 1 := by
  let j := k/78732
  have kr : k=51086+78732*j := by dsimp [j]; omega
  by_cases hdeep : 32 ∣ 34+81*k
  · exact TriplingDepthOneClockFour.lower_deep hp hw k hdeep below
  have gateLift (a : ℕ) (ha : j%8=a)
      (hl : TriplingAffineRoute.light (33103999+51018336*a,408146688)=true) :
      P (33103999+51018336*j) ↔ P (9*(33103999+51018336*j)-1) := by
    have eq : 33103999+51018336*j=(33103999+51018336*a)+408146688*(j/8) := by omega
    rw [eq]
    exact ternaryLightGate hw below (j/8) hl (by omega) (by omega)
  have g : P (33103999+51018336*j) ↔ P (9*(33103999+51018336*j)-1) := by
    have hj : j%8<8 := Nat.mod_lt _ (by decide)
    generalize he : j%8=a at hj
    interval_cases a <;> first | exact gateLift _ he (by decide) | omega
  have f := ternaryLightGate hw below (a:=52312492) (s:=80621568) j (by decide) (by omega) (by omega)
  have l := label hp 2 (33103999+51018336*j)
  have m := label hp 7 (470812427+725594112*j)
  have e := label hp 7 (52312492+80621568*j)
  have la := affine 33103999 12754584 2 j
  rw [show shortcutStep^[2] 33103999=74483999 by decide,
      show shortcutSlope 2 33103999=9 by decide] at la
  change shortcutStep^[2] (33103999+51018336*j)=74483999+114791256*j at la
  rw [la] at l
  have ma := affine 470812427 5668704 7 j
  rw [show shortcutStep^[7] 470812427=297935990 by decide,
      show shortcutSlope 7 470812427=81 by decide] at ma
  change shortcutStep^[7] (470812427+725594112*j)=297935990+459165024*j at ma
  rw [ma] at m
  have ea := affine 52312492 629856 7 j
  rw [show shortcutStep^[7] 52312492=11034667 by decide,
      show shortcutSlope 7 52312492=27 by decide] at ea
  change shortcutStep^[7] (52312492+80621568*j)=11034667+17006112*j at ea
  rw [ea] at e
  rw [show 9*(33103999+51018336*j)-1=297935990+459165024*j by omega] at g
  rw [show 9*(52312492+80621568*j)-1=470812427+725594112*j by omega] at f
  rw [show 611+1458*k=74483999+114791256*j by omega]
  have pay := TriplingInitialInterval38.initial_interval hp hw below (n:=11034667+17006112*j)
    (by omega) ((show 38*(11034667+17006112*j)<3862+9216*k by omega).trans_le
      ((extendedTriplingWeight_ge _).trans (hw.1 _)))
  exact l.symm.trans (g.trans (m.symm.trans (f.symm.trans (e.trans pay))))

/-- The physical parent agrees at every binary depth on the ternary visitor row. -/
theorem deep3862Ternary11720ParentAgreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (k : ℕ)
    (row : k%19683=11720) (below : TriplingAgreementBelowWith W P (3862+9216*k)) :
    P (3862+9216*k) ↔ P (9*(3862+9216*k)-1) := by
  by_cases hk : k%4=2
  · exact toParent hp k ((deep3862Ternary11720UpperPaid hp hw k row below).trans
      (ternaryLowerTwo hp hw k row hk below).symm)
  · exact TriplingDepthOneClockFour.agreement hp hw k (Or.inl hk) below

/-- The seven-step merger inherits the already funded lower label at the original rank. -/
theorem deep3862Postcrest29UpperPaid {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (k r v t : ℕ)
    (hv : 0<v) (hx : 34+81*k=2^r*v) (hc : 3^(r+3)*v=8*t+5) (row : t%64=29)
    (deep : 32 ∣ 34+81*k) (below : TriplingAgreementBelowWith W P (3862+9216*k)) :
    P (1223+2916*k) ↔ P 1 :=
  (postcrestMerge hp k r v t hv hx hc row).trans (TriplingDepthOneClockFour.lower_deep hp hw k deep below)

/-- The physical parent comparison follows from ordinary mergers alone. -/
theorem deep3862Postcrest29ParentAgreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (k r v t : ℕ) (hv : 0<v) (hx : 34+81*k=2^r*v)
    (hc : 3^(r+3)*v=8*t+5) (row : t%64=29) :
    P (3862+9216*k) ↔ P (9*(3862+9216*k)-1) :=
  toParent hp k (postcrestMerge hp k r v t hv hx hc row)

#print axioms deep3862Ternary11720UpperPaid
#print axioms deep3862Ternary11720ParentAgreement
#print axioms deep3862Postcrest29UpperPaid
#print axioms deep3862Postcrest29ParentAgreement
end CollatzConjecture.Deep3862PartialReturns
