import Collatz.Community.Ledger.TriplingClockFourCofactors

namespace CollatzConjecture
open Function TriplingClockFourCofactors
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

private theorem row6Move {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (a h c b s n : ℕ) (data : shortcutStep^[h] a=b ∧ shortcutSlope h a*c=s) :
    P (a+2^h*c*n) ↔ P (b+s*n) := by
  have lab (i x : ℕ) : P x ↔ P (shortcutStep^[i] x) := by
    induction i generalizing x with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply']; exact (ih x).trans (hp _)
  have l := lab h (a+2^h*(c*n))
  rw [shortcutIterate_add_pow,data.1,←Nat.mul_assoc (shortcutSlope h a) c n,data.2] at l
  simpa only [Nat.mul_assoc] using l

private theorem row6Regular {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (n : ℕ)
    (hm : (62299+73728*n)%4782969≠4782952)
    (ht : (31150+36864*n)%4782969≠4782952)
    (below : TriplingAgreementBelowWith W P (280342+331776*n)) :
    P (88703+104976*n) ↔ P 1 := by
  have floorW (b : ℕ) : b≤W b := (extendedTriplingWeight_ge b).trans (hw.1 b)
  have charged (e : (280342+331776*n)%4782969=1) :
      1048576*(280342+331776*n)≤W (280342+331776*n) := by
    apply le_trans _ (hw.1 _)
    simp only [extendedTriplingWeight]
    split_ifs <;> omega
  have p1 : W (210259+248832*n)≤210259+248832*n := TriplingAffineRoute.light_sound hw (by decide : TriplingAffineRoute.light (210259,248832)=true) n
  have g1 : P (210259+248832*n) ↔ P (1892330+2239488*n) := by
    rw [show 1892330+2239488*n=9*(210259+248832*n)-1 by omega]
    apply below _ (by omega) (by omega)
    exact p1.trans_lt ((show (210259+248832*n)<(280342+331776*n) by omega).trans_le (floorW _))
  have g2 : P (62299+73728*n) ↔ P (560690+663552*n) := by
    rw [show 560690+663552*n=9*(62299+73728*n)-1 by omega]
    apply below _ (by omega) (by omega)
    by_cases e : (62299+73728*n)%4782969=1
    · exact (hw.2.1 _).trans_lt ((show 1048576*(62299+73728*n)<1048576*(280342+331776*n) by omega).trans_le (charged (by omega)))
    · have light : W (62299+73728*n) ≤ (62299+73728*n) := by
        apply hw.2.2 _ _ (Or.inl (by omega)) (by omega)
        simp only [extendedTriplingWeight]
        split_ifs <;> omega
      exact light.trans_lt ((show (62299+73728*n)<(280342+331776*n) by omega).trans_le (floorW _))
  have g3 : P (31150+36864*n) ↔ P (280349+331776*n) := by
    rw [show 280349+331776*n=9*(31150+36864*n)-1 by omega]
    apply below _ (by omega) (by omega)
    by_cases e : (31150+36864*n)%4782969=1
    · exact (hw.2.1 _).trans_lt ((show 1048576*(31150+36864*n)<1048576*(280342+331776*n) by omega).trans_le (charged (by omega)))
    · have light : W (31150+36864*n) ≤ (31150+36864*n) := by
        apply hw.2.2 _ _ (Or.inl (by omega)) (by omega)
        simp only [extendedTriplingWeight]
        split_ifs <;> omega
      exact light.trans_lt ((show (31150+36864*n)<(280342+331776*n) by omega).trans_le (floorW _))
  have l0 := row6Move hp 1892330 6 34992 88703 104976 n (by decide)
  have l1 := row6Move hp 560690 3 82944 210259 248832 n (by decide)
  have l2 := row6Move hp 62299 4 4608 105131 124416 n (by decide)
  have l3 := row6Move hp 280349 3 41472 105131 124416 n (by decide)
  have l4 := row6Move hp 31150 7 288 6571 7776 n (by decide)
  have paid := TriplingInitialInterval38.initial_interval hp hw below (n:=6571+7776*n) (by omega)
    ((show 38*(6571+7776*n)<280342+331776*n by omega).trans_le (floorW _))
  exact l0.symm.trans (g1.symm.trans (l1.symm.trans (g2.symm.trans
    (l2.trans (l3.symm.trans (g3.symm.trans (l4.trans paid)))))))

private theorem row6ThirdGateMinus17 {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (t : ℕ)
    (below : TriplingAgreementBelowWith W P (98792224534+176319369216*t)) :
    P (31258477295+55788550416*t) ↔ P 1 := by
  obtain ⟨y,pos,cap,path⟩ := relative_route_sound hp hw
    (parent:=(98792224534,176319369216)) (start:=(31258477295,55788550416)) (fee:=38)
    (w:=[0,0,0,0,3,0,5,0,3,0,3,0,0,3,0,5,0,3,0,3,0,0,3,3,5,1,1,2,1,1]) (by decide) t below
  exact path.trans (TriplingInitialInterval38.initial_interval hp hw below pos
    (cap.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _))))

/-- On k=30+36n only the second helper's minus-seventeen residue is omitted. -/
theorem deep3862ZeroTritThirtyMod36UpperExcept129486 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (n : ℕ) (keep : n%531441≠129486) (below : TriplingAgreementBelowWith W P (280342+331776*n)) :
    P (88703+104976*n) ↔ P 1 := by
  by_cases ht : (31150+36864*n)%4782969=4782952
  · have eqn : n=297767+531441*(n/531441) := by omega
    rw [show 88703+104976*n=31258477295+55788550416*(n/531441) by omega]
    apply row6ThirdGateMinus17 hp hw
    rwa [←show 280342+331776*n=98792224534+176319369216*(n/531441) by omega]
  exact row6Regular hp hw n (by omega) ht below

theorem deep3862ZeroTritThirtyMod36ParentExcept129486 {P : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (k : ℕ) (row : k%36=30) (keep : (k/36)%531441≠129486)
    (below : TriplingAgreementBelowWith W P (3862+9216*k)) :
    P (3862+9216*k) ↔ P (9*(3862+9216*k)-1) := by
  have eqn : k=30+36*(k/36) := by omega
  have u := deep3862ZeroTritThirtyMod36UpperExcept129486 hp hw (k/36) keep
    (by rwa [←show 3862+9216*k=280342+331776*(k/36) by omega])
  have low := lower_two hp hw k (by omega) below
  have hv : Odd (6517+15552*k) := ⟨3258+7776*k,by omega⟩
  have h := (triplingAgreement_iff_lowClockSecondaryWidthOne hp
    (d:=1) (δ:=0) (g:=3) (s:=4) (u:=1931+4608*k) (v:=6517+15552*k) (w:=611+1458*k)
    (by decide) (by decide) (by decide) (by decide) hv (by omega) (by omega) (by decide) (by decide)).mpr
  rw [show 88703+104976*(k/36)=1+2*(611+1458*k) by omega] at u
  simpa only [show 2^1*(1931+4608*k)=3862+9216*k by omega] using h (u.trans low.symm)

#print axioms deep3862ZeroTritThirtyMod36UpperExcept129486
#print axioms deep3862ZeroTritThirtyMod36ParentExcept129486
end CollatzConjecture
