import Collatz.Community.Ledger.TriplingLowerFirstShortCofactor

namespace CollatzConjecture.TriplingLowerFirstShortDepth
open TriplingAffineRoute
open private link buy terminal from Collatz.Community.Ledger.TriplingLowerFirstShortCofactor

/-- Eight dividing c suffices for the two signed upper arms to meet after seven
and fifty-five shortcuts. Both comparison gates are below the original rank. -/
theorem paid_of_eight {P : ℕ→Prop} {W : ℕ→ℕ}
    (hp : ∀ x,P x↔P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {v k B c w : ℕ} (physical : v=935833603+1549681956*k)
    (parent : 2048*(2^40*v)=81*B+509) (shape : 512*c=3^31*v+35)
    (target : w+3=32*c) (deep : 8∣c)
    (below : TriplingAgreementBelowWith W P B) : P w↔P 1 := by
  obtain ⟨d,hd⟩:=deep
  have key : 1024*d=144509879980413233017769+239299329230617529590083*k := by
    linarith only [shape,physical,hd]
  have eqmod : 144509879980413233017769+239299329230617529590083*k ≡ 0 [MOD 1024] :=
    key ▸ Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  have km := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1024 239299329230617529590083=1)
    (Nat.ModEq.add_left_cancel' 144509879980413233017769
      (eqmod.trans (show (0:ℕ) ≡ 144509879980413233017769+239299329230617529590083*349 [MOD 1024] by decide)))
  change k%1024=349 at km
  let n:=k/1024
  have kr : k=349+1024*n := by dsimp only [n];rw [←km];exact (Nat.mod_add_div _ _).symm
  have lim : B=value (15061339201485806725920787,44115102527743250191613952) n := by
    unfold value;linarith only [parent,physical,kr]
  have wv : w=value (20914993945366482764989181,61260628283038087575061248) n := by
    unfold value;linarith only [target,shape,physical,kr]
  rw [lim] at below
  have prior := terminal hp hw _ (313777900030954306790015,919064635994651045658624) (by decide) n below
  have a := buy hw _ (3485832324227747127498196,10210104713839681262510208) (by decide) n below
  have dgate := buy hw _ (14296505570160355603120123,41874882477506288267821056) (by decide) n below
  have funded := link hp (3485832324227747127498196,10210104713839681262510208)
    (313777900030954306790015,919064635994651045658624) 0 52 (by decide +kernel) n
  have upper := link hp (31372490918049724147483763,91890942424557131362591872)
    (128668550131443200428081106,376873942297556594410389504) 7 55 (by decide +kernel) n
  have low := link hp (20914993945366482764989181,61260628283038087575061248)
    (14296505570160355603120123,41874882477506288267821056) 0 47 (by decide +kernel) n
  rw [wv]
  exact low.trans (dgate.trans (upper.symm.trans (a.symm.trans (funded.trans prior))))

end CollatzConjecture.TriplingLowerFirstShortDepth
#print axioms CollatzConjecture.TriplingLowerFirstShortDepth.paid_of_eight
