import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Community.Ledger.TriplingTiedDeepBridge

namespace CollatzConjecture.TriplingLowerFirstEvenFour
open Function

private abbrev a (r : ℕ) := 5104+11664*r
private abbrev b (r : ℕ) := 129043+294912*r
private abbrev g (r : ℕ) := 64522+147456*r
private abbrev h (r : ℕ) := 61246+139968*r

private theorem label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {x y n : ℕ} (eqn : shortcutStep^[n] x=y) : P x ↔ P y := by
  subst y
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply]; exact (hp x).trans ih

private theorem from_g (r : ℕ) : shortcutStep^[14] (g r)=2872+6561*r := by
  rw [show g r=64522+2^14*(9*r) by unfold g;ring, shortcutIterate_add_pow,
    show shortcutStep^[14] 64522=2872 by decide,show shortcutSlope 14 64522=729 by decide];ring

private theorem middle (r : ℕ) : shortcutStep^[12] (9*g r-1) = shortcutStep^[4] (9*h r-1) := by
  rw [show 9*g r-1=580697+2^12*(324*r) by unfold g;omega,
    show 9*h r-1=551213+2^4*(78732*r) by unfold h;omega,shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[12] 580697=310058 by decide, show shortcutSlope 12 580697=2187 by decide,
    show shortcutStep^[4] 551213=310058 by decide, show shortcutSlope 4 551213=9 by decide];ring

private theorem end_h (r : ℕ) : shortcutStep^[2] (h r)=9*a r-1 := by
  rw [show h r=61246+2^2*(34992*r) by unfold h;ring,shortcutIterate_add_pow,
    show shortcutStep^[2] 61246=45935 by decide,show shortcutSlope 2 61246=3 by decide]
  unfold a;omega

private theorem arms (r : ℕ) :
    shortcutStep^[11] (b r) = 9*a r-1 ∧ shortcutStep^[11] (9*b r-1) = a r := by
  constructor
  · rw [show b r=129043+2^11*(144*r) by unfold b;ring,shortcutIterate_add_pow,
      show shortcutStep^[11] 129043=45935 by decide,show shortcutSlope 11 129043=729 by decide]
    unfold a;omega
  · rw [show 9*b r-1=1161386+2^11*(1296*r) by unfold b;omega,shortcutIterate_add_pow,
      show shortcutStep^[11] 1161386=5104 by decide,show shortcutSlope 11 1161386=9 by decide]
    unfold a;ring

private theorem gweight {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (r : ℕ)
    (lo : g r%4782969≠1) (hi : g r%4782969≠4782952) : W (g r)≤g r := by
  apply hw.2.2
  · unfold extendedTriplingWeight; unfold g at *;split_ifs <;> omega
  · exact Or.inl (by unfold g;omega)
  · unfold g;omega

private theorem fee_of_not_minus {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (r : ℕ) (hi : g r%4782969≠4782952) :
    W (g r)<W (b r) := by
  have s₁ : g r < b r := by unfold g b;omega
  by_cases lo : g r%4782969=1
  · have bp : b r%4782969=1 := by clear * -lo; unfold b g at *;omega
    have cap : 1048576*b r≤extendedTriplingWeight (b r) := by
      clear * -bp
      unfold extendedTriplingWeight
      simp only [bp, ↓reduceIte]
      split_ifs <;> rfl
    exact (hw.2.1 _).trans_lt ((Nat.mul_lt_mul_of_pos_left s₁ (by decide : 0<1048576)).trans_le (cap.trans (hw.1 _)))
  · exact (gweight hw r lo hi).trans_lt (s₁.trans_le ((extendedTriplingWeight_ge _).trans (hw.1 _)))

private theorem complete_at {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    (r : ℕ) (below : TriplingAgreementBelowWith W P (b r))
    (paid : P (9*g r-1) ↔ P 1) : P (b r) ↔ P (9*b r-1) := by
  have rb := (extendedTriplingWeight_ge (b r)).trans (hw.1 _)
  have hwt : W (h r)≤h r := TriplingAffineRoute.light_sound hw (c:=(61246,139968)) (by decide) r
  have gh := below (h r) (by unfold h;omega) (by unfold h;omega)
    (hwt.trans_lt ((show h r < b r by unfold h b;omega).trans_le rb))
  have ml := (label hp (middle r)).trans (label hp (rfl : shortcutStep^[4] (9*h r-1)=_)).symm
  have pu : P (9*a r-1) ↔ P 1 := (label hp (end_h r)).symm.trans (gh.trans (ml.symm.trans paid))
  have acl : shortcutStep^[4] (a r)=319+729*r := by
    rw [show a r=0+2^4*(319+729*r) by unfold a;ring,shortcutIterate_add_pow,
      show shortcutStep^[4] 0=0 by decide,show shortcutSlope 4 0=1 by decide];ring
  have pl := (label hp acl).trans (TriplingInitialInterval38.initial_interval hp hw below
    (show 0<319+729*r by omega) ((show 38*(319+729*r)<b r by unfold b;omega).trans_le rb))
  obtain ⟨lo,hi⟩ := arms r
  exact (label hp lo).trans (pu.trans (pl.symm.trans (label hp hi).symm))

private theorem agreement_of_not_minus_seventeen {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    (s : ℕ) (deep : 16 ∣ 1+729*s)
    (hi : (10+9216*s)%4782969≠4782952)
    (below : TriplingAgreementBelowWith W P (19+18432*s)) : P (19+18432*s) ↔ P (9*(19+18432*s)-1) := by
  let r := s/16
  have rs : s=7+16*r := by dsimp [r];omega
  have bb : 19+18432*s=b r := by unfold b;omega
  have gg : 10+9216*s=g r := by unfold g;omega
  rw [gg] at hi
  rw [bb] at below ⊢
  have rb := (extendedTriplingWeight_ge (b r)).trans (hw.1 _)
  have fee := fee_of_not_minus hw r hi
  have comp := below (g r) (by unfold g;omega) (by unfold g;omega) fee
  have p := (label hp (from_g r)).trans (TriplingInitialInterval38.initial_interval hp hw below
    (show 0<2872+6561*r by omega) ((show 38*(2872+6561*r)<b r by unfold b;omega).trans_le rb))
  exact complete_at hp hw r below (comp.symm.trans p)

private theorem small_c_cost {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (r : ℕ) (ex : g r%4782969=4782952) (bin : ¬1099511627776 ∣ a r) :
    W (a r) ≤ a r := by
  have ch : a r%4782969≠1 := by
    intro hx
    let z := a r/4782969
    have ca : a r=1+4782969*z := by dsimp [z];omega
    have ge : g r=10+60466176*z := by clear * -ca; unfold a g at *;omega
    have gm : g r%81=10 := by rw [ge];omega
    have eqn := congrArg (·%81) ex
    rw [Nat.mod_mod_of_dvd _ (show 81 ∣ 4782969 by decide),gm] at eqn
    omega
  have ch₂ : a r%4782969≠4782952 := by
    intro hx
    have eqn := congrArg (·%81) hx
    rw [Nat.mod_mod_of_dvd _ (show 81 ∣ 4782969 by decide)] at eqn
    unfold a at eqn;omega
  have b₀ : a r%1099511627776≠0 := by omega
  clear ex bin
  apply hw.2.2
  · unfold extendedTriplingWeight
    simp only [ch,ch₂,b₀,↓reduceIte]
    unfold a at *; split_ifs <;> omega
  · exact Or.inl (by unfold a;omega)
  · unfold a;omega

private theorem q_one {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    (r z u : ℕ) (fac : a r=2^z*u) (pos : 0<u) (deep : 128 ∣ a r)
    (phase : (3^z*u)%4=1) (below : TriplingAgreementBelowWith W P (b r)) :
    P (9*a r-1) ↔ P (a r) := by
  let n := 1701+3888*r
  have eqn : 1+3*n=a r := by unfold n a;ring
  obtain ⟨cp,tp⟩ := TriplingTiedDeepBridge.fundedPair hp hw
    (show 81∣n by unfold n;omega) (eqn ▸ deep) (show 10+64*n < b r by unfold n b;omega) below
  rw [eqn] at cp tp
  have down : shortcutStep^[z+1] (2*a r-1) = 3*(3^z*u)-1 := by
    rw [fac,show 2*(2^z*u)=2^(z+1)*u by rw [pow_succ'];ring,adaptive_odd_shift _ _ pos,pow_succ',Nat.mul_assoc]
  have up : shortcutStep^[z] (9*a r-1)=3*(3*(3^z*u))-1 := by
    rw [fac,show 9*(2^z*u)=2^z*(9*u) by ring,adaptive_odd_shift _ _ (by omega)]
    congr 1;ring
  have free := adaptive_free_phase hp (x:=3*(3^z*u)) (by clear * -phase;omega)
  exact (label hp up).trans (free.symm.trans ((label hp down).symm.trans (tp.trans cp.symm)))

/-- The remaining deep case needs the minus-seventeen charge and the third cofactor phase. -/
theorem agreement_outside_residual {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    (s : ℕ) (bin : 16∣1+729*s)
    (outside : ¬(1099511627776∣1+729*s ∧ (10+9216*s)%4782969=4782952 ∧
      ∃ z u : ℕ, 1+729*s=2^z*u ∧ Odd u ∧ (3^z*u)%4=3))
    (below : TriplingAgreementBelowWith W P (19+18432*s)) :
    P (19+18432*s) ↔ P (9*(19+18432*s)-1) := by
  by_cases ex : (10+9216*s)%4782969=4782952
  · let r:=s/16
    have norm : s=7+16*r := by dsimp [r];clear * -bin;omega
    have cc : 1+729*s=a r := by clear * -norm;unfold a;omega
    have gg : 10+9216*s=g r := by clear * -norm;unfold g;omega
    have bb : 19+18432*s=b r := by clear * -norm;unfold b;omega
    rw [cc,gg] at outside
    rw [gg] at ex
    rw [bb] at below ⊢
    have comp : P (9*a r-1) ↔ P (a r) := by
      by_cases dd : 1099511627776∣a r
      · obtain ⟨z,u,fac,odd⟩ := adaptive_exists_odd_part (a r) (by unfold a;positivity)
        have oo : Odd (3^z*u) := (Odd.pow (by decide : Odd 3) : Odd (3^z)).mul odd
        have ph : (3^z*u)%4=1 := by
          have no : (3^z*u)%4≠3 := fun e => outside ⟨dd,ex,z,u,fac,odd,e⟩
          obtain ⟨w,hw⟩:=oo
          clear * -no hw;omega
        exact q_one hp hw r z u fac (by clear * -odd;obtain ⟨v,hv⟩:=odd;omega)
          ((show 128∣1099511627776 by decide).trans dd) ph below
      · have cap := small_c_cost hw r ex dd
        clear outside ex dd bin norm cc gg bb
        exact (below _ (show 0<a r by unfold a;positivity) (show a r%9=1 by unfold a;omega)
          (cap.trans_lt ((show a r<b r by unfold a b;omega).trans_le
            ((extendedTriplingWeight_ge _).trans (hw.1 _))))).symm
    obtain ⟨l,h⟩ := arms r
    exact (label hp l).trans (comp.trans (label hp h).symm)
  · exact agreement_of_not_minus_seventeen hp hw s bin ex below

#print axioms agreement_outside_residual

end CollatzConjecture.TriplingLowerFirstEvenFour
