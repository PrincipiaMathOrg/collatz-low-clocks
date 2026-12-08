import Collatz.Community.Ledger.TriplingTiedDepthZeroEvenTail
import Collatz.Community.Ledger.TriplingTiedDeepBridge
import Collatz.Ledger.TriplingShallowAdaptive

namespace CollatzConjecture.TriplingTiedOddWidthNineteen

open Function

private theorem wrongMod {n m a d b : ℕ} (hm : d ∣ m) (hn : n%d = a) (hr : b%d ≠ a) :
    n%m ≠ b := by
  intro he
  exact hr ((congrArg (·%d) he).symm.trans ((Nat.mod_mod_of_dvd _ hm).trans hn))

private theorem firstRank {z : ℕ} (odd : Odd z) (div27 : 27 ∣ z) (not13 : ¬1594323∣z)
    (hsmall : ¬128∣1+3*z) (hfree : ¬ TriplingFreePhaseBase (1+4*z)) :
    shallowAdaptiveTriplingWeight (1+4*z) = 1+4*z := by
  classical
  let C := 1+4*z
  have bin : C%8=5 := by obtain ⟨v,hv⟩ := odd; dsimp [C]; omega
  have tern : C%27=1 := by obtain ⟨v,hv⟩ := div27; dsimp [C]; omega
  have tern1 : C%4782969≠1 := by
    intro h
    change (1+4*z)%4782969=1 at h
    have div14 : 4782969 ∣ 4*z := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' 1 h)
    exact not13 ((show Nat.Coprime 1594323 4 by decide).dvd_of_dvd_mul_left
      (dvd_trans (by decide : 1594323∣4782969) div14))
  have deep : ¬274877906944 ∣ 3*C+1 := by
    intro heavy
    have cut := (show 512∣274877906944 by decide).trans heavy
    rw [show 3*C+1=4*(1+3*z) by dsimp [C]; ring] at cut
    exact hsmall (Nat.dvd_of_mul_dvd_mul_left (k:=4) (by decide) cut)
  change ¬TriplingFreePhaseBase C at hfree
  change shallowAdaptiveTriplingWeight C=C
  simp [shallowAdaptiveTriplingWeight, deepAdaptiveTriplingWeight, adaptiveTriplingWeight,
    extendedTriplingWeight, hfree, deep,
    wrongMod (m:=16) (b:=9) (by decide) bin (by decide),
    wrongMod (m:=16) (b:=1) (by decide) bin (by decide),
    wrongMod (m:=262144) (b:=194543) (by decide) bin (by decide),
    wrongMod (m:=8192) (b:=2031) (by decide) bin (by decide),
    tern1,
    wrongMod (m:=4782969) (b:=4782952) (by decide) tern (by decide),
    wrongMod (m:=1099511627776) (b:=1099511627759) (by decide) bin (by decide),
    wrongMod (m:=1099511627776) (b:=1099511627768) (by decide) bin (by decide),
    wrongMod (m:=1099511627776) (b:=1099511627775) (by decide) bin (by decide),
    wrongMod (m:=1099511627776) (b:=0) (by decide) bin (by decide)]

private theorem nextRank {z : ℕ} (odd : Odd z) (div27 : 27 ∣ z) (not13 : ¬1594323∣z)
    (hsmall : ¬128∣1+3*z) (hneg : (1+3*z)%1099511627776 ≠ 1099511627768) :
    shallowAdaptiveTriplingWeight (1+3*z) = 1+3*z := by
  classical
  let K := 1+3*z
  have bin : K%2=0 := by obtain ⟨v,hv⟩ := odd; dsimp [K]; omega
  have tern : K%27=1 := by obtain ⟨v,hv⟩ := div27; dsimp [K]; omega
  have tern1 : K%4782969≠1 := by
    intro h
    change (1+3*z)%4782969=1 at h
    obtain ⟨b,hb⟩ : 4782969 ∣ 3*z := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_left_cancel' 1 h)
    exact not13 ⟨b, by clear * -hb; omega⟩
  have deep : ¬274877906944∣3*K+1 := by omega
  have nonzero : K%1099511627776 ≠ 0 := by
    intro h
    have hh := (Nat.mod_mod_of_dvd K (by decide : 128∣1099511627776)).symm
    rw [h] at hh
    exact hsmall (Nat.dvd_of_mod_eq_zero hh)
  have hfree : ¬TriplingFreePhaseBase K := by
    rintro ⟨g,u,hu,-,-⟩
    omega
  change K%1099511627776 ≠ 1099511627768 at hneg
  change shallowAdaptiveTriplingWeight K=K
  simp [shallowAdaptiveTriplingWeight, deepAdaptiveTriplingWeight, adaptiveTriplingWeight,
    extendedTriplingWeight, hfree, deep, hneg, nonzero,
    wrongMod (m:=16) (b:=9) (by decide) bin (by decide),
    wrongMod (m:=16) (b:=1) (by decide) bin (by decide),
    wrongMod (m:=262144) (b:=194543) (by decide) bin (by decide),
    wrongMod (m:=8192) (b:=2031) (by decide) bin (by decide),
    tern1,
    wrongMod (m:=4782969) (b:=4782952) (by decide) tern (by decide),
    wrongMod (m:=1099511627776) (b:=1099511627759) (by decide) bin (by decide),
    wrongMod (m:=1099511627776) (b:=1099511627775) (by decide) bin (by decide)]

private theorem endpointLabel {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {h x y : ℕ} (hit : shortcutStep^[h] x = y) : P x ↔ P y := by
  subst y
  induction h generalizing x with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply]; exact (hp x).trans ih

/-- The free phase switches to the lower gate at the same original rank. -/
theorem offMinusEight {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j t : ℕ) (hj : 3≤j) (hj' : j≤12) (ht : Odd t) (unit : ¬3∣t)
    (small : ¬128∣1+3^(j+1)*t)
    (hneg : (1+3^(j+1)*t)%1099511627776 ≠ 1099511627768)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (3+8*4^j*t)) :
    P (3+8*4^j*t) ↔ P (9*(3+8*4^j*t)-1) := by
  let z:=3^j*t
  let U:=3+8*4^j*t
  let K:=1+3*z
  let C:=1+4*z
  have shape : 1+3^(j+1)*t=K := by dsimp [K,z]; rw [pow_succ]; ring
  rw [shape] at small hneg
  have odd : Odd z := ((by decide : Odd (3 : ℕ)).pow).mul ht
  have div27 : 27 ∣ z := dvd_mul_of_dvd_left (pow_dvd_pow 3 hj) t
  have not13 : ¬1594323 ∣ z := by
    intro h
    have h1 := (pow_dvd_pow (3 : ℕ) (show j+1 ≤ 13 by omega)).trans h
    rw [pow_succ] at h1
    exact unit (Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0<3) _) h1)
  have cap : z ≤ 4^j*t := Nat.mul_le_mul_right t (Nat.pow_le_pow_left (by decide) j)
  have rank : U ≤ shallowAdaptiveTriplingWeight U := (extendedTriplingWeight_ge U).trans
    (shallowAdaptiveTriplingWeight_compatible.1 U)
  have uCap : 8*z+3≤U := by
    dsimp [U]; rw [Nat.mul_assoc]; omega
  have cK : 3*C+1=4*K := by dsimp [C,K]; omega
  have cmp : P C ↔ P (9*C-1) := by
    by_cases free : TriplingFreePhaseBase C
    · obtain ⟨g,u,fshape,uo,phase⟩ := free
      have base : 2^g*u=K := by omega
      apply triplingAgreement_of_freePhase hp fshape uo phase
      rw [base]
      apply below K (by dsimp [K]; omega) (by obtain ⟨a,ha⟩ := div27; dsimp [K]; omega)
      rw [nextRank odd div27 not13 small hneg]
      exact (show K<U by dsimp only [K]; omega).trans_le rank
    · apply below C (by dsimp [C]; omega) (by obtain ⟨a,ha⟩ := div27; dsimp [C]; omega)
      rw [firstRank odd div27 not13 small free]
      exact (show C<U by dsimp only [C]; omega).trans_le rank
  have co : shortcutStep^[2] C=K := by
    change shortcutStep^[2] (1+2^2*z)=K
    rw [shortcutIterate_add_pow, show shortcutStep^[2] 1 = 1 by decide,
      show shortcutSlope 2 1 = 3 by decide]
  have cu : shortcutStep^[2] (9*C-1)=3*K-1 := by
    rw [show 9*C-1=0+2^2*(3*K-1) by omega, shortcutIterate_add_pow,
      show shortcutStep^[2] 0=0 by decide, show shortcutSlope 2 0=1 by decide]
    omega
  obtain ⟨ol,ou,_⟩ := TriplingTiedDepthZeroOddTail.orbits j t (by omega)
  rw [shape] at ol ou
  exact (endpointLabel hp ol).trans ((endpointLabel hp co).symm.trans
    (cmp.trans ((endpointLabel hp cu).trans (endpointLabel hp ou).symm)))


/-- The three price cases cover every cofactor coprime to six through the first uniform tail. -/
theorem agreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j t : ℕ) (hj : 8≤j) (ht : Odd t) (unit : ¬3∣t)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (3+8*4^j*t)) :
    P (3+8*4^j*t) ↔ P (9*(3+8*4^j*t)-1) := by
  have hw := shallowAdaptiveTriplingWeight_compatible
  by_cases large : 12≤j
  · exact TriplingTiedDepthZeroOddTail.agreement hp hw j t large ht.pos below
  by_cases deep : 128 ∣ 1+3^(j+1)*t
  · exact TriplingTiedDeepBridge.deepAgreement hp hw j t hj ht.pos deep below
  by_cases edge : (1+3^(j+1)*t)%1099511627776 = 1099511627768
  · apply TriplingTiedMinusEightBridge.agreement hp hw j t (by omega) ht.pos _ below
    apply Nat.dvd_of_mod_eq_zero
    generalize 1+3^(j+1)*t = k at edge ⊢
    omega
  exact offMinusEight hp j t (by omega) (by omega) ht unit deep edge below

/-- At the route's concrete weight every admitted odd width from 19 is paid. -/
theorem agreement_of_odd_width {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (s t : ℕ) (hs : Odd s) (large : 19 ≤ s) (ht : Odd t) (admitted : (3+2^s*t)%9=1)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (3+2^s*t)) :
    P (3+2^s*t) ↔ P (9*(3+2^s*t)-1) := by
  have unit : ¬3∣t := by
    rintro ⟨v,rfl⟩
    have mod3 := (Nat.mod_mod_of_dvd (3+2^s*(3*v)) (by decide : 3∣9)).symm
    rw [admitted] at mod3
    have row : 3+2^s*(3*v) = 3*(1+2^s*v) := by ring
    rw [row, Nat.mul_mod_right] at mod3
    contradiction
  obtain ⟨r,hr⟩ := hs
  have shape : s = 2*(r-1)+3 := by omega
  have power : (2 : ℕ)^s = 8*4^(r-1) := by
    rw [shape,pow_add,pow_mul]; norm_num; ring
  rw [power] at below ⊢
  exact agreement hp (r-1) t (by omega) ht unit below

/-- Combining the two physical parity families settles every admitted width from 23. -/
theorem agreement_of_large_width {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (s t : ℕ) (large : 23 ≤ s) (ht : Odd t) (admitted : (3+2^s*t)%9=1)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (3+2^s*t)) :
    P (3+2^s*t) ↔ P (9*(3+2^s*t)-1) := by
  rcases Nat.even_or_odd s with even | odd
  · exact TriplingTiedDepthZeroEvenTail.agreement_of_even_width hp shallowAdaptiveTriplingWeight_compatible
      s t even (by obtain ⟨r,hr⟩ := even; omega) ht below
  · exact agreement_of_odd_width hp s t odd (by omega) ht admitted below

#print axioms offMinusEight
#print axioms agreement
#print axioms agreement_of_odd_width
#print axioms agreement_of_large_width

end CollatzConjecture.TriplingTiedOddWidthNineteen
