import Collatz.Ledger.TriplingShallowAdaptive
import Collatz.Community.Ledger.TriplingInitialInterval38

namespace CollatzConjecture.LowerFirstTwoGate
open Function

private theorem label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x))
    {x y n : ℕ} (eqn : shortcutStep^[n] x = y) : P x ↔ P y := by
  subst y
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply]; exact (hp x).trans ih

private abbrev c (m : ℕ) := 566800105951 + 618475290624*m
private abbrev d (m : ℕ) := 18137603390428 + 19791209299968*m
private abbrev a (m : ℕ) := 20965378219406 + 22876792454961*m

private theorem first (m : ℕ) : shortcutStep^[41] (9*d m-1) = a m-1 := by
  rw [show 9*d m-1=163238430513851+2^41*(81*m) by unfold d;omega,
    shortcutIterate_add_pow, show shortcutStep^[41] 163238430513851=20965378219405 by decide,
    show shortcutSlope 41 163238430513851=282429536481 by decide]
  unfold a; omega

private theorem middle (m : ℕ) : shortcutStep^[7] (d m)=shortcutStep^[2] (9*c m-1) := by
  rw [show d m=18137603390428+2^7*(154618822656*m) by unfold d; omega,
    show 9*c m-1=5101200953558+2^2*(1391569403904*m) by unfold c;omega,
    shortcutIterate_add_pow,shortcutIterate_add_pow,
    show shortcutStep^[7] 18137603390428=3825900715169 by decide,
    show shortcutSlope 7 18137603390428=27 by decide,
    show shortcutStep^[2] 5101200953558=3825900715169 by decide,
    show shortcutSlope 2 5101200953558=3 by decide]
  omega

private theorem priced {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {b : ℕ}
    (binary : b%262144 = 213471 ∨ b%32=28)
    (lo : b%4782969 ≠ 1) (hi : b%4782969 ≠ 4782952) : W b ≤ b := by
  apply hw.2.2
  · unfold extendedTriplingWeight
    rcases binary with h|h <;> split_ifs <;> omega
  · exact Or.inl (by rcases binary with h|h <;> omega)
  · rcases binary with h|h <;> omega

/-- The two admitted gates have indices c and 32c−4. -/
theorem upper_paid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {A B : ℕ} (residue : A%22876792454961 = 20965378219406)
    (below : TriplingAgreementBelowWith W P B) :
    let c := (68719476736*A+191856547063)/2541865828329
    let d := 32*c-4
    c%4782969≠1 → c%4782969≠4782952 → d%4782969≠1 → d%4782969≠4782952 →
    38*c < W B → (P (A-1) ↔ P 1) := by
  let m := A/22876792454961
  have hre : A = a m := by unfold a m; omega
  rw [hre]
  have hc : (68719476736*a m+191856547063)/2541865828329=c m := by unfold a c;omega
  have hd : 32*c m-4=d m := by unfold c d;omega
  dsimp only
  rw [hc,hd]
  intro c₁ c₂ d₁ d₂ budget
  have fc := priced hw (b:=c m) (Or.inl (by unfold c;omega)) c₁ c₂
  have fd := priced hw (b:=d m) (Or.inr (by unfold d;omega)) d₁ d₂
  have cp := below (c m) (by unfold c;omega) (by unfold c;omega)
    (fc.trans_lt (lt_trans (by unfold c;omega : c m < 38*c m) budget))
  have dp := below (d m) (by unfold d;omega) (by unfold d;omega)
    (fd.trans_lt (lt_trans (by unfold c d;omega : d m < 38*c m) budget))
  have paid := TriplingInitialInterval38.initial_interval hp hw below (show 0<c m by unfold c;omega) budget
  have bridge : P (d m) ↔ P (9*c m-1) :=
    (label hp (middle m)).trans (label hp (rfl : shortcutStep^[2] (9*c m-1) = _)).symm
  exact (label hp (first m)).symm.trans (dp.symm.trans (bridge.trans (cp.symm.trans paid)))

#print axioms upper_paid
end CollatzConjecture.LowerFirstTwoGate

namespace CollatzConjecture.LowerFirstTwoGate
open Function

private abbrev base (m : ℕ) := 24847855667443+27113235502176*m
private abbrev firstGate (m : ℕ) := 16565237111629+18075490334784*m
private abbrev secondGate (m : ℕ) := 818036400574+892616806656*m
private abbrev terminal (m : ℕ) := 409018200287+446308403328*m

private theorem first_free (m : ℕ) : ¬TriplingFreePhaseBase (firstGate m) := by
  rintro ⟨g,u,eq,⟨z,hz⟩,ph⟩
  unfold firstGate at eq
  rcases g with _|g
  · norm_num at eq; omega
  · rcases g with _|g
    · norm_num at eq ph; omega
    · rw [pow_succ,pow_succ] at eq
      have E : (2^g*2*2)*u=4*(2^g*u) := by ring
      rw [E] at eq; omega

private theorem first_light (m : ℕ) :
    shallowAdaptiveTriplingWeight (firstGate m)=firstGate m := by
  rw [shallowAdaptiveTriplingWeight,deepAdaptiveTriplingWeight,adaptiveTriplingWeight]
  simp only [first_free,false_or]
  unfold extendedTriplingWeight firstGate
  split_ifs <;> omega

private theorem second_light (m : ℕ) : shallowAdaptiveTriplingWeight (secondGate m)=secondGate m := by
  have notFree : ¬TriplingFreePhaseBase (secondGate m) := by
    rintro ⟨g,u,eq,_⟩; unfold secondGate at eq; omega
  rw [shallowAdaptiveTriplingWeight,deepAdaptiveTriplingWeight,adaptiveTriplingWeight]
  simp only [notFree,false_or]
  unfold extendedTriplingWeight secondGate
  split_ifs <;> omega

private theorem replay (h x b t s e : ℕ) (m : ℕ)
    (endpt : shortcutStep^[h] x = e) (slope : shortcutSlope h x=s)
    (mul : b=2^h*t) :
    shortcutStep^[h] (x+b*m)=e+s*t*m := by
  subst b
  rw [Nat.mul_assoc,shortcutIterate_add_pow,endpt,slope,Nat.mul_assoc]

private theorem lower_left (m : ℕ) : shortcutStep^[6] (9*firstGate m-1) = 20965378219406+22876792454961*m := by
  have h := replay 6 149087134004660 162679413013056 2541865828329 9 20965378219406 m (by decide) (by decide) (by decide)
  convert h using 2 ; unfold firstGate ; omega

private theorem lower_middle (m : ℕ) : shortcutStep^[6] (firstGate m) = 2329486468823+2541865828329*m := by
  have h := replay 6 16565237111629 18075490334784 282429536481 9 2329486468823 m (by decide) (by decide) (by decide)
  exact h

private theorem lower_middle_other (m : ℕ) : shortcutStep^[8] (9*secondGate m-1) = 2329486468823+2541865828329*m := by
  have h := replay 8 7362327605165 8033551259904 31381059609 81 2329486468823 m (by decide) (by decide) (by decide)
  convert h using 2 ; unfold secondGate ; omega

private theorem parent_lower (m : ℕ) : shortcutStep^[5] (base m) = 20965378219406+22876792454961*m := by
  have h := replay 5 24847855667443 27113235502176 847288609443 27 20965378219406 m (by decide) (by decide) (by decide)
  exact h

private theorem parent_upper (m : ℕ) : shortcutStep^[5] (9*base m-1) = 20965378219405+22876792454961*m := by
  have h := replay 5 223630701006986 244019119519584 7625597484987 3 20965378219405 m (by decide) (by decide) (by decide)
  convert h using 2 ; unfold base ; omega

private theorem lower_paid {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (m : ℕ)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (base m)) :
    P (a m) ↔ P 1 := by
  have ge : base m ≤ shallowAdaptiveTriplingWeight (base m) := by
    refine le_trans ?_ (shallowAdaptiveTriplingWeight_compatible.1 _)
    unfold extendedTriplingWeight; split_ifs <;> omega
  have use₁ := below (firstGate m) (by unfold firstGate;omega) (by unfold firstGate;omega)
    (by rw [first_light]; exact lt_of_lt_of_le (by unfold firstGate base;omega) ge)
  have use₂ := below (secondGate m) (by unfold secondGate;omega) (by unfold secondGate;omega)
    (by rw [second_light]; exact lt_of_lt_of_le (by unfold secondGate base;omega) ge)
  have paid := TriplingInitialInterval38.initial_interval hp shallowAdaptiveTriplingWeight_compatible below
    (show 0<terminal m by unfold terminal;omega)
    (lt_of_lt_of_le (by unfold terminal base;omega) ge)
  have last : shortcutStep (secondGate m)=terminal m := by
    unfold shortcutStep secondGate terminal
    rw [ite_eq_left (by rw [Nat.even_iff];omega)]; omega
  exact (label hp (lower_left m)).symm.trans (use₁.symm.trans ((label hp (lower_middle m)).trans
    ((label hp (lower_middle_other m)).symm.trans (use₂.symm.trans ((hp _).trans (last ▸ paid))))))

/-- Four explicit exceptional charge residues are the only conditions
on this ternary progression. Every binary residue is allowed. -/
theorem agreement_of_prices {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (m : ℕ)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P
      (24847855667443+27113235502176*m)) :
    let c := 566800105951+618475290624*m
    let d := 32*c-4
    let B := 24847855667443+27113235502176*m
    c%4782969≠1 → c%4782969≠4782952 → d%4782969≠1 → d%4782969≠4782952 →
    (P B ↔ P (9*B-1)) := by
  dsimp only
  intro c₁ c₂ d₁ d₂
  have ge : base m ≤ shallowAdaptiveTriplingWeight (base m) := by
    refine le_trans ?_ (shallowAdaptiveTriplingWeight_compatible.1 _)
    unfold extendedTriplingWeight; split_ifs <;> omega
  have upper := upper_paid (A:=a m) (B:=base m) hp shallowAdaptiveTriplingWeight_compatible (by unfold a;omega) below
  dsimp only at upper
  have hc : (68719476736*a m+191856547063)/2541865828329=c m := by unfold a c;omega
  rw [hc,show 32*c m-4=d m by unfold c d;omega] at upper
  have hd : 32*c m-4=d m := by unfold c d;omega
  change (32*c m-4)%4782969≠1 at d₁
  change (32*c m-4)%4782969≠4782952 at d₂
  rw [hd] at d₁ d₂
  have right := upper c₁ c₂ d₁ d₂ (lt_of_lt_of_le (by unfold c base;omega) ge)
  have par : shortcutStep^[5] (9*base m-1)=a m-1 := by rw [parent_upper]; unfold a; omega
  exact (label hp (parent_lower m)).trans ((lower_paid hp m below).trans (right.symm.trans (label hp par).symm))

/-- Both arms of the physical parent are paid at its original induction rank.
The single ternary progression ranges over every binary residue. -/
theorem agreement {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (t : ℕ)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (133300797676147+244019119519584*t)) :
    let B := 133300797676147+244019119519584*t
    P B ↔ P (9*B-1) := by
  let m:=4+9*t
  have eqB : base m=133300797676147+244019119519584*t := by unfold base m; ring
  rw [←eqB] at below ⊢
  exact agreement_of_prices hp m below (by dsimp [m];omega) (by dsimp [m];omega)
    (by dsimp [m];omega) (by dsimp [m];omega)

#print axioms agreement_of_prices
#print axioms agreement
end CollatzConjecture.LowerFirstTwoGate
