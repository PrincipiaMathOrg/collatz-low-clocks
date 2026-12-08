import Collatz.Community.Ledger.TriplingTiedDepthZeroOddTail
import Collatz.Ledger.TriplingClockThirtyFourEarlyShallow

/-! Every exact even width from 18 uses triplingPositive_nineteenShortBridge at 19/170.
The lower endpoint is identified with the pure phase 3^j*t, and the upper with
3^(j+1)*t. Both are funded at the original parent. -/

namespace CollatzConjecture.TriplingTiedGapOneBridge

open Function

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {h x y : ℕ} (hit : shortcutStep^[h] x = y) : P x ↔ P y := by
  subst y
  induction h generalizing x with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply]; exact (hp x).trans ih

private theorem shortGatePrice {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    {B v : ℕ} (ternary : 27∣v) (price : 19+8192*v<B) : W (19+8192*v)<W B := by
  let c := 19+8192*v
  have bin : c%256=19 := by dsimp [c]; omega
  have tern : c%27=19 := by obtain ⟨m,hm⟩ := ternary; dsimp [c]; omega
  have base : extendedTriplingWeight c=c := by unfold extendedTriplingWeight; split_ifs <;> omega
  have light := hw.2.2 c base (Or.inl (by omega)) (by omega)
  exact light.trans_lt (price.trans_le ((extendedTriplingWeight_ge B).trans (hw.1 B)))

private theorem arms {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j t : ℕ) (hj : 2 ≤ j) :
    let z := 3^(j+1)*t
    let U := 3+16*4^j*t
    (P U ↔ P (2+3*z)) ∧ (P (9*U-1) ↔ P (1+3*z)) := by
  let z:=3^(j+1)*t
  let K:=1+2*z
  obtain ⟨lo,up,_⟩ := TriplingTiedDepthZeroOddTail.orbits j (2*t) hj
  rw [show 3+8*4^j*(2*t)=3+16*4^j*t by ring,
    show 1+3^(j+1)*(2*t)=K by dsimp [K,z]; ring] at lo up
  have l : shortcutStep K=2+3*z := by
    change shortcutStep (1+2*z)=2+3*z
    rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  have u : shortcutStep (3*K-1)=1+3*z := by
    change shortcutStep (3*(1+2*z)-1)=1+3*z
    rw [shortcutStep, ite_eq_left (by rw [Nat.even_iff]; omega)]
    omega
  exact ⟨(label hp lo).trans (label hp (h:=1) l), (label hp up).trans (label hp (h:=1) u)⟩

/-- From index seven the two consecutive pure phases are both affordable.
Both sources lie below the factor-38 cutoff at the original parent. -/
theorem agreement_even_tail {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (j t : ℕ) (hj : 7 ≤ j) (ht : Odd t)
    (below : TriplingAgreementBelowWith W P (3+16*4^j*t)) :
    P (3+16*4^j*t) ↔ P (9*(3+16*4^j*t)-1) := by
  obtain ⟨r,hr⟩ : ∃ r, j=r+7 := ⟨j-7,by omega⟩
  subst j
  let v := 27*(3^r*t)
  let z := 243*v
  let U := 3+16*4^(r+7)*t
  have zEq : 3^(r+7+1)*t=z := by dsimp [z,v]; simp only [pow_add]; ring
  have size : U=3+262144*(4^r*t) := by dsimp [U]; rw [pow_add]; ring
  have cap := Nat.mul_le_mul_right t (Nat.pow_le_pow_left (by decide : 3≤4) r)
  have pos := Nat.mul_pos (Nat.pow_pos (by decide : 0<3) (n:=r)) ht.pos
  have fee : 38*(1+z)<U := by rw [size]; dsimp [z,v]; omega
  have raw : 19+8192*v<U := by rw [size]; dsimp [v]; omega
  have odd : Odd z := zEq ▸ (((by decide : Odd (3 : ℕ)).pow).mul ht)
  have zpos := odd.pos
  have rank := fee.trans_le ((extendedTriplingWeight_ge U).trans (hw.1 U))
  have paidZ := TriplingInitialInterval38.initial_interval hp hw below zpos
    (show 38*z<W U by omega)
  obtain ⟨lo,up⟩ := arms hp (r+7) t (by omega)
  rw [zEq] at lo up
  have stepPrice := shortGatePrice hw (show 27∣v from dvd_mul_right 27 _) raw
  have vEq : v=3^(r+3)*t := by dsimp [v]; rw [pow_add]; ring
  rw [vEq] at stepPrice
  have bridge := triplingPositive_nineteenShortBridge hp (m:=r+3) (by omega) ht stepPrice below
  have first : 3^(r+3+4)*t=81*v := by dsimp [v]; simp only [pow_add]; ring
  have second : 3^(r+3+6)*t=3*z := by dsimp [z,v]; simp only [pow_add]; ring
  rw [first,second] at bridge
  have pv : 0<v := by dsimp [v]; omega
  have paid := TriplingInitialInterval38.initial_interval hp hw below
    (show 0<81*v by omega) (show 38*(81*v)<W U by dsimp only [z] at rank; omega)
  have step : shortcutStep (1+3*z)=shortcutStep z := by
    obtain ⟨m,hm⟩ := odd
    rw [shortcutStep, ite_eq_left (by rw [Nat.even_iff]; omega), shortcutStep,
      ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  have upper := (hp (1+3*z)).trans (step ▸ (hp z).symm)
  exact lo.trans (bridge.symm.trans (paid.trans (paidZ.symm.trans (upper.symm.trans up.symm))))

theorem agreement_of_even_width {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (s t : ℕ) (hs : Even s) (large : 18 ≤ s) (ht : Odd t)
    (below : TriplingAgreementBelowWith W P (3+2^s*t)) :
    P (3+2^s*t) ↔ P (9*(3+2^s*t)-1) := by
  obtain ⟨r,hr⟩ := hs
  have shape : s = 2*(r-2)+4 := by omega
  have power : (2 : ℕ)^s = 16*4^(r-2) := by rw [shape,pow_add,pow_mul]; norm_num; ring
  rw [power] at below ⊢
  exact agreement_even_tail hp hw (r-2) t (by omega) ht below

#print axioms agreement_even_tail
#print axioms agreement_of_even_width

end CollatzConjecture.TriplingTiedGapOneBridge
