import Collatz.Community.Ledger.TriplingTiedOddWidthNineteen
import Collatz.Community.Ledger.TriplingTiedHalfParent

/-! The two endpoints of an exact even width use the same cofactor as the
neighboring odd-width parent. The regular half-parent comparison is imported
from the odd-width proof. Its minus-seventeen repair below uses the two
admitted gates of the width-nine charged phase and keeps the even parent's rank. -/

namespace CollatzConjecture.TriplingTiedEvenWidthFourteen
open Function

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {a b h : ℕ} (hit : shortcutStep^[h] a = b) : P a ↔ P b := by
  subst b
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

private theorem light {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (b : ℕ)
    (bin : b%8=4 ∨ b%8=6) (tern : b%81=73 ∨ b%81=10) : W b≤b := by
  have avoid (d M r : ℕ) (hm : d ∣ M) (no : b%d ≠ r%d) : b%M ≠ r :=
    fun eqn => no ((Nat.mod_mod_of_dvd b hm).symm.trans (congrArg (·%d) eqn))
  have dy (M r : ℕ) (hm : 8 ∣ M) (h4 : r%8 ≠ 4) (h6 : r%8 ≠ 6) : b%M ≠ r := by
    apply avoid 8 M r hm
    rcases bin with h|h <;> omega
  have tr (r : ℕ) (h73 : r%81 ≠ 73) (h10 : r%81 ≠ 10) : b%4782969 ≠ r := by
    apply avoid 81 _ _ (by decide)
    rcases tern with h|h <;> omega
  have base : extendedTriplingWeight b=b := by
    simp only [extendedTriplingWeight,dy 8192 2031 (by decide) (by decide) (by decide),
      dy 16 1 (by decide) (by decide) (by decide), tr 1 (by decide) (by decide),
      tr 4782952 (by decide) (by decide),
      dy 1099511627776 1099511627759 (by decide) (by decide) (by decide),
      dy 1099511627776 1099511627768 (by decide) (by decide) (by decide),
      dy 1099511627776 1099511627775 (by decide) (by decide) (by decide),
      dy 1099511627776 0 (by decide) (by decide) (by decide), ite_false,one_mul]
  exact hw.2.2 b base (Or.inl (by rcases bin with h|h <;> omega))
    (dy 262144 194543 (by decide) (by decide) (by decide))

set_option maxHeartbeats 1500000 in
/-- The two gates used in the width-nine charged phase also pay the upper label
at every minus-seventeen half-parent in this binary progression. -/
private theorem chargedHalfParent {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (B c : ℕ) (shape : B+1=2*c) (bin : c%64=2) (neg : c%4782969=4782952)
    (below : TriplingAgreementBelowWith W P B) : P (2*B-3) ↔ P 1 := by
  let g:=4*(c-1)/9
  let n:=(c+14)/24
  have gg : 9*g=4*(c-1) := by dsimp [g]; clear * - neg; omega
  have nn : 24*n=c+14 := by dsimp [n]; clear * - bin neg; omega
  have mods : g%256=228 ∧ g%81=73 ∧ n%8=6 ∧ n%81=10 := by
    clear * - gg nn bin neg; omega
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have fg := (light hw g (.inl (by clear * - mods; omega)) (.inl mods.2.1)).trans_lt
    ((show g<B by clear * - shape gg neg; omega).trans_le rank)
  have fn := (light hw n (.inr mods.2.2.1) (.inr mods.2.2.2)).trans_lt
    ((show n<B by clear * - shape nn neg; omega).trans_le rank)
  have G := below g (by omega) (by clear * - mods; omega) fg
  have N := below n (by omega) (by clear * - mods; omega) fn
  have paid := TriplingInitialInterval38.initial_interval hp hw below (n:=n)
    (by omega) ((show 38*n<B by clear * - shape nn neg; omega).trans_le rank)
  have l : shortcutStep^[8] g=74+81*(g/256) := by
    conv_lhs => rw [show g=228+2^8*(g/256) by clear * - mods; omega]
    rw [shortcutIterate_add_pow,show shortcutStep^[8] 228=74 by decide,
      show shortcutSlope 8 228=81 by decide]
  have u : shortcutStep^[3] (9*n-1)=20+3*(9*(n/8)) := by
    rw [show 9*n-1=53+2^3*(9*(n/8)) by clear * - mods; omega,shortcutIterate_add_pow,
      show shortcutStep^[3] 53=20 by decide,show shortcutSlope 3 53=3 by decide]
  have meet : shortcutStep^[8] g=shortcutStep^[3] (9*n-1) := by
    rw [l,u]
    have money : 3*g+20=32*n := by clear * - gg nn neg; omega
    have gpart : g=228+256*(g/256) := by clear * - mods;omega
    have npart : n=6+8*(n/8) := by clear * - mods;omega
    clear * - money gpart npart; omega
  rw [show 2*B-3=9*g-1 by clear * - gg shape neg; omega]
  exact G.symm.trans ((label hp meet).trans
    ((label hp (rfl : shortcutStep^[3] (9*n-1)=_)).symm.trans (N.symm.trans paid)))

private theorem margin (j : ℕ) (hj : 5 ≤ j) : 64*3^j+8 ≤ 16*4^j := by
  induction j,hj using Nat.le_induction with
  | base => decide
  | succ i _ ih => simp only [pow_succ]; omega

set_option maxHeartbeats 1800000 in
/-- The neighboring odd-width comparison funds the mixed phase; the half-parent
comparison funds the pure phase at the same original rank. -/
theorem agreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (j t : ℕ) (hj : 5 ≤ j) (ht : Odd t) (adm : (3+16*4^j*t)%9=1)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (3+16*4^j*t)) :
    P (3+16*4^j*t) ↔ P (9*(3+16*4^j*t)-1) := by
  have hw := shallowAdaptiveTriplingWeight_compatible
  let U:=3+16*4^j*t
  let A:=3+8*4^j*t
  let n:=3^j*t
  let K:=1+3*n
  let E:=1+6*n
  let c:=2+8*4^j*t
  have ka : 1+3^(j+1)*t=K := by dsimp [K,n]; rw [pow_succ]; ring
  have ea : 1+3^(j+1)*(2*t)=E := by dsimp [E,n]; rw [pow_succ]; ring
  have ua : 3+8*4^j*(2*t)=U := by dsimp [U]; ring
  have ca : 2+4*4^j*(2*t)=c := by dsimp [c]; ring
  change U%9=1 at adm
  change TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P U at below
  have sa : 2*A=U+3 := by dsimp [A,U]; ring
  have sc : 2*c=U+1 := by dsimp [c,U]; ring
  have div : 81∣n := dvd_mul_of_dvd_left (pow_dvd_pow 3 (show 4≤j by omega)) t
  have tpos := ht.pos
  have scaled := Nat.mul_le_mul_right t (margin j hj)
  rw [Nat.add_mul, Nat.mul_assoc 64, Nat.mul_assoc 16] at scaled
  have raw : 10+64*n<U := by dsimp [n,U]; rw [Nat.mul_assoc 16]; clear * - scaled tpos; omega
  have npos : 0<n := Nat.mul_pos (pow_pos (by decide) _) tpos
  have rank := (extendedTriplingWeight_ge U).trans (hw.1 U)
  have kp : P K ↔ P 1 := by
    have nodd : Odd n := ((by decide : Odd (3 : ℕ)).pow).mul ht
    obtain ⟨v,hv⟩ := nodd
    have eqn : K=2*(2+3*v) := by dsimp [K]; omega
    have fee : 38*(2+3*v)<U := by obtain ⟨h,hh⟩ := div; clear * - raw hv npos hh; omega
    have hit : shortcutStep^[1] K=2+3*v := by
      rw [eqn]; exact shortcutFork_halvings 1 _
    exact (label hp hit).trans (TriplingInitialInterval38.initial_interval hp hw below (by omega) (fee.trans_le rank))
  obtain ⟨ol,ou,turn⟩ := TriplingTiedDepthZeroOddTail.orbits j t (by omega)
  change shortcutStep^[2*j+3] A=1+3^(j+1)*t at ol
  change shortcutStep^[2*j+3] (9*A-1)=3*(1+3^(j+1)*t)-1 at ou
  rw [ka] at ol ou turn
  have dc : 64∣4^j := by exact pow_dvd_pow 4 (show 3≤j by omega)
  obtain ⟨v,hv⟩ := dc
  have cut : A%32=3 ∧ c%64=2 := by
    dsimp [A,c]; rw [hv]; constructor <;> ring_nf <;> omega
  have adjBelow : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P A := by
    have base : extendedTriplingWeight A=A := by
      have tern : A%9=2 := by clear * - sa adm; omega
      clear * - cut tern
      unfold extendedTriplingWeight
      split_ifs <;> omega
    have fee := (hw.2.2 A base (Or.inl (by omega)) (by omega)).trans_lt
      ((show A<U by clear * - sa raw npos; omega).trans_le rank)
    intro b hb hmod debt
    exact below b hb hmod (debt.trans fee)
  have unit : ¬3∣t := by
    rintro ⟨v,hv⟩
    have hz : U=3*(1+16*4^j*v) := by dsimp [U]; rw [hv]; ring
    rw [hz] at adm; omega
  have mixed : P (3*K-1) ↔ P 1 := by
    by_cases deep : 128∣K
    · have pair := TriplingTiedDeepBridge.fundedPair hp hw div deep raw below
      have step := hp (2*K-1)
      rw [turn] at step
      exact step.symm.trans pair.2
    · have cmp : P A ↔ P (9*A-1) := by
        by_cases charged : K%1099511627776=1099511627768
        · apply TriplingTiedMinusEightBridge.agreement hp hw j t (by omega) tpos _ adjBelow
          rw [ka]; exact Nat.dvd_of_mod_eq_zero (by omega)
        · by_cases big : 12≤j
          · exact TriplingTiedDepthZeroOddTail.agreement hp hw j t big tpos adjBelow
          · exact TriplingTiedOddWidthNineteen.offMinusEight hp j t (by omega) (by omega)
              ht unit (by rw [ka];exact deep) (by rw [ka];exact charged) adjBelow
      exact (label hp ou).symm.trans (cmp.symm.trans ((label hp ol).trans kp))
  obtain ⟨lo,up,_⟩ := TriplingTiedDepthZeroOddTail.orbits j (2*t) (by omega)
  rw [ua,ea] at lo up
  have step : shortcutStep E=3*K-1 := by
    obtain ⟨v,h⟩ := (show Odd E from ⟨3*n,by dsimp [E];omega⟩)
    rw [shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega)]
    dsimp [E,K]; omega
  have low := hp E
  rw [step] at low
  have pure : P (3*E-1) ↔ P 1 := by
    by_cases neg : c%4782969=4782952
    · have paid := chargedHalfParent hp hw U c (by omega) cut.2 neg below
      obtain ⟨lift,_,_⟩ := TriplingTiedDepthZeroOddTail.orbits (j+1) t (by omega)
      have shift : 3+8*4^(j+1)*t=2*U-3 := by
        have eq : 3+8*4^(j+1)*t+3=2*U := by dsimp [U]; rw [pow_succ]; ring
        clear * - eq; omega
      have ref : 1+3^(j+1+1)*t=1+9*n := by dsimp [n]; simp only [pow_succ]; ring
      rw [shift,ref] at lift
      have half : shortcutStep^[1] (3*E-1)=1+9*n := by
        rw [show 3*E-1=2*(1+9*n) by dsimp [E];omega]; exact shortcutFork_halvings 1 _
      exact (label hp half).trans ((label hp lift).symm.trans paid)
    · have comp := TriplingTiedHalfParent.regular hp hw j (2*t) (by omega)
        (by rw [ua];exact adm) (by rw [ca];exact neg) (by rw [ua];exact below)
      rw [ea] at comp
      have h : shortcutStep^[1] (E+1)=K := by
        rw [show E+1=2*K by dsimp [E,K];omega]; exact shortcutFork_halvings 1 _
      exact comp.symm.trans ((label hp h).trans kp)
  exact (label hp lo).trans (low.trans (mixed.trans (pure.symm.trans (label hp up).symm)))

/-- Every admitted exact even width from fourteen is covered at the route's original rank. -/
theorem agreement_of_even_width {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (s t : ℕ) (hs : Even s) (large : 14 ≤ s) (ht : Odd t)
    (adm : (3+2^s*t)%9=1)
    (below : TriplingAgreementBelowWith shallowAdaptiveTriplingWeight P (3+2^s*t)) :
    P (3+2^s*t) ↔ P (9*(3+2^s*t)-1) := by
  obtain ⟨r,hr⟩ := hs
  have eqn : s=2*(r-2)+4 := by omega
  have power : (2 : ℕ)^s=16*4^(r-2) := by rw [eqn,pow_add,pow_mul]; norm_num; ring
  rw [power] at adm below ⊢
  exact agreement hp (r-2) t (by omega) ht adm below

#print axioms agreement_of_even_width
#print axioms agreement

end CollatzConjecture.TriplingTiedEvenWidthFourteen
