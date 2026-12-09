import Collatz.Ledger.GapTwoDyadicAdaptive
import Collatz.Community.Ledger.TriplingInitialInterval38

/-! Variable-length reverse runs for the lower-first depth-zero row. -/

namespace CollatzConjecture.LowerFirstVariableReturn
open Function

private theorem halve (h t : ℕ) : shortcutStep^[h] (2^h*t)=t := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ',Nat.mul_assoc,iterate_succ_apply]
    simpa [shortcutStep,Nat.even_iff] using ih

private theorem label {P : ℕ → Prop} (hp : ∀ x, P x ↔ P (shortcutStep x)) (h x : ℕ) :
    P x ↔ P (shortcutStep^[h] x) := by
  induction h generalizing x with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply];exact (hp x).trans (ih _)

/-- An ordinary visitor strictly inside the original interval, with its clock. -/
theorem reverse_return {A l m : ℕ} (hA : 1<A)
    (admit : 3^m ∣ 2^l*(A-1)+1) (price : 38*2^m*2^l≤3^m) :
    ∃ x, 0<x ∧ 38*x<A ∧ shortcutStep^[l+m] x=A-1 := by
  obtain ⟨t,ht⟩ := admit
  have htpos : 0<t := by by_contra! z;rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero] at ht;omega
  have hm : 0 < m := by
    by_contra! hm
    rw [Nat.eq_zero_of_le_zero hm] at price
    have h : 0 < (2:ℕ)^l := by positivity
    simp only [pow_zero,mul_one] at price
    omega
  have h₂ : 2≤(2:ℕ)^m := (show 2^1≤2^m from Nat.pow_le_pow_right (by decide) hm)
  have xpos : 1<2^m*t := by nlinarith only [h₂, htpos, Nat.mul_le_mul_left (2^m) htpos]
  refine ⟨2^m*t-1,by omega,?_,?_⟩
  · have pos : 0<(2:ℕ)^l := by positivity
    have he : 3^m*t ≤ 2^l*A := by
      have h := Nat.mul_add (2^l) (A-1) 1
      rw [show A-1+1=A by omega, Nat.mul_one] at h
      omega
    have hprice := Nat.mul_le_mul_right t price
    have ub : 2^l*(38*(2^m*t)) ≤ 2^l*A := by
      calc
        _ = (38*2^m*2^l)*t := by ring
        _ ≤ 3^m*t := hprice
        _ ≤ _ := he
    have := Nat.le_of_mul_le_mul_left ub pos
    omega
  · rw [iterate_add_apply,adaptive_odd_shift m t htpos,
      show 3^m*t-1=2^l*(A-1) by omega,halve]

/-- The two physical parent arms agree under the original induction hypothesis. -/
theorem row_agreement {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ x, P x ↔ P (shortcutStep x)) (hw : TriplingRaisedWeightCompatible W)
    {k l m : ℕ} (binary : 64 ∣ 17+243*k) (admit : 3^m ∣ 2^l*(16+243*k)+1)
    (price : 38*2^m*2^l≤3^m)
    (below : TriplingAgreementBelowWith W P (19+288*k)) :
    P (19+288*k) ↔ P (9*(19+288*k)-1) := by
  have bound := (extendedTriplingWeight_ge (19+288*k)).trans (hw.1 _)
  obtain ⟨u,hu⟩ := binary
  have hleft := label hp 6 (2^6*u)
  rw [halve] at hleft
  have lp := TriplingInitialInterval38.initial_interval hp hw below (show 0<u by omega)
    ((show 38*u<19+288*k by omega).trans_le bound)
  have eqn : 17+243*k-1=16+243*k := by omega
  rw [←eqn] at admit
  obtain ⟨x,hx,fee,eqx⟩ := reverse_return (by omega : 1<17+243*k) admit price
  have rpay := TriplingInitialInterval38.initial_interval hp hw below hx
    ((fee.trans_le (show 17+243*k≤19+288*k by omega)).trans_le bound)
  have rlink := label hp (l+m) x
  rw [eqx,eqn] at rlink
  have ot₁ : shortcutStep^[5] (19+288*k)=17+243*k := by
    rw [show 19+288*k=19+2^5*(9*k) by ring,shortcutIterate_add_pow,
      show shortcutStep^[5] 19=17 by decide,show shortcutSlope 5 19=27 by decide];ring
  have ot₂ : shortcutStep^[5] (9*(19+288*k)-1)=16+243*k := by
    rw [show 9*(19+288*k)-1=170+2^5*(81*k) by omega,shortcutIterate_add_pow,
      show shortcutStep^[5] 170=16 by decide,show shortcutSlope 5 170=3 by decide];ring
  have left := label hp 5 (19+288*k)
  have right := label hp 5 (9*(19+288*k)-1)
  rw [ot₁,hu] at left
  rw [ot₂] at right
  exact left.trans (hleft.trans (lp.trans (rpay.symm.trans (rlink.trans right.symm))))

theorem doubled_clock_price (l : ℕ) : 38*2^(2*l+16)*2^l≤3^(2*l+16) := by
  induction l with
  | zero => decide
  | succ l ih =>
    have hl : 2*(l+1)+16=2*l+16+2 := by omega
    rw [hl,pow_add 2 (2*l+16) 2,pow_add 3 (2*l+16) 2,pow_succ 2 l]
    nlinarith only [ih, Nat.zero_le (3^(2*l+16))]

private theorem realize {E S M : ℕ} (he : 0<E) (hs : 0<S) (hm : 1<M)
    (cop : (E*S).Coprime M) (N : ℕ) :
    ∃ A, N ≤ A ∧ S ∣ A ∧ M ∣ E*(A-1)+1 := by
  obtain ⟨i,_,hi⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop hm
  have inv : (E*S)*i ≡ 1 [MOD M] := by
    change _%M=1%M; rw [Nat.mod_eq_of_lt hm];exact hi
  let y := i*(E-1)+M*(N+1)
  have ny : N+1≤y := by dsimp [y];nlinarith only [Nat.mul_le_mul_right (N+1) (show 1≤M by omega)]
  let A := S*y
  have na : N+1≤A := ny.trans (by dsimp [A]; simpa using Nat.mul_le_mul_right y hs)
  refine ⟨A,by omega,⟨y,rfl⟩,?_⟩
  have zero : (E*S)*(M*(N+1)) ≡ 0 [MOD M] := Nat.modEq_zero_iff_dvd.mpr
    ⟨(E*S)*(N+1), by ring⟩
  have hh := ((inv.mul_right (E-1)).add zero)
  simp only [one_mul,add_zero] at hh
  have calc1 : E*A ≡ E-1 [MOD M] := by
    dsimp [A,y]; rw [←Nat.mul_assoc,Nat.mul_add,←Nat.mul_assoc]; exact hh
  have id : E*(A-1)+1+(E-1)=E*A := by
    have h := Nat.mul_add E (A-1) 1
    rw [show A-1+1=A by omega,Nat.mul_one] at h
    omega
  have h : E*(A-1)+1+(E-1) ≡ 0+(E-1) [MOD M] := by rw [id,zero_add];exact calc1
  exact Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' _ h)

private theorem plus_one (n : ℕ) : ∃ q : ℕ, 2^(3^n)+1=3^(n+1)*q ∧ q%3=1 := by
  induction n with
  | zero => exact ⟨1,rfl,rfl⟩
  | succ n ih =>
    let x : ℕ := 2^(3^n)
    obtain ⟨q,hq,hunit⟩ := ih
    change x+1=3^(n+1)*q at hq
    have hx : ∃ t, x=3*t+2 := by
      rw [pow_succ, Nat.mul_right_comm (3^n) 3 q] at hq
      have aux (b v : ℕ) (hh : b+1=v*3) : b=3*(v-1)+2 := by omega
      exact ⟨3^n*q-1, aux _ _ hq⟩
    obtain ⟨t,ht⟩ := hx
    rw [pow_succ 3 n, pow_mul]
    change ∃ u : ℕ, x^3+1=3^(n+1+1)*u ∧ u%3=1
    refine ⟨q*(3*t^2+3*t+1),?_,?_⟩
    swap
    · rw [Nat.mul_mod,hunit,one_mul]
      have eqn : 3*t^2+3*t+1=3*(t^2+t)+1 := by ring
      rw [eqn];omega
    rw [pow_succ 3 (n+1)]
    calc
      x^3+1=(x+1)*(3*(3*t^2+3*t+1)) := by rw [ht];ring
      _ = (3^(n+1)*3)*(q*(3*t^2+3*t+1)) := by rw [hq];ring

/-- Unbounded physical row indices with a prescribed binary depth,
ternary agreement with 17, and a reverse run of length 2*l+16. -/
theorem mixed_family (n h N : ℕ) (hn : 4≤n) :
    let l := 3^n-4
    ∃ j : ℕ, N≤j ∧ 2^h ∣ 17+243*j ∧
      (17+243*j) ≡ 17 [MOD 3^(n+1)] ∧ ¬((17+243*j) ≡ 17 [MOD 3^(n+2)]) ∧
      3^(2*l+16) ∣ 2^l*(16+243*j)+1 := by
  let l := 3^n-4
  let m := 2*l+16
  change ∃ j:ℕ, N≤j ∧ 2^h ∣ 17+243*j ∧
    (17+243*j) ≡ 17 [MOD 3^(n+1)] ∧ ¬((17+243*j) ≡ 17 [MOD 3^(n+2)]) ∧ 3^m ∣ 2^l*(16+243*j)+1
  have hn3 : n<3^n := Nat.lt_pow_self (by decide)
  have hl : l+4=3^n := by dsimp [l]; omega
  have hlm : n+1≤ m := by dsimp [l,m];omega
  have cop : (2^l*2^h).Coprime (3^m) := by
    rw [←pow_add]; exact Nat.Coprime.pow _ _ (by decide)
  have mpos : 1<3^m := (show 1<3^1 by decide).trans_le
    (Nat.pow_le_pow_right (by decide) (show 1≤ m by omega))
  obtain ⟨A,hA,dy,tern⟩ := realize (by positivity) (by positivity) mpos cop (17+243*N)
  have eqn : 2^l*16+1=2^(3^n)+1 := by rw [←hl,pow_add];rfl
  obtain ⟨q,eq,unit⟩ := plus_one n
  have from17 : 3^(n+1)∣2^l*16+1 := ⟨q,eqn.trans eq⟩
  have fromA : 3^(n+1)∣2^l*(A-1)+1 := (Nat.pow_dvd_pow 3 hlm).trans tern
  have congr := fromA.modEq_zero_nat.trans from17.modEq_zero_nat.symm
  have compat : (A-1) ≡ 16 [MOD 3^(n+1)] :=
    Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.pow _ _ (by decide : Nat.Coprime 3 2)).gcd_eq_one
      (Nat.ModEq.add_right_cancel' 1 congr)
  have same : A ≡ 17 [MOD 3^(n+1)] := by
    have p:=compat.add_right 1
    rw [show A-1+1=A by omega] at p
    exact p
  have small : A ≡ 17 [MOD 243] := same.of_dvd (show 3^5∣3^(n+1) from Nat.pow_dvd_pow 3 (by omega))
  change A%243=17%243 at small
  let j:=A/243
  have row : 17+243*j=A := by dsimp [j];omega
  have stop : ¬(A ≡ 17 [MOD 3^(n+2)]) := by
    intro e
    have lift := (Nat.ModEq.sub_right (show 1≤A by omega) (by decide : 1≤17) e).mul_left (2^l)
    have rel : 2^l*(A-1)+1 ≡ 2^l*16+1 [MOD 3^(n+2)] := lift.add_right 1
    have need : 3^(n+2) ∣ 2^l*(A-1)+1 := (Nat.pow_dvd_pow 3 (show n+2≤ m by dsimp [m,l];omega)).trans tern
    have forced := Nat.modEq_zero_iff_dvd.mp (rel.symm.trans need.modEq_zero_nat)
    rw [eqn,eq,pow_succ 3 (n+1)] at forced
    obtain ⟨w,hw⟩ := forced
    rw [Nat.mul_assoc] at hw
    have hh := Nat.eq_of_mul_eq_mul_left (show 0<3^(n+1) by positivity) hw
    omega
  refine ⟨j,by omega,row ▸ dy,row ▸ same,row ▸ stop,?_⟩
  rw [show 16+243*j=A-1 by omega]; exact tern

#print axioms reverse_return
#print axioms row_agreement
#print axioms doubled_clock_price
#print axioms mixed_family
end CollatzConjecture.LowerFirstVariableReturn
