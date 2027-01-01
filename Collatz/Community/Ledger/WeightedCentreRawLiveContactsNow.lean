import Collatz.Community.Ledger.WeightedCentreFixedWordBatchNow

namespace CollatzConjecture.WeightedCentreRawLiveContactsNow
open Function
open WeightedCentreFixedWordBatchNow (batch)
open PreparedDebtConstructiveNow (S)
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

-- Only the previously published two compatible rotations, not a search.
def m (r : Bool) : ℕ := if r then 2 else 4
def b (r : Bool) : ℕ := if r then 17 else 55
def c (r : Bool) : ℕ := if r then 5 else 7
def L (r : Bool) : List Bool :=
  if r then [true,true,true,true,false,true,true,true,false,false,false]
  else [true,false,true,true,true,false,false,false,true,true,true]
def U (r : Bool) : List Bool :=
  if r then [true,true,false] else [true,false,true]

theorem word_data (r : Bool) :
    (L r).length=11 ∧ (L r).count true=7 ∧
    S (L r)+2^11*b r=3^7*b r ∧
    (U r).length=3 ∧ (U r).count true=2 ∧
    S (U r)+2^3*c r=3^2*c r := by cases r <;> decide +kernel

theorem shared_centre (r : Bool) (x : ℕ) :
    2^m r*x+b r=2^m r*(x+3)+c r := by
  cases r <;> norm_num [m,b,c] <;> ring

/-- Reuse the two fixed negative integer rotations through actual
positive inputs, with exact clocks and counts. The only grade constraint
is the raw centred valuation, not a quotient congruence. -/
theorem raw_contacts (r : Bool) (x n u R v J p B : ℕ)
    (hn : 0<n) (hu : 2≤u) (hR1 : 7*n≤R) (hR2 : 2*u≤R)
    (hv : 0<v) (hphase : 2^m r*x+b r=3^R*v)
    (hl : shortcutStep^[J] x=B) (hcl : shortcutOddCount J x=p)
    (hr : shortcutStep^[J] (x+3)=9*B-1)
    (hcr : shortcutOddCount J (x+3)=p+2) :
    ∃ Xl Xu : ℕ,
      Xl+b r=2^(11*n)*3^(R-7*n)*v ∧
      Xu+c r=2^(3*u)*3^(R-2*u)*v ∧
      b r<Xl ∧ c r<Xu ∧ 1<Xl ∧ 1<Xu ∧ Xl%2=1 ∧ Xu%2=1 ∧
      shortcutStep^[J+m r+11*n] Xl=B ∧
      shortcutOddCount (J+m r+11*n) Xl=p+7*n ∧
      shortcutStep^[J+m r+3*u] Xu=9*B-1 ∧
      shortcutOddCount (J+m r+3*u) Xu=p+2+2*u := by
  let vl := (3:ℕ)^(R-7*n)*v
  let vu := (3:ℕ)^(R-2*u)*v
  have vlp : 0<vl := by dsimp [vl];positivity
  have vup : 0<vu := by dsimp [vu];positivity
  let Xl := (2:ℕ)^(11*n)*vl-b r
  let Xu := (2:ℕ)^(3*u)*vu-c r
  obtain ⟨lH,lO,lS,uH,uO,uS⟩ := word_data r
  have lb : b r<2^(L r).length := by rw [lH];cases r <;> decide
  have ub : c r<2^(U r).length := by rw [uH];cases r <;> decide
  have lf : S (L r)+2^(L r).length*b r=3^(L r).count true*b r := by rw [lH,lO];exact lS
  have uf : S (U r)+2^(U r).length*c r=3^(U r).count true*c r := by rw [uH,uO];exact uS
  have ls : (2:ℕ)^(L r).length≤3^(L r).count true := by rw [lH,lO];decide
  have us : (2:ℕ)^(U r).length≤3^(U r).count true := by rw [uH,uO];decide
  obtain ⟨lhit,lcnt⟩ := batch (L r) (b r) lb lf ls n vl vlp
  obtain ⟨uhit,ucnt⟩ := batch (U r) (c r) ub uf us u vu vup
  rw [lH,lO] at lhit lcnt
  rw [uH,uO] at uhit ucnt
  change shortcutStep^[11*n] Xl=3^(7*n)*vl-b r at lhit
  change shortcutOddCount (11*n) Xl=7*n at lcnt
  change shortcutStep^[3*u] Xu=3^(2*u)*vu-c r at uhit
  change shortcutOddCount (3*u) Xu=2*u at ucnt
  have eqL : 3^(7*n)*vl=3^R*v := by
    dsimp [vl]
    rw [←mul_assoc,←pow_add,show 7*n+(R-7*n)=R by omega]
  have eqU : 3^(2*u)*vu=3^R*v := by
    dsimp [vu]
    rw [←mul_assoc,←pow_add,show 2*u+(R-2*u)=R by omega]
  have cphase := shared_centre r x
  rw [eqL,←hphase,Nat.add_sub_cancel] at lhit
  rw [eqU,←hphase,cphase,Nat.add_sub_cancel] at uhit
  have powL : (2048:ℕ)≤2^(11*n) := by
    change (2:ℕ)^11≤2^(11*n)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have powU : (64:ℕ)≤2^(3*u) := by
    change (2:ℕ)^6≤2^(3*u)
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have bigL : 2048≤2^(11*n)*vl := powL.trans (by
    simpa only [mul_one] using Nat.mul_le_mul_left (2^(11*n)) (by omega : 1≤vl))
  have bigU : 64≤2^(3*u)*vu := powU.trans (by
    simpa only [mul_one] using Nat.mul_le_mul_left (2^(3*u)) (by omega : 1≤vu))
  have bl : b r<Xl ∧ 1<Xl := by cases r <;> dsimp [Xl] <;> norm_num [b] <;> omega
  have bu : c r<Xu ∧ 1<Xu := by cases r <;> dsimp [Xu] <;> norm_num [c] <;> omega
  have xl : Xl+b r=2^(11*n)*vl := by dsimp [Xl];cases r <;> norm_num [b] <;> omega
  have xu : Xu+c r=2^(3*u)*vu := by dsimp [Xu];cases r <;> norm_num [c] <;> omega
  have pl : (2:ℕ)∣2^(11*n)*vl := by
    rw [show 11*n=(11*n-1)+1 by omega,pow_succ]
    exact ⟨2^(11*n-1)*vl,by ring⟩
  have pu : (2:ℕ)∣2^(3*u)*vu := by
    rw [show 3*u=(3*u-1)+1 by omega,pow_succ]
    exact ⟨2^(3*u-1)*vu,by ring⟩
  have ol : Xl%2=1 := by
    have h := Nat.mod_eq_zero_of_dvd pl
    rw [←xl] at h
    cases r <;> norm_num [b] at h <;> omega
  have ou : Xu%2=1 := by
    have h := Nat.mod_eq_zero_of_dvd pu
    rw [←xu] at h
    cases r <;> norm_num [c] at h <;> omega
  have lfinal : shortcutStep^[J+m r+11*n] Xl=B := by
    rw [iterate_add_apply,lhit,iterate_add_apply,shortcutIterate_two_pow_mul,hl]
  have ufinal : shortcutStep^[J+m r+3*u] Xu=9*B-1 := by
    rw [iterate_add_apply,uhit,iterate_add_apply,shortcutIterate_two_pow_mul,hr]
  have lcfinal : shortcutOddCount (J+m r+11*n) Xl=p+7*n := by
    rw [show J+m r+11*n=11*n+(m r+J) by omega,shortcutOddCount_iterate_add,lcnt,lhit,
      shortcutOddCount_iterate_add,shortcutOddCount_two_pow_mul,shortcutIterate_two_pow_mul,hcl]
    omega
  have ucfinal : shortcutOddCount (J+m r+3*u) Xu=p+2+2*u := by
    rw [show J+m r+3*u=3*u+(m r+J) by omega,shortcutOddCount_iterate_add,ucnt,uhit,
      shortcutOddCount_iterate_add,shortcutOddCount_two_pow_mul,shortcutIterate_two_pow_mul,hcr]
    omega
  exact ⟨Xl,Xu,by simpa only [vl,mul_assoc] using xl,
    by simpa only [vu,mul_assoc] using xu,bl.1,bu.1,bl.2,bu.2,ol,ou,lfinal,lcfinal,ufinal,ucfinal⟩

#print axioms word_data
#print axioms shared_centre
#print axioms raw_contacts
end CollatzConjecture.WeightedCentreRawLiveContactsNow
