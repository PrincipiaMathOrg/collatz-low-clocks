import Collatz.Community.Ledger.ClockTwo4510ThirdClockNeighbor

namespace CollatzConjecture.ClockTwo4510FoldedGateReceiver
open Function

/-- Three additional ternary digits determine admission and both ternary
weight tests independently of the physical cofactor. -/
theorem foldCongruence (d p e h k u w : ℕ) (en : 0<e) (room : p+3≤k+2)
    (third : 9*(3^k*u)=1+2^h*w)
    (phase : 19*3^p*2^h+2^(d+e) ≡ 2^(d+h) [MOD 3^(p+3)]) :
    ∃ n, 3^p*n=2^e*w+1 ∧ Odd n ∧ (2^d*n)%27=19 := by
  let M := 3^(p+3)
  have cop (a b : ℕ) : Nat.Coprime (3^a) (2^b) :=
    (by decide : Nat.Coprime 3 2).pow a b
  have v : M ∣ 1+2^h*w := by
    rw [←third,show 9*(3^k*u)=3^(k+2)*u by rw [pow_add];ring]
    exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 3 room) u
  have z : 2^(d+e)*(1+2^h*w) ≡ 0 [MOD M] :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right v _)
  have scaled : 2^h*(2^d*(2^e*w+1))+2^(d+e) ≡ 2^(d+h) [MOD M] := by
    have sum := z.add_left (2^(d+h))
    rw [add_zero] at sum
    convert sum using 1
    rw [pow_add,pow_add]
    ring
  have can : 2^d*(2^e*w+1) ≡ 3^p*19 [MOD M] := by
    apply Nat.ModEq.cancel_left_of_coprime (cop (p+3) h).gcd_eq_one
    apply Nat.ModEq.add_right_cancel' (2^(d+e))
    have eq := scaled.trans phase.symm
    rw [show 19*3^p*2^h=2^h*(3^p*19) by ring] at eq
    exact eq
  have dv : 3^p ∣ 2^d*(2^e*w+1) :=
    (can.dvd_iff (Nat.pow_dvd_pow 3 (show p≤p+3 by omega))).mpr (dvd_mul_right _ _)
  obtain ⟨n,word⟩ := (cop p d).dvd_of_dvd_mul_left dv
  refine ⟨n,word.symm,?_,?_⟩
  · have two : 2∣2^e := by simpa using (Nat.pow_dvd_pow 2 en)
    have even := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left two w)
    have odd : (3:ℕ)^p%2=1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
    apply Nat.odd_iff.mpr
    have eq := congrArg (fun x : ℕ => x%2) word
    change (2^e*w+1)%2=(3^p*n)%2 at eq
    rw [Nat.add_mod,even,Nat.mul_mod,odd] at eq
    simpa using eq.symm
  · rw [word,show 2^d*(3^p*n)=3^p*(2^d*n) by ring] at can
    change 3^p*(2^d*n) ≡ 3^p*19 [MOD 3^(p+3)] at can
    rw [pow_add 3 p 3] at can
    exact Nat.ModEq.mul_left_cancel' (by positivity : (3:ℕ)^p≠0) can

/-- Exact dyadic valuation avoids the binary surcharges at these depths. -/
theorem foldedGateWeight {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (d n : ℕ) (band : d=1 ∨ d=2 ∨ (4≤d ∧ d≤39)) (odd : Odd n)
    (tri : (2^d*n)%27=19) : W (2^d*n)=2^d*n := by
  let c := 2^d*n
  have ev : c%2=0 := by
    apply Nat.mod_eq_zero_of_dvd
    have dv : 2∣2^d := by simpa using (Nat.pow_dvd_pow 2 (show 1≤d by rcases band with h|h|h <;> omega))
    exact dvd_mul_of_dvd_left dv n
  have not8 : c%16≠8 := by
    obtain ⟨t,ht⟩ := odd
    rcases band with h|h|h
    · dsimp [c];rw [h,ht];omega
    · dsimp [c];rw [h,ht];omega
    · have dv := Nat.pow_dvd_pow 2 h.1
      have dv' : 16∣c := dvd_mul_of_dvd_left dv n
      exact fun bad => by rw [Nat.mod_eq_zero_of_dvd dv'] at bad; contradiction
  have not40 : c%1099511627776≠0 := by
    intro bad
    have big : 2^40∣c := Nat.dvd_of_mod_eq_zero bad
    have small : 2^(d+1)∣c :=
      (Nat.pow_dvd_pow 2 (show d+1≤40 by rcases band with h|h|h <;> omega)).trans big
    obtain ⟨z,hz⟩ := small
    change 2^d*n=2^(d+1)*z at hz
    rw [pow_succ,Nat.mul_assoc] at hz
    have sum := Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^d) hz
    obtain ⟨t,ht⟩ := odd
    omega
  have reject (m s b : ℕ) (dv : s∣m) (fail : c%s≠b%s) : c%m≠b := by
    intro he
    exact fail ((Nat.mod_mod_of_dvd c dv).symm.trans (congrArg (fun x => x%s) he))
  have ext : extendedTriplingWeight c=c := by
    unfold extendedTriplingWeight
    rw [ite_eq_right (reject _ 2 _ (by decide) (by omega) : c%8192≠2031),
      ite_eq_right (reject _ 2 _ (by decide) (by omega) : c%16≠1),
      ite_eq_right (reject _ 27 _ (by decide) (by change c%27≠1;exact ne_of_eq_of_ne tri (by decide)) : c%4782969≠1),
      ite_eq_right (reject _ 27 _ (by decide) (by change c%27≠10;exact ne_of_eq_of_ne tri (by decide)) : c%4782969≠4782952),
      ite_eq_right (reject _ 2 _ (by decide) (by omega) : c%1099511627776≠1099511627759),
      ite_eq_right (reject _ 16 _ (by decide) not8 : c%1099511627776≠1099511627768),
      ite_eq_right (reject _ 2 _ (by decide) (by omega) : c%1099511627776≠1099511627775),
      ite_eq_right not40,one_mul]
  exact Nat.le_antisymm (hw.2.2 c ext (Or.inl (by omega))
    (reject _ 2 _ (by decide) (by omega))) ((extendedTriplingWeight_ge _).trans (hw.1 _))

/-- A direct two-sided size comparison, retaining the small affine intercept. -/
theorem physicalRatioBound (i k h u v w j : ℕ)
    (shape : 820736+839808*j=2^(3*i+2)*v)
    (inner : 3^(2*i+4)*v=1+2^(k+2)*u) (third : 9*(3^k*u)=1+2^h*w) :
    2^(3*i+k+h+18)*w < 3^(2*i+k+12)*((18445726+18874368*j)+6) := by
  let a := 2^(3*i+2)
  let b := 2^(k+2)
  let s := 3^(2*i+4)
  let t := 3^(k+2)
  have B : 729*((18445726+18874368*j)+6)=16384*(a*v)+4 := by
    dsimp only [a]; rw [←shape]; ring
  have ii : s*v=1+b*u := inner
  have tt : t*u=1+2^h*w := by dsimp only [t]; rw [pow_add]; nlinarith only [third]
  have d : 2^(3*i+k+h+18)=16384*a*b*2^h := by
    dsimp only [a,b]
    rw [show 3*i+k+h+18=(14+(3*i+2))+(k+2)+h by omega,
      pow_add _ _ h,pow_add _ _ (k+2),pow_add _ 14 _]; norm_num
  have x : 3^(2*i+k+12)=729*s*t := by
    dsimp only [s,t]
    rw [show 2*i+k+12=(6+(2*i+4))+(k+2) by omega,pow_add _ _ (k+2),pow_add _ 6 _]
    norm_num
  have lt : 16384*a*b*(2^h*w)<16384*a*b*(t*u) :=
    Nat.mul_lt_mul_of_pos_left (by omega) (by dsimp only [a,b]; positivity)
  rw [d,x]
  calc
    _ = 16384*a*b*(2^h*w) := by ring
    _ < 16384*a*b*(t*u) := lt
    _ ≤ (16384*a*(s*v)+4*s)*t := by rw [ii]; nlinarith only [Nat.zero_le (4*s*t),Nat.zero_le (16384*a*t)]
    _ = (729*((18445726+18874368*j)+6))*(s*t) := by rw [B]; ring
    _ = _ := by ring

/-- The clock inequality simultaneously prices the ordinary source and the
admitted original-rank gate. -/
theorem foldedPrice (i k h u v w j d e n : ℕ) (hd : 1≤d)
    (shape : 820736+839808*j=2^(3*i+2)*v)
    (inner : 3^(2*i+4)*v=1+2^(k+2)*u) (third : 9*(3^k*u)=1+2^h*w)
    (word : 3^(d+2)*n=2^e*w+1)
    (cost : 2*max 38 (2^d)*2^e*3^(2*i+k+12)≤3^(d+2)*2^(3*i+k+h+18)) :
    38*n<18445726+18874368*j ∧ 2^d*n<18445726+18874368*j := by
  let B := 18445726+18874368*j
  let D := 2^(3*i+k+h+18)
  let X := 3^(2*i+k+12)
  let Q := max 38 (2^d)
  have bnd : D*w<X*(B+6) := physicalRatioBound i k h u v w j shape inner third
  have co : 2*Q*2^e*X≤3^(d+2)*D := cost
  have qa : 38≤Q := le_max_left _ _
  have qb : 2^d≤Q := le_max_right _ _
  have small : Q≤2*3^(d+2) := by
    apply max_le
    · have a : (3:ℕ)^3≤3^(d+2) := Nat.pow_le_pow_right (by decide) (by omega)
      norm_num at a
      omega
    · have a : (2:ℕ)^d≤3^d := Nat.pow_le_pow_left (by decide) d
      rw [pow_add];norm_num;omega
  have lin : (2*Q*2^e)*w<3^(d+2)*(B+6) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=D)
    calc
      _ = (2*Q*2^e)*(D*w) := by ring
      _ < (2*Q*2^e)*(X*(B+6)) := Nat.mul_lt_mul_of_pos_left bnd (Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (pow_pos (by decide) _))
      _ = (2*Q*2^e*X)*(B+6) := by ring
      _ ≤ (3^(d+2)*D)*(B+6) := Nat.mul_le_mul_right _ co
      _ = _ := by ring
  have raw : 2*(Q*n)<B+10 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=3^(d+2))
    calc
      _ = 2*Q*(3^(d+2)*n) := by ring
      _ = (2*Q*2^e)*w+2*Q := by rw [word];ring
      _ < 3^(d+2)*(B+6)+2*Q := Nat.add_lt_add_right lin _
      _ ≤ 3^(d+2)*(B+6)+4*3^(d+2) := by omega
      _ = _ := by ring
  have final : Q*n<B := by dsimp [B] at raw ⊢;omega
  exact ⟨(Nat.mul_le_mul_right n qa).trans_lt final,(Nat.mul_le_mul_right n qb).trans_lt final⟩

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h x : ℕ) :
    P x ↔ P (shortcutStep^[h] x) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [iterate_succ_apply']; exact ih.trans (hp _)

/-- The upper-arm identity is the d+2 case of triplingUpperHalving_upperLabel.
Its all-odd prefix adaptive_odd_shift also gives the exact visit when e=1. -/
theorem foldHit (d e n w : ℕ) (pos : 0<n) (word : 3^(d+2)*n=2^e*w+1) :
    shortcutStep^[e+d] (9*(2^d*n)-1)=w := by
  have oddword := adaptive_odd_shift d (9*n) (by omega)
  rw [show 2^d*(9*n)=9*(2^d*n) by ring,
    show 3^d*(9*n)=3^(d+2)*n by rw [pow_add];ring,word] at oddword
  rw [iterate_add_apply,oddword,Nat.add_sub_cancel,shortcutFork_halvings]

/-- Clock-forced admission and the two original prices suffice on the entire
physical cofactor progression. No congruence or weight hypothesis on n is needed. -/
theorem ofFoldedGateClocks {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (i k h u v w j d e : ℕ) (hu : Odd u) (hv : 0<v) (hh : 2≤h)
    (shape : 820736+839808*j=2^(3*i+2)*v)
    (inner : 3^(2*i+4)*v=1+2^(k+2)*u) (third : 9*(3^k*u)=1+2^h*w)
    (band : d=1 ∨ d=2 ∨ (4≤d ∧ d≤39)) (en : 0<e) (room : d+5≤k+2)
    (phase : 19*3^(d+2)*2^h+2^(d+e) ≡ 2^(d+h) [MOD 3^(d+5)])
    (cost : 2*max 38 (2^d)*2^e*3^(2*i+k+12)≤3^(d+2)*2^(3*i+k+h+18))
    (below : TriplingAgreementBelowWith W P (18445726+18874368*j)) :
    let B := 18445726+18874368*j
    let y := 9632+19683*(2001+2048*j)
    (∃ n, Odd n ∧ 38*n<B ∧ (2^d*n)%27=19 ∧ W (2^d*n)=2^d*n ∧
      W (2^d*n)<W B ∧ shortcutStep^[e+d] (9*(2^d*n)-1)=w) ∧
    (P w ↔ P 1) ∧ (P B ↔ P (9*B-1)) ∧ (P y ↔ P (y+6)) := by
  dsimp only
  obtain ⟨n,word,odd,tri⟩ := foldCongruence d (d+2) e h k u w en room third phase
  have pos : 0<n := by obtain ⟨z,hz⟩ := odd;omega
  have hd : 1≤d := by rcases band with a|a|a <;> omega
  obtain ⟨nprice,cprice⟩ := foldedPrice i k h u v w j d e n hd shape inner third word cost
  have light := foldedGateWeight hw d n band odd tri
  have parent := (extendedTriplingWeight_ge (18445726+18874368*j)).trans (hw.1 _)
  have fee : W (2^d*n)<W (18445726+18874368*j) := by
    rw [light]; exact cprice.trans_le parent
  have adm : (2^d*n)%9=1 := by
    have := Nat.mod_mod_of_dvd (2^d*n) (by decide : 9∣27)
    omega
  have gate := below (2^d*n) (by positivity) adm fee
  have low := label hp d (2^d*n)
  rw [shortcutFork_halvings] at low
  have funded := TriplingInitialInterval38.initial_interval hp hw below pos (nprice.trans_le parent)
  have hit := foldHit d e n w pos word
  have high := label hp (e+d) (9*(2^d*n)-1)
  rw [hit] at high
  have paid := high.symm.trans (gate.symm.trans (low.trans funded))
  obtain ⟨t,ht⟩ := hu
  have physical := ClockTwo4510ThirdClockNeighbor.originalThirdClock i k h u v w j
    (by omega) hv hh shape inner third
  have lower := label hp (3*i+k+h+18) (18445726+18874368*j)
  rw [physical] at lower
  have upper := (ClockTwo4510LastExit.lowLadderPaidLower hp hw j below).2.2.1
  have orig := (lower.trans paid).trans upper.symm
  have bc : 4510+9216*(2001+2048*j)=18445726+18874368*j := by omega
  have phases := ClockTwo4510NestedExit.lowLadderNestedOriginalComparison hp hw i k u v j
    ⟨t,ht⟩ hv shape inner (bc.symm ▸ below)
  dsimp only at phases
  rw [bc] at phases
  exact ⟨⟨n,odd,nprice,tri,light,fee,hit⟩,paid,orig,phases.2.2.1.mpr (phases.2.1.mp orig)⟩

end CollatzConjecture.ClockTwo4510FoldedGateReceiver

#print axioms CollatzConjecture.ClockTwo4510FoldedGateReceiver.foldCongruence
#print axioms CollatzConjecture.ClockTwo4510FoldedGateReceiver.foldedPrice
#print axioms CollatzConjecture.ClockTwo4510FoldedGateReceiver.ofFoldedGateClocks
