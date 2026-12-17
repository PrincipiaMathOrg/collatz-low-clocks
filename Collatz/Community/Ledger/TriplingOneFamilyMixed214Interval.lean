import Collatz.Community.Ledger.TriplingOneFamilyWitnessRecord
import Collatz.Community.Ledger.TriplingBinarySurvivalRays

/-! Physical 214 at the binary centre -17/243. The lower arm follows forty
laps through the positive 1-cycle. The upper arm uses its complete ordinary
odd run and a specified number of halvings. The source interval is formed
under the original Below at the original physical parent. -/
namespace CollatzConjecture.TriplingOneFamilyMixed214Interval
open Function TriplingAffineRoute TriplingTowerForkRoute TriplingOneFamilySourceExcision
open TriplingOneFamilyWitnessRecord TriplingBinarySurvivalRays
open private follow walk_label iter_label double_label from Collatz.Community.Ledger.TriplingTowerForkRoute

private theorem ordinary {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (u : ℕ) (a b : Form) (word : String)
    (checked : follow (fun _ => false) a (digits word)=some b) :
    P (value a u) ↔ P (value b u) :=
  walk_label hp (afford:=fun _ => false) (by intros; contradiction) (digits word) a b checked

private theorem positive_laps {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (a u : ℕ) : P (1+4^a*u) ↔ P (1+3^a*u) := by
  induction a generalizing u with
  | zero => simp
  | succ a ih =>
    have lap : P (1+4*(4^a*u)) ↔ P (1+3*(4^a*u)) :=
      ordinary hp _ (1,4) (1,3) "OH" (by decide +kernel)
    rw [show 4^(a+1)*u=4*(4^a*u) by ring, show 3^(a+1)*u=3^a*(3*u) by ring]
    exact lap.trans ((show 1+3*(4^a*u)=1+4^a*(3*u) by ring) ▸ ih (3*u))

private theorem lower_entry {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k u : ℕ} (shape : 17+243*k=8*u) : P (10+144*k) ↔ P (1+u) := by
  let t:=k/8
  have rem : (17+243*k)%8=0 := by rw [shape]; simp
  rw [Nat.add_mod,Nat.mul_mod] at rem
  norm_num at rem
  have kt : k=5+8*t := by dsimp only [t]; clear * - rem; omega
  have low : P (730+1152*t) ↔ P (155+243*t) :=
    ordinary hp t (730,1152) (155,243) "HOHHOHO" (by decide +kernel)
  have start : 10+144*k=730+1152*t := by rw [kt]; ring
  have entry : 155+243*t=1+u := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<8 by decide)
    calc
      8*(155+243*t)=8+(17+243*k) := by rw [kt]; ring
      _ = 8*(1+u) := by rw [shape]; ring
  rw [start,←entry]; exact low

private theorem lower_price {k v : ℕ} (shape : 17+243*k=2^83*v) :
    196609*(1+3^40*v)<10+144*k := by
  have vp : 0<v := Nat.pos_of_ne_zero (by rintro rfl; simp at shape)
  have coeff : 27*196609*3^40+(27*196609+2)<16*2^83 := by decide +kernel
  have unit := Nat.mul_lt_mul_of_pos_right coeff vp
  have constant := Nat.mul_le_mul_left (27*196609+2) (show 1≤v from vp)
  have relative : 27*(196609*(1+3^40*v))+2<(16*2^83)*v := by
    clear * - unit constant
    norm_num at unit constant ⊢
    omega
  have bond : 27*(10+144*k)+2=(16*2^83)*v := calc
    27*(10+144*k)+2=16*(17+243*k) := by ring
    _ = (16*2^83)*v := by rw [shape,Nat.mul_assoc]
  rw [←bond] at relative
  clear * - relative
  omega

/-- The complete fixed lower path and its physical tariff, independently of the upper arm. -/
theorem lower_forty {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k v : ℕ} (shape : 17+243*k=2^83*v) :
    (P (10+144*k) ↔ P (1+3^40*v)) ∧ 196609*(1+3^40*v)<10+144*k := by
  have entry : 17+243*k=8*(4^40*v) := calc
    17+243*k=2^83*v := shape
    _ = (8*4^40)*v := by rfl
    _ = 8*(4^40*v) := Nat.mul_assoc _ _ _
  exact ⟨(lower_entry hp entry).trans (positive_laps hp 40 v),lower_price shape⟩

private theorem halvings {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (d z : ℕ) :
    P (2^d*z) ↔ P z := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2^(d+1)*z=2*(2^d*z) by ring]
    exact (double_label hp _).trans ih

/-- The upper reaches the ordinary endpoint z after OH, then H+2 odd steps and H halvings. -/
theorem upper_halvings {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {k H w z : ℕ} (shape : 17+243*k=2^H*w) (stop : 3^(H+2)*w=1+2^H*z) :
    P (9*(10+144*k)-1) ↔ P z := by
  have wp : 0<w := by by_contra! h; rw [show w=0 by omega,Nat.mul_zero] at shape; omega
  have first : P (89+1296*k) ↔ P (67+972*k) :=
    ordinary hp k (89,1296) (67,972) "OH" (by decide +kernel)
  have hit := iter_label hp (adaptive_odd_shift (H+2) w wp)
  have four : 2^(H+2)*w=4*(2^H*w) := by rw [pow_add]; ring
  rw [four,←shape, show 4*(17+243*k)-1=67+972*k by omega,stop] at hit
  rw [show 1+2^H*z-1=2^H*z by omega] at hit
  rw [show 9*(10+144*k)-1=89+1296*k by omega]
  exact first.trans (hit.trans (halvings hp H z))

private theorem upper_coefficient {H : ℕ} (high : 96≤H) :
    2*196609*3^(H+2)<2^H*2^H := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le high
  have start : 2*196609*3^(96+2)<4^96 := by decide +kernel
  have growth : (3:ℕ)^d≤4^d := Nat.pow_le_pow_left (by decide) d
  calc
    2*196609*3^(96+d+2) = (2*196609*3^(96+2))*3^d := by rw [show 96+d+2=96+2+d by omega,pow_add]; ring
    _ < 4^96*3^d := Nat.mul_lt_mul_of_pos_right start (by positivity)
    _ ≤ 4^96*4^d := Nat.mul_le_mul_left _ growth
    _ = 2^(96+d)*2^(96+d) := by rw [←pow_add,←Nat.mul_pow]

/-- Positivity and price for the H-halving endpoint at the original physical parent B. -/
theorem upper_price {k H w z : ℕ} (high : 96≤H)
    (shape : 17+243*k=2^H*w) (stop : 3^(H+2)*w=1+2^H*z) :
    0<z ∧ 196609*z<10+144*k := by
  have wp : 0<w := by by_contra! h; rw [show w=0 by omega,Nat.mul_zero] at shape; omega
  have wz : 1<3^(H+2)*w := by
    rw [pow_add]; have grow : 0<3^H*w := by positivity
    rw [show 3^H*3^2*w=9*(3^H*w) by ring]; omega
  have zp : 0<z := by by_contra! h; rw [show z=0 by omega,Nat.mul_zero] at stop; omega
  have factor := Nat.mul_lt_mul_of_pos_right (upper_coefficient high) wp
  have cut : 2^H*(2*196609*z)<2^H*(2^H*w) := calc
    2^H*(2*196609*z) < (2*196609)*(3^(H+2)*w) := by rw [stop]; ring_nf; omega
    _ < 2^H*(2^H*w) := by simpa only [Nat.mul_assoc] using factor
  have small : 2*196609*z<17+243*k := by rw [shape]; exact Nat.lt_of_mul_lt_mul_left cut
  exact ⟨zp,by omega⟩

private theorem split_lower {H w k : ℕ} (high : 96≤H) (shape : 17+243*k=2^H*w) :
    17+243*k=2^83*(2^(H-83)*w) := by
  rw [shape,←Nat.mul_assoc,←pow_add,show 83+(H-83)=H by omega]

/-- Both expressed positive endpoints with their strict source-interval prices. -/
theorem physical_endpoints {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {H w k z : ℕ} (high : 96≤H) (shape : 17+243*k=2^H*w)
    (stop : 3^(H+2)*w=1+2^H*z) :
    let x:=1+3^40*(2^(H-83)*w)
    (P (10+144*k) ↔ P x) ∧ (P (9*(10+144*k)-1) ↔ P z) ∧
    0<x ∧ 0<z ∧ 196609*x<10+144*k ∧ 196609*z<10+144*k := by
  have lower:=lower_forty hp (split_lower high shape)
  have upper:=upper_price high shape stop
  exact ⟨lower.1,upper_halvings hp shape stop,by dsimp; omega,upper.1,lower.2,upper.2⟩

private theorem support_floor (keep : ℕ → Prop) (B : ℕ) : B ≤ supportRank keep B := by
  classical
  by_cases kept : keep B
  · simp only [supportRank,ite_eq_left kept,Nat.le_refl]
  · simp only [supportRank,ite_eq_right kept]
    exact Nat.le_mul_of_pos_left B (by decide : 0<1769481)

/-- The lower forty laps can also pay any ordinary upper endpoint with this same bound. -/
theorem source_of_upper {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop} {replaced keep : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (step : SourceStep P useAt)
    (replacement : ∀ n, 1<n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    (retained : ∀ c, Needed useAt replaced c → keep c)
    {k v z : ℕ} (shape : 17+243*k=2^83*v) (upper : P (9*(10+144*k)-1) ↔ P z)
    (zp : 0<z) (zc : 196609*z<10+144*k)
    (below : TriplingAgreementBelowWith (supportRank keep) P (10+144*k)) : Comparison P (10+144*k) := by
  let B:=10+144*k
  have cap := support_floor keep B
  have segment (y : ℕ) (pos : 0<y) (price : 196609*y<B) : P y ↔ P 1 :=
    initial_interval step replacement budget retained below ((Nat.le_of_lt price).trans cap) y pos le_rfl
  have low:=lower_forty hp shape
  have xp : 0<1+3^40*v := Nat.le_add_right 1 _
  exact low.1.trans ((segment _ xp low.2).trans ((segment _ zp zc).symm.trans upper.symm))

/-- Local interval closure for the complete H-halving upper path. -/
theorem source_interval {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop} {replaced keep : ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (step : SourceStep P useAt)
    (replacement : ∀ n, 1<n → replaced n → Smaller P n)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    (retained : ∀ c, Needed useAt replaced c → keep c)
    {H w k z : ℕ} (high : 96≤H) (shape : 17+243*k=2^H*w) (stop : 3^(H+2)*w=1+2^H*z)
    (below : TriplingAgreementBelowWith (supportRank keep) P (10+144*k)) : Comparison P (10+144*k) :=
  source_of_upper hp step replacement budget retained (split_lower high shape) (upper_halvings hp shape stop)
    (upper_price high shape stop).1 (upper_price high shape stop).2 below

private theorem failure_smaller {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (n : ℕ) (hn : 1<n) (failure : ¬Survives n) : Smaller P n := by
  unfold Survives at failure
  push Not at failure
  obtain ⟨i,_,lt⟩:=failure
  have step_pos (x : ℕ) (xp : 0<x) : 0<shortcutStep x := by
    unfold shortcutStep
    split
    next h => rw [Nat.even_iff] at h; omega
    next => omega
  have pos : ∀ j, 0<shortcutStep^[j] n := by
    intro j
    induction j with
    | zero => simpa using (show 0<n by omega)
    | succ j ih => rw [iterate_succ_apply']; exact step_pos _ ih
  exact ⟨_,pos i,lt,iter_label hp (rfl : shortcutStep^[i] n=_)⟩

/-- At the literal original sparse support, an externally certified ordinary upper return
can use this same lower path and the original source-aware interval. -/
theorem original_of_upper {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (step : SourceStep P useAt)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    {k v z : ℕ} (shape : 17+243*k=2^83*v) (upper : P (9*(10+144*k)-1) ↔ P z)
    (zp : 0<z) (price : 196609*z<10+144*k)
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt Survives)) P (10+144*k)) :
    Comparison P (10+144*k) :=
  source_of_upper hp step (failure_smaller hp) budget (fun _ h=>h) shape upper zp price below

/-- At Anton's actual E/S rank. A failed ordinary binary horizon supplies its own smaller
argument, so only the original physical SourceStep, original request budget and Below remain. -/
theorem original_interval {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (step : SourceStep P useAt)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    {H w k z : ℕ} (high : 96≤H) (shape : 17+243*k=2^H*w) (stop : 3^(H+2)*w=1+2^H*z)
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt Survives)) P (10+144*k)) :
    Comparison P (10+144*k) :=
  source_interval hp step (failure_smaller hp) budget (fun _ h=>h) high shape stop below


/-- Exact arithmetic conditions that realize the two ordinary physical endpoints. -/
def Realizes (H k : ℕ) : Prop := ∃ w z : ℕ, 17+243*k=2^H*w ∧ 3^(H+2)*w=1+2^H*z

private theorem multiplicative_residue (a m n : ℕ) (cop : a.Coprime m) :
    ∃ r : ℕ, a*r ≡ n [MOD m] := by
  obtain ⟨u,hzero,ht⟩:=Nat.chineseRemainder cop 0 n
  obtain ⟨r,hr⟩:=Nat.modEq_zero_iff_dvd.mp hzero
  exact ⟨r,hr ▸ ht⟩

private theorem phase {H k : ℕ} (good : Realizes H k) :
    3^(H+2)*(17+243*k) ≡ 2^H [MOD 4^H] := by
  obtain ⟨w,z,shape,stop⟩:=good
  have eqn : 3^(H+2)*(17+243*k)=2^H+4^H*z := calc
    3^(H+2)*(17+243*k) = 2^H*(3^(H+2)*w) := by rw [shape]; ring
    _ = 2^H+4^H*z := by rw [stop,Nat.mul_add,Nat.mul_one,←Nat.mul_assoc,←Nat.mul_pow]
  rw [eqn]
  exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl

private theorem same_phase {H k j : ℕ} (x : Realizes H k) (y : Realizes H j) : k ≡ j [MOD 4^H] := by
  have same := (phase x).trans (phase y).symm
  have ca := ((by decide : Nat.Coprime 4 3).pow_left H).pow_right (H+2)
  have eqn := Nat.ModEq.cancel_left_of_coprime ca same
  exact Nat.ModEq.cancel_left_of_coprime ((by decide : Nat.Coprime 4 243).pow_left H)
    (Nat.ModEq.add_left_cancel' 17 eqn)

/-- At each height there is one complete class of the physical index modulo 4^H.
The formulas give the ordinary upper endpoint and its cofactor on the entire class. -/
theorem crt_ray {H : ℕ} (high : 96≤H) :
    ∃ k w z : ℕ, k<4^H ∧ 0<w ∧ w<243*2^H ∧
      (∀ t : ℕ, 17+243*(k+4^H*t)=2^H*(w+243*2^H*t) ∧
        3^(H+2)*(w+243*2^H*t)=1+2^H*(z+243*3^(H+2)*t)) ∧
      (∀ j : ℕ, Realizes H j ↔ j%(4^H)=k) := by
  have cop := (by decide : Nat.Coprime 2 243).pow_left H
  obtain ⟨r3,hr3⟩:=multiplicative_residue _ _ 17 cop
  obtain ⟨r2,hr2⟩:=multiplicative_residue _ _ 1
    (((by decide : Nat.Coprime 3 2).pow_left (H+2)).pow_right H)
  let occupied:=Nat.chineseRemainder cop r2 r3
  let w:=occupied.val
  have w3 : 2^H*w ≡ 17 [MOD 243] := (occupied.property.2.mul_left (2^H)).trans hr3
  have w2 : 3^(H+2)*w ≡ 1 [MOD 2^H] := (occupied.property.1.mul_left (3^(H+2))).trans hr2
  have wb : w<243*2^H := by
    simpa only [w,occupied,Nat.mul_comm] using Nat.chineseRemainder_lt_mul cop r2 r3 (by positivity) (by decide)
  have hb : 17≤2^H := (by decide : 17≤2^96).trans (Nat.pow_le_pow_right (by decide) high)
  have wp : 0<w := by
    by_contra! zero
    change (3^(H+2)*w)%(2^H)=1%(2^H) at w2
    rw [show w=0 by omega,Nat.mul_zero,Nat.zero_mod,Nat.mod_eq_of_lt (by omega : 1<2^H)] at w2
    omega
  obtain ⟨k,hk⟩:= (Nat.modEq_iff_exists_eq_add (hb.trans (Nat.le_mul_of_pos_right _ wp))).mp w3.symm
  obtain ⟨z,hz⟩:= (Nat.modEq_iff_exists_eq_add (show 0<3^(H+2)*w by positivity)).mp w2.symm
  have sq : 2^H*2^H=4^H := by rw [←Nat.mul_pow]
  have kb : k<4^H := by
    have smaller := Nat.mul_lt_mul_of_pos_left wb (show 0<2^H by positivity)
    rw [hk,show 2^H*(243*2^H)=243*(2^H*2^H) by ring,sq] at smaller
    omega
  have shifts (t : ℕ) : 17+243*(k+4^H*t)=2^H*(w+243*2^H*t) ∧
      3^(H+2)*(w+243*2^H*t)=1+2^H*(z+243*3^(H+2)*t) := by
    constructor
    · rw [Nat.mul_add (2^H) w _,hk,←sq]; ring
    · rw [Nat.mul_add,hz,Nat.mul_add]; ring
  have start : Realizes H k := ⟨w,z,hk.symm,hz⟩
  refine ⟨k,w,z,kb,wp,wb,shifts,?_⟩
  intro j
  constructor
  · intro good
    have m := same_phase good start
    change j%(4^H)=k%(4^H) at m
    simpa only [Nat.mod_eq_of_lt kb] using m
  · intro m
    let t:=j/(4^H)
    have coord : j=k+4^H*t := by simpa only [t,m] using (Nat.mod_add_div j (4^H)).symm
    rw [coord]
    exact ⟨_,_,shifts t⟩

/-- All cofactors on the unique occupied physical class close at the unmodified E/S rank. -/
theorem original_every_height {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (step : SourceStep P useAt)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    {H : ℕ} (high : 96≤H) :
    ∃ r : ℕ, r<4^H ∧ (∀ k, Realizes H k ↔ k%(4^H)=r) ∧ ∀ t : ℕ,
      let B:=10+144*(r+4^H*t)
      TriplingAgreementBelowWith (supportRank (OriginalSupport useAt Survives)) P B → Comparison P B := by
  obtain ⟨k,w,z,kb,_,_,all,full⟩:=crt_ray high
  refine ⟨k,kb,full,?_⟩
  intro t
  dsimp only
  intro below
  obtain ⟨shape,stop⟩:=all t
  exact original_interval hp step budget high shape stop below

/-- For this ray H is the exact binary valuation of the original f. -/
theorem odd_cofactor {H w z : ℕ} (high : 1≤H) (stop : 3^(H+2)*w=1+2^H*z) : Odd w := by
  obtain ⟨u,hu⟩ : 2∣2^H := by simpa only [pow_one] using Nat.pow_dvd_pow 2 high
  have odd : Odd (3^(H+2)*w) := ⟨u*z,by rw [stop,hu]; ring⟩
  exact (Nat.odd_mul.mp odd).2

/-- The binary divisibility form closes directly at the same actual sparse rank. -/
theorem original_at_divisibility {P : ℕ → Prop} {useAt : ℕ → ℕ → Prop}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (step : SourceStep P useAt)
    (budget : ∀ n c, useAt n c → 0<c ∧ c%9=1 ∧ c<196609*n)
    {H w k : ℕ} (high : 96≤H) (shape : 17+243*k=2^H*w) (divides : 2^H∣3^(H+2)*w-1)
    (below : TriplingAgreementBelowWith (supportRank (OriginalSupport useAt Survives)) P (10+144*k)) :
    Comparison P (10+144*k) := by
  obtain ⟨z,hz⟩:=divides
  have positive : 0<w := by by_contra! hz; rw [show w=0 by omega,Nat.mul_zero] at shape; omega
  have pos : 0<3^(H+2)*w := by positivity
  exact original_interval hp step budget high shape (by omega : 3^(H+2)*w=1+2^H*z) below

/-- Any further ternary class of the physical index occupies a full subprogression. -/
theorem ternary_refinement {H : ℕ} (high : 96≤H) (e r : ℕ) :
    ∃ b : ℕ, b<4^H*3^e ∧ ∀ t : ℕ, let k:=b+(4^H*3^e)*t
      k ≡ r [MOD 3^e] ∧ Realizes H k := by
  obtain ⟨k,_,_,kb,_,_,_,full⟩:=crt_ray high
  have cop := ((by decide : Nat.Coprime 4 3).pow_left H).pow_right e
  let occupied:=Nat.chineseRemainder cop k r
  refine ⟨occupied.val,Nat.chineseRemainder_lt_mul cop k r (by positivity) (by positivity),?_⟩
  intro t
  let j:=occupied.val+(4^H*3^e)*t
  have same : j ≡ occupied.val [MOD 4^H*3^e] := Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  obtain ⟨binary,ternary⟩ := (Nat.modEq_and_modEq_iff_modEq_mul cop).mpr same
  have modulus := binary.trans occupied.property.1
  change j%(4^H)=k%(4^H) at modulus
  exact ⟨ternary.trans occupied.property.2,(full j).mpr (by simpa only [Nat.mod_eq_of_lt kb] using modulus)⟩

#print axioms odd_cofactor
#print axioms original_at_divisibility
#print axioms ternary_refinement

#print axioms source_of_upper
#print axioms original_of_upper
#print axioms crt_ray
#print axioms original_every_height

#print axioms lower_forty
#print axioms upper_halvings
#print axioms upper_price
#print axioms physical_endpoints
#print axioms source_interval
#print axioms original_interval
end CollatzConjecture.TriplingOneFamilyMixed214Interval
