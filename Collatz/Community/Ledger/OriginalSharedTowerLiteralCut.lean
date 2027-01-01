import Collatz.Community.Ledger.OriginalFourthUpperPartner
import Collatz.Community.Ledger.OriginalTransientUpperCyclePrice

/-! # Affordable arrivals at the two initial endpoints from one ternary address

The numerator `8192*P+25` supplies two expanding ordinary cycles followed
by thirteen ordinary steps. At 326 ternary digits the first route reaches
`P` inside its binary horizon. At 1914 digits the second reaches `9*P-1`
inside the same horizon. Both donors satisfy the original fee.
-/
namespace CollatzConjecture.OriginalSharedTowerLiteralCut

open Function
open private lift_at from Collatz.Community.Ledger.OriginalFourthUpperPartner
open TriplingShortAncestorResidual (search search_iff)
open TriplingFullHorizonResidual (Residual4)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 14000
set_option exponentiation.threshold 4200

def mass (P : ℕ) := 8192*P+25
def lowerDonor (P : ℕ) := 8^162*(mass P/3^326)-5
def upperDonor (P : ℕ) := 2048^273*(mass P/3^1914)-37

private theorem center_mod {P q r : ℕ} (cop : Nat.Coprime q 8192) (div : q ∣ mass P)
    (base : 0 ≡ mass r [MOD q]) : P ≡ r [MOD q] :=
  Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel' 25
    ((Nat.modEq_zero_iff_dvd.mpr div).trans base))

/-- One ordinary physical lap through each of the two signed addresses. -/
theorem laps_one (u : ℕ) (pos : 0<u) :
    T^[3] (8*u-5)=9*u-5 ∧ T^[11] (2048*u-37)=2187*u-37 := by
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le pos
  rw [show 8*(1+t)-5=3+8*t by omega,show 9*(1+t)-5=4+9*t by omega,
    show 2048*(1+t)-37=2011+2048*t by omega,show 2187*(1+t)-37=2150+2187*t by omega]
  exact ⟨lift_at (u:=1) (by decide) (by decide +kernel) (by decide +kernel) t,
    lift_at (u:=1) (by decide) (by decide +kernel) (by decide +kernel) t⟩

private theorem repeat_lap {D G e c : ℕ} (dp : 0<D) (gp : 0<G)
    (lap : ∀ u>0, T^[e] (D*u-c)=G*u-c) (k u : ℕ) (pos : 0<u) :
    T^[e*k] (D^k*u-c)=G^k*u-c := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    calc
      _ = T^[e*k] (T^[e] (D*(D^k*u)-c)) := by
        rw [Nat.mul_succ,iterate_add_apply,pow_succ' D,Nat.mul_assoc]
      _ = T^[e*k] (D^k*(G*u)-c) := by rw [lap _ (by positivity),Nat.mul_left_comm G]
      _ = G^k*(G*u)-c := ih _ (by positivity)
      _ = G^(k+1)*u-c := by rw [pow_succ,Nat.mul_assoc]

/-- The final thirteen steps arrive at the initial endpoints themselves. -/
theorem lower_tail {P w : ℕ} (center : 9*w=mass P) : T^[13] (w-5)=P := by
  have address:=center_mod (P:=P) (q:=9) (r:=1) (by decide) ⟨w,center.symm⟩ (by decide)
  have form : P=1+9*(P/9) := by simpa only [show P%9=1 from address] using (Nat.mod_add_div P 9).symm
  have base : w-5=908+8192*(P/9) := by change 9*w=8192*P+25 at center;omega
  exact base ▸ (lift_at (n:=13) (u:=1) (base:=1) (slope:=9) (by decide) (by decide +kernel)
    (by decide +kernel) (P/9)).trans form.symm

theorem upper_tail {P w : ℕ} (center : 27*w=mass P) : T^[13] (w-37)=9*P-1 := by
  have address:=center_mod (P:=P) (q:=27) (r:=10) (by decide) ⟨w,center.symm⟩ (by decide)
  have form : P=10+27*(P/27) := by simpa only [show P%27=10 from address] using (Nat.mod_add_div P 27).symm
  have base : w-37=2998+8192*(P/27) := by change 27*w=8192*P+25 at center;omega
  have last : 89+243*(P/27)=9*P-1 := by omega
  exact base ▸ (lift_at (n:=13) (u:=1) (base:=89) (slope:=243) (by decide) (by decide +kernel)
    (by decide +kernel) (P/27)).trans last

private theorem rate_up {D G M C k j : ℕ} (gain : D ≤ G) (rate : M*D^k ≤ C*G^k) (deep : k≤j) :
    M*D^j ≤ C*G^j := by
  obtain ⟨s,rfl⟩:=Nat.exists_eq_add_of_le deep
  simpa only [pow_add,←Nat.mul_assoc] using Nat.mul_le_mul rate (Nat.pow_le_pow_left gain s)

private theorem rate_iff {D G M C k : ℕ} (gain : D≤G) (before : C*G^k<M*D^k)
    (after : M*D^(k+1)≤C*G^(k+1)) (j : ℕ) : M*D^j≤C*G^j ↔ k+1≤j := by
  constructor
  · intro paid
    by_contra! short
    exact before.not_ge (rate_up gain paid (by omega))
  · exact rate_up gain after

/-- Exact cutoffs for the leading coefficient of the two ordinary donor prices. -/
theorem lap_thresholds (k : ℕ) :
    (196609*8192*8^k ≤ 9*9^k ↔ 162≤k) ∧
    (196609*8192*2048^k ≤ 27*2187^k ↔ 273≤k) :=
  ⟨rate_iff (k:=161) (by decide) (by decide +kernel) (by decide +kernel) k,
   rate_iff (k:=272) (by decide) (by decide +kernel) (by decide +kernel) k⟩

private theorem room {P n bits : ℕ} (div : 3^n ∣ mass P)
    (enough : 8192*2^bits+25 ≤ 3^n) : bits+1 ≤ P.log2+1 := by
  have cap:=Nat.le_of_dvd (show 0 < mass P by unfold mass;omega) div
  have wide : 2^bits ≤ P := by unfold mass at cap;omega
  exact Nat.succ_le_succ ((Nat.le_log2 (by have := (by positivity : 0<(2:ℕ)^bits).trans_le wide;omega)).mpr wide)

private theorem price {P D M u c : ℕ} (power : M*u=mass P)
    (rate : 196609*8192*D ≤ M) : 196609*(D*u-c)≤P := by
  have bound : 8192*(196609*(D*u)) ≤ 8192*P+25 := calc
    _ = (196609*8192*D)*u := by ring
    _ ≤ M*u := Nat.mul_le_mul_right u rate
    _ = _ := power
  exact (Nat.mul_le_mul_left 196609 (Nat.sub_le ..)).trans (by omega : 196609*(D*u)≤P)

/-- Literal lower search already succeeds at ternary depth 326. -/
theorem lower {P : ℕ} (div : 3^326 ∣ mass P) :
    0<lowerDonor P ∧ 196609*lowerDonor P≤P ∧
    504≤P.log2+1 ∧ T^[499] (lowerDonor P)=P := by
  let u:=mass P/3^326
  have eqn : 3^326*u=mass P := Nat.mul_div_cancel' div
  have vp : 0<u := Nat.div_pos (Nat.le_of_dvd (by unfold mass;omega) div) (by positivity)
  have wide:=Nat.le_mul_of_pos_right (8^162) vp
  have center : 9*(9^162*u)=mass P := by rw [←Nat.mul_assoc,show 9*9^162=3^326 by decide +kernel,eqn]
  have march:=repeat_lap (by decide : 0<8) (by decide : 0<9) (fun v h=>(laps_one v h).1) 162 u vp
  change 0<8^162*u-5 ∧ 196609*(8^162*u-5)≤P ∧ _ ∧ T^[499] (8^162*u-5)=P
  refine ⟨Nat.sub_pos_of_lt ((by decide +kernel : 5<8^162).trans_le wide),
    price eqn (by decide +kernel),room (bits:=503) div (by decide +kernel),?_⟩
  rw [show 499=13+3*162 by decide,iterate_add_apply,march,lower_tail center]

/-- Literal upper search succeeds at ternary depth 1914. -/
theorem upper {P : ℕ} (div : 3^1914 ∣ mass P) :
    0<upperDonor P ∧ 196609*upperDonor P≤P ∧
    3021≤P.log2+1 ∧ T^[3016] (upperDonor P)=9*P-1 := by
  let u:=mass P/3^1914
  have eqn : 3^1914*u=mass P := Nat.mul_div_cancel' div
  have vp : 0<u := Nat.div_pos (Nat.le_of_dvd (by unfold mass;omega) div) (by positivity)
  have wide:=Nat.le_mul_of_pos_right (2048^273) vp
  have center : 27*(2187^273*u)=mass P := by rw [←Nat.mul_assoc,show 27*2187^273=3^1914 by decide +kernel,eqn]
  have march:=repeat_lap (by decide : 0<2048) (by decide : 0<2187) (fun v h=>(laps_one v h).2) 273 u vp
  change 0<2048^273*u-37 ∧ 196609*(2048^273*u-37)≤P ∧ _ ∧ T^[3016] (2048^273*u-37)=9*P-1
  refine ⟨Nat.sub_pos_of_lt ((by decide +kernel : 37<2048^273).trans_le wide),
    price eqn (by decide +kernel),room (bits:=3020) div (by decide +kernel),?_⟩
  rw [show 3016=13+11*273 by decide,iterate_add_apply,march,upper_tail center]

/-- Both searches in the original full horizon admit a literal paid witness. -/
theorem searches {P : ℕ} (div : 3^1914 ∣ mass P) :
    search P (P.log2+1) P=true ∧ search P (P.log2+1) (9*P-1)=true := by
  obtain ⟨lp,lc,lt,lh⟩:=lower ((pow_dvd_pow 3 (by decide : 326≤1914)).trans div)
  obtain ⟨up,uc,ut,uh⟩:=upper div
  exact ⟨(search_iff ..).mpr ⟨_,499,lp,lc,by omega,lh⟩,
    (search_iff ..).mpr ⟨_,3016,up,uc,by omega,uh⟩⟩

/-- On the original parent profile the historical fourth residual rejects this address. -/
theorem not_residual {P : ℕ} (phase : P%16=10) (div : 3^1914 ∣ mass P) : ¬Residual4 P := by
  have nine : 9 ∣ mass P := (pow_dvd_pow 3 (by decide : 2≤1914)).trans div
  have tern:=center_mod (r:=10) (by decide) nine (by decide)
  have address : P ≡ 10 [MOD 144] := (Nat.modEq_and_modEq_iff_modEq_mul
    (by decide : Nat.Coprime 16 9)).mp ⟨phase,tern⟩
  have row : 10+144*(P/144)=P := by simpa only [show P%144=10 from address] using Nat.mod_add_div P 144
  obtain ⟨lo,hi⟩:=searches div
  intro residual
  change TriplingFullHorizonResidual.test4 (P/144)=false at residual
  delta TriplingFullHorizonResidual.test4 TriplingFullHorizonResidual.fullPair at residual
  simp only [row,lo,hi,Bool.and_self,Bool.or_true] at residual
  exact (by decide : ¬true=false) residual

/-- Every available common-tower height on an actual residual parent is below 1914. -/
theorem height_bound {P a : ℕ} (phase : P%16=10) (residual : Residual4 P)
    (height : 3^a ∣ mass P) : a<1914 := by
  by_contra! tall
  exact not_residual phase ((pow_dvd_pow 3 tall).trans height) residual

#print axioms lap_thresholds
#print axioms lower
#print axioms upper
#print axioms searches
#print axioms not_residual
end CollatzConjecture.OriginalSharedTowerLiteralCut
