import Collatz.Community.Ledger.TriplingInitialInterval38
import Collatz.Ledger.TriplingEarlySignedCutoff

namespace CollatzConjecture.TriplingClockThirteenDeepFundedSix
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000

private structure Row where
  d : ℕ
  u : ℕ
  y : ℕ
  s : ℕ
  gate : EarlySignedStep
  left : ℕ
  right : ℕ
  last : ℕ
  donor : ℕ
  oddLength : ℕ
  vFactor : ℕ
  vOffset : ℕ

private def square24 : Row :=
  ⟨24,27531536473,949184458578996041,8105110306037952534,
   ⟨346426900664549374,36,10,0,false,38,36,false⟩,38,36,35,17,30,9,4⟩
private def square38 : Row :=
  ⟨38,20855733217,42457867717246164662807,478598658461235059180166,
   ⟨4299585220853561819134,50,10,0,false,52,50,false⟩,52,50,49,27,40,729,670⟩
private abbrev M := 235092492288
private def B (r : Row) : EarlySignedAffine := ⟨2^r.d*r.u,2^r.d*M⟩
private def upper (r : Row) : EarlySignedAffine :=
  ⟨9*(B r).seed-1,9*(B r).stride⟩
private def low (r : Row) : EarlySignedAffine :=
  ⟨2^r.donor*r.u-1,2^r.donor*M⟩
private def atY (r : Row) : EarlySignedAffine := ⟨r.y,r.s⟩
private def plusSix (r : Row) : EarlySignedAffine := ⟨r.y+6,r.s⟩

private structure Checked (r : Row) : Prop where
  toLeft : earlySignedCheck (B r) (atY r) 0 (r.last,0) (upper r) [r.gate] = true
  toRight : earlySignedCheck (B r) (low r) 0 (0,r.oddLength) (plusSix r) [] = true
  toLower : earlySignedCheck (B r) ⟨r.u,M⟩ 0 (r.d,0) (B r) [] = true
  lowPrice : 38*2^r.donor < 2^r.d
  uPrice : 38 < 2^r.d
  donorPos : 1 < 2^r.donor*r.u
  smallU : r.u < M
  uPos : 0 < r.u
  seed2 : (3^(r.d+2)*r.u)%16384=8193
  seed3 : (2^r.d*r.u)%14348907=10
  gcd2 : Nat.gcd 16384 (3^(r.d+2))=1
  gcd3 : Nat.gcd 14348907 (2^r.d)=1
  vSeed : 3^(r.d+2)*r.u=1+8192*(r.vFactor*r.y+r.vOffset)
  vStride : 3^(r.d+2)*M=8192*(r.vFactor*r.s)
  positiveFactor : 0 < r.vFactor
  residue : r.y%243=236
  stride : r.s%243=0

private theorem c24 : Checked square24 := by constructor <;> decide +kernel
private theorem c38 : Checked square38 := by constructor <;> decide +kernel

private theorem physical {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    (r : Row) (ok : Checked r) {u v : ℕ}
    (trit : (2^r.d*u)%14348907=10) (oddv : Odd v) (shape : 3^(r.d+2)*u=1+8192*v)
    (below : TriplingAgreementBelowWith W P (2^r.d*u)) :
    ∃ y, v=r.vFactor*y+r.vOffset ∧ y%243=236 ∧
      (P (2^r.d*u) ↔ P 1) ∧ (P (9*(2^r.d*u)-1) ↔ P y) ∧ (P (y+6) ↔ P 1) ∧
      ((P (2^r.d*u) ↔ P (9*(2^r.d*u)-1)) ↔ (P y ↔ P (y+6))) := by
  have t2 : 3^(r.d+2)*u ≡ 3^(r.d+2)*r.u [MOD 16384] := by
    change (3^(r.d+2)*u)%16384=(3^(r.d+2)*r.u)%16384
    rw [ok.seed2,shape]
    obtain ⟨w,e⟩ := oddv
    omega
  have t3 : 2^r.d*u ≡ 2^r.d*r.u [MOD 14348907] := trit.trans ok.seed3.symm
  have a := Nat.ModEq.cancel_left_div_gcd (by decide : 0<16384) t2
  have b := Nat.ModEq.cancel_left_div_gcd (by decide : 0<14348907) t3
  rw [ok.gcd2,Nat.div_one] at a
  rw [ok.gcd3,Nat.div_one] at b
  have z := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 14348907 16384)).mp ⟨b,a⟩
  change u%M=r.u%M at z
  rw [Nat.mod_eq_of_lt ok.smallU] at z
  let k := u/M
  have eu : r.u+M*k=u := by rw [←z]; exact Nat.mod_add_div ..
  have be : (B r).value k=2^r.d*u := by
    change 2^r.d*r.u+2^r.d*M*k=2^r.d*u
    rw [←eu]; ring
  have ue : (upper r).value k=9*(2^r.d*u)-1 := by
    change 9*(B r).seed-1+9*(B r).stride*k=9*(2^r.d*u)-1
    rw [←be]
    change 9*(B r).seed-1+9*(B r).stride*k=9*((B r).seed+(B r).stride*k)-1
    have p : 0 < (B r).seed := Nat.mul_pos (by positivity) ok.uPos
    rw [Nat.mul_add,Nat.mul_assoc]; omega
  have native := earlySignedCheck_sound (b:=B r) (start:=upper r) (target:=atY r)
    (x:=0) (finish:=(r.last,0)) (path:=[r.gate]) (bound:=2^r.d*u) hp hw ok.toLeft k be.le below
  have mate := earlySignedCheck_sound (b:=B r) (start:=plusSix r) (target:=low r)
    (x:=0) (finish:=(0,r.oddLength)) (path:=[]) (bound:=2^r.d*u) hp hw ok.toRight k be.le below
  have lower := earlySignedCheck_sound (b:=B r) (start:=B r) (target:=⟨r.u,M⟩)
    (x:=0) (finish:=(r.d,0)) (path:=[]) (bound:=2^r.d*u) hp hw ok.toLower k be.le below
  rw [be] at lower
  change P (2^r.d*u) ↔ P (r.u+M*k) at lower
  rw [eu] at lower
  rw [ue] at native
  let y := r.y+r.s*k
  change P (9*(2^r.d*u)-1) ↔ P y at native
  have mpe : (plusSix r).value k=y+6 := by change r.y+6+r.s*k=(r.y+r.s*k)+6; omega
  rw [mpe] at mate
  have g := (extendedTriplingWeight_ge (2^r.d*u)).trans (hw.1 _)
  have hu : 0<u := eu ▸ (Nat.add_pos_left ok.uPos (M*k))
  have ub := TriplingInitialInterval38.initial_interval hp hw below hu
    ((Nat.mul_lt_mul_of_pos_right ok.uPrice hu).trans_le g)
  have sourcePos : 0 < (low r).value k := by
    change 0 < 2^r.donor*r.u-1+2^r.donor*M*k
    have h := ok.donorPos
    omega
  have sourceLe : (low r).value k ≤ 2^r.donor*u := by
    change 2^r.donor*r.u-1+2^r.donor*M*k ≤ 2^r.donor*u
    rw [←eu,Nat.mul_add,←Nat.mul_assoc]; omega
  have lim : 38*(low r).value k < 2^r.d*u :=
    (Nat.mul_le_mul_left 38 sourceLe).trans_lt (by rw [←Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right ok.lowPrice hu)
  have right := mate.trans (TriplingInitialInterval38.initial_interval hp hw below sourcePos (lim.trans_le g))
  have left := lower.trans ub
  have vs : 3^(r.d+2)*u=1+8192*(r.vFactor*y+r.vOffset) := by
    rw [←eu,Nat.mul_add,←Nat.mul_assoc,ok.vSeed,ok.vStride]
    dsimp [y]; ring
  have vform : v=r.vFactor*y+r.vOffset := by omega
  refine ⟨y,vform,?_,left,native,right,?_⟩
  · simp [y,Nat.add_mod,Nat.mul_mod,ok.residue,ok.stride]
  · exact ⟨fun ab => native.symm.trans (ab.symm.trans (left.trans right.symm)),
           fun yz => left.trans (right.symm.trans (yz.symm.trans native.symm))⟩

/-- On the two exceptional clock-thirteen square progressions the original comparison is
equivalent to a shift by six. The larger shifted endpoint is funded at the original rank. -/
theorem triplingClockThirteenDeepSquareFundedShiftSix
    {P : ℕ → Prop} {W : ℕ → ℕ} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (hw : TriplingRaisedWeightCompatible W) {d u v : ℕ} (depth : d=24 ∨ d=38)
    (trit : (2^d*u)%14348907=10) (oddv : Odd v) (shape : 3^(d+2)*u=1+8192*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) :
    ∃ y, ((d=24 ∧ v=9*y+4) ∨ (d=38 ∧ v=729*y+670)) ∧ y%243=236 ∧
      (P (2^d*u) ↔ P 1) ∧ (P (9*(2^d*u)-1) ↔ P y) ∧ (P (y+6) ↔ P 1) ∧
      ((P (2^d*u) ↔ P (9*(2^d*u)-1)) ↔ (P y ↔ P (y+6))) := by
  rcases depth with rfl|rfl
  · obtain ⟨y,vy,hy,h⟩ := physical hp hw square24 c24 trit oddv shape below
    exact ⟨y,Or.inl ⟨rfl,vy⟩,hy,h⟩
  · obtain ⟨y,vy,hy,h⟩ := physical hp hw square38 c38 trit oddv shape below
    exact ⟨y,Or.inr ⟨rfl,vy⟩,hy,h⟩

#print axioms triplingClockThirteenDeepSquareFundedShiftSix
end CollatzConjecture.TriplingClockThirteenDeepFundedSix
