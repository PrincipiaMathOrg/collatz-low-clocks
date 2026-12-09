import Collatz.Community.Ledger.TriplingClockTwentyOneShallowDonors

/-! Source: Alexander Kolpakov, Principia's landed clock-band module (da1390d1a154). -/
namespace CollatzConjecture.TriplingThirtyEightClockBands
open TriplingClockTwentyOneShallowDonors

private structure LowerRow where
  depth : ℕ
  phase : ℕ
  clock : ℕ
  exactClock : Bool
  seed : ℕ
  donor : EarlySignedAffine
  clocks : ℕ × ℕ
private def row (i : Fin 16) : LowerRow := match i.val with
  | 0 => ⟨1,3,25,false,4971027,⟨236197,1594323⟩,(25,0)⟩
  | 1 => ⟨1,4,17,false,84145,⟨4213,6561⟩,(17,0)⟩
  | 2 => ⟨2,4,13,false,2225,⟨199,729⟩,(13,0)⟩
  | 3 => ⟨2,5,21,false,1251387,⟨105706,177147⟩,(21,0)⟩
  | 4 => ⟨3,5,15,false,6203,⟨1243,6561⟩,(15,0)⟩
  | 5 => ⟨3,6,15,false,23913,⟨4789,6561⟩,(15,0)⟩
  | 6 => ⟨4,6,10,false,361,⟨86,243⟩,(10,0)⟩
  | 7 => ⟨4,7,5,false,3,⟨1,9⟩,(5,0)⟩
  | 8 => ⟨5,7,4,false,3,⟨2,9⟩,(4,0)⟩
  | 9 => ⟨5,8,6,false,33,⟨25,48⟩,(2,0)⟩
  | 10 => ⟨1,3,17,true,121363,⟨6075,13122⟩,(18,1)⟩
  | 11 => ⟨1,3,19,true,252435,⟨9477,39366⟩,(20,1)⟩
  | 12 => ⟨1,3,21,true,2873875,⟨121379,177147⟩,(22,0)⟩
  | 13 => ⟨1,3,23,true,13359635,⟨423185,531441⟩,(24,0)⟩
  | 14 => ⟨2,5,17,true,71739,⟨5387,19683⟩,(18,0)⟩
  | _ => ⟨2,5,19,true,727099,⟨40946,59049⟩,(20,0)⟩
/-- Required precision for the two lower-arm donors at each depth below six. -/
def lowerDonorClockFloor (d D : ℕ) : ℕ := match d with
  | 1 => if D=3 then 25 else 17
  | 2 => if D=4 then 13 else 21
  | 3 => 15
  | 4 => if D=6 then 10 else 5
  | _ => if D=7 then 4 else 6

private def LowerRow.modulus (r : LowerRow) := 2^(r.clock + if r.exactClock then 1 else 0)
private def LowerRow.target (r : LowerRow) := if r.exactClock then 1+2^r.clock else 1
private def LowerRow.start (r : LowerRow) : EarlySignedAffine := ⟨r.seed,r.modulus⟩
private def LowerRow.budget (r : LowerRow) : EarlySignedAffine :=
  ⟨2^r.depth*r.seed,2^r.depth*r.modulus⟩
private def LowerRow.route (r : LowerRow) : DonorRoute := ⟨r.donor,[],r.clocks⟩
private def LowerRow.valid (r : LowerRow) : Prop :=
  r.seed<r.modulus ∧ 0<r.modulus ∧ Nat.gcd r.modulus (3^r.phase)=1 ∧
  (3^r.phase*r.seed)%r.modulus=r.target%r.modulus ∧
  checkDonorRoute r.budget r.start 0 r.route=true
private instance (r : LowerRow) : Decidable r.valid := by unfold LowerRow.valid; infer_instance
private theorem validRows : ∀ i, (row i).valid := by decide +kernel

private def LowerRow.applies (r : LowerRow) (g : ℕ) : Prop :=
  if r.exactClock then r.clock=g else r.clock≤g
private instance (r : LowerRow) (g : ℕ) : Decidable (r.applies g) := by
  unfold LowerRow.applies; split <;> infer_instance

private theorem rowCoverage : ∀ d : Fin 5, ∀ off : Fin 2, ∀ g : Fin 26,
    let D := d.val+3+off.val
    lowerDonorClockFloor (d.val+1) D≤g.val ∨ (17≤g.val ∧ g.val%2=1) →
    ∃ i, (row i).depth=d.val+1 ∧ (row i).phase=D ∧ (row i).applies g.val := by decide +kernel
private theorem rowBound : ∀ i, (row i).clock<25 ∨ (row i).exactClock=false := by decide +kernel
private theorem floorBound (d D : ℕ) : lowerDonorClockFloor d D ≤ 25 := by
  unfold lowerDonorClockFloor
  split <;> (try split_ifs) <;> decide

private theorem lowerPaid {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D g u v : ℕ} (hd : 1≤d) (hi : d≤5) (phase : D=d+2 ∨ D=d+3)
    (cover : lowerDonorClockFloor d D ≤ g ∨ (17≤g ∧ Odd g))
    (oddv : Odd v) (physical : 3^D*u=1+2^g*v) (below : TriplingAgreementBelowWith W P (2^d*u)) :
    P u ↔ P 1 := by
  let t : Fin 5 := ⟨d-1,by omega⟩
  let off : Fin 2 := ⟨D-(d+2),by omega⟩
  let k : Fin 26 := ⟨min g 25,by omega⟩
  have td : t.val+1=d := by dsimp [t]; omega
  have tD : t.val+3+off.val=D := by dsimp [t,off]; omega
  have choice := rowCoverage t off k
  dsimp only at choice
  rw [td, tD] at choice
  have coverK : lowerDonorClockFloor d D ≤ k.val ∨ (17≤k.val ∧ k.val%2=1) := by
    rcases cover with a|⟨a,od⟩
    · exact Or.inl (le_min a (floorBound d D))
    · have b := Nat.odd_iff.mp od
      dsimp [k]
      omega
  obtain ⟨i,rd,rD,app⟩ := choice coverK
  obtain ⟨small,mp,gcd,res,ok⟩ := validRows i
  rw [rD] at res gcd
  have hpmod : 3^D*u ≡ (row i).target [MOD (row i).modulus] := by
    rw [physical]
    unfold LowerRow.applies at app
    cases he : (row i).exactClock with
    | false =>
      simp only [he, Bool.false_eq_true, ↓reduceIte] at app
      have cg : (row i).clock ≤ g := app.trans (min_le_left ..)
      obtain ⟨j,cj⟩ := Nat.exists_eq_add_of_le cg
      have e : 1+2^g*v=1+2^(row i).clock*(2^j*v) := by rw [cj,pow_add,Nat.mul_assoc]
      change (1+2^g*v)%(row i).modulus=(row i).target%(row i).modulus
      simp [LowerRow.modulus, LowerRow.target, he, e]
    | true =>
      simp only [he, ↓reduceIte] at app
      have limit : (row i).clock<25 := (rowBound i).resolve_right (by simp [he])
      have cg : g=(row i).clock := by dsimp [k] at app; omega
      obtain ⟨w,hw'⟩ := oddv
      have e : 1+2^g*v=(1+2^(row i).clock)+2^((row i).clock+1)*w := by
        rw [cg, hw', pow_succ]
        ring
      change (1+2^g*v)%(row i).modulus=(row i).target%(row i).modulus
      simp [LowerRow.modulus, LowerRow.target, he, e]
  have hmul : 3^D*u ≡ 3^D*(row i).seed [MOD (row i).modulus] := hpmod.trans res.symm
  have rem := Nat.ModEq.cancel_left_div_gcd mp hmul
  rw [gcd, Nat.div_one] at rem
  change u%(row i).modulus=(row i).seed%(row i).modulus at rem
  rw [Nat.mod_eq_of_lt small] at rem
  have start : (row i).start.value (u/(row i).modulus)=u := by
    change (row i).seed + (row i).modulus*(u/(row i).modulus)=u
    rw [←rem, Nat.mod_add_div]
  have budget : (row i).budget.value (u/(row i).modulus)=2^d*u := by
    simp only [LowerRow.budget, EarlySignedAffine.value, rd, Nat.mul_assoc, ← Nat.mul_add]
    exact congrArg ((2^d)*·) start
  simpa only [start] using triplingAffineIntervalDonor38RouteToOne hp hw ok _ budget.le below

private theorem strip {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (d u : ℕ) :
    P (2^d*u) ↔ P u := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.mul_comm (2^d) 2, Nat.mul_assoc]
    exact (hp _).trans (by simpa [shortcutStep] using ih)

/-- All depths from six upward, and both shallow phases at the stated clock thresholds.
The additional odd clocks 17, 19, 21 and 23 use their next binary digit. -/
theorem triplingThirtyEightIntervalAgreementAcrossUpperClockBands {P : ℕ → Prop} {W : ℕ → ℕ}
    (hp : ∀ n, P n ↔ P (shortcutStep n)) (hw : TriplingRaisedWeightCompatible W)
    {d D g u v : ℕ} (hd : 1≤d) (hg : 2≤g) (phase : D=d+2 ∨ D=d+3)
    (cover : 6≤d ∨ lowerDonorClockFloor d D≤g ∨ (17≤g ∧ Odd g))
    (cap : 38*3^D ≤ 2^(d+g)) (oddv : Odd v) (physical : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) : P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have hu : 0<u := by
    by_contra! h
    rw [show u=0 by omega,mul_zero] at physical
    omega
  have rank := (extendedTriplingWeight_ge _).trans (hw.1 (2^d*u))
  have lo : P u ↔ P 1 := by
    by_cases deep : 6≤d
    · have hpow : 38<2^d := lt_of_lt_of_le (by decide : 38<2^6)
        (Nat.pow_le_pow_right (by decide) deep)
      exact TriplingInitialInterval38.initial_interval hp hw below hu
        ((Nat.mul_lt_mul_of_pos_right hpow hu).trans_le rank)
    · exact lowerPaid hp hw hd (by omega) phase (cover.resolve_left deep) oddv physical below
  have h₁ : 2^g*(38*v) < 38*(3^D*u) := by rw [physical]; ring_nf; omega
  have h₂ := Nat.mul_le_mul_right u cap
  rw [pow_add, Nat.mul_comm (2^d) (2^g), Nat.mul_assoc, Nat.mul_assoc] at h₂
  have pricey : 38*v<2^d*u := Nat.lt_of_mul_lt_mul_left (h₁.trans_le h₂)
  have hi := TriplingInitialInterval38.initial_interval hp hw below oddv.pos (pricey.trans_le rank)
  exact (strip hp d u).trans (lo.trans (hi.symm.trans
    (triplingUpperHalving_upperLabel hp hu hg phase physical).symm))

#print axioms triplingThirtyEightIntervalAgreementAcrossUpperClockBands
end CollatzConjecture.TriplingThirtyEightClockBands
