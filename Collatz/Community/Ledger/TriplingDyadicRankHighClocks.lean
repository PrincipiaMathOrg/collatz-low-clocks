import Collatz.Community.Ledger.TriplingDyadicRankInterval
import Collatz.Ledger.TriplingShallowAdaptive

/-! The existing lower-route words of TriplingPrunedClockCaps, checked with
an additional exclusion of multiples of 512 at every comparison purchase.
Together with the new high-depth rank argument, they cover every upper
clock at least twenty-two. No compatibility claim is made for the lifted rank. -/
namespace CollatzConjecture.TriplingDyadicRankHighClocks
open Function TriplingAffineRoute TriplingDyadicRankInterval
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000

private def decode (s : String) : List ℕ := s.toList.map fun c =>
  match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

private def lowerRow (d offset : ℕ) : ℕ × String := match d, offset with
  | 0,3 => ⟨9165331,"OOHHOOHOHOHOHODDIDDIDIRHOHOHOHOHOHOHOHODDIDDIDIIDDIIGHOHHHHHHHODDIDDDDIIRHHOHOHOHOHODDIDDDDIIRHHODDIIGHOHHOHHHODDIDDIDIRHOHOHOHOH"⟩
  | 1,2 => ⟨776723,"OOHHOOHOHOHOHODDIDDIDIRHOROOHODDIRHOOHOHOHOHODDIDDIDIRHI"⟩
  | 1,3 => ⟨31017137,"OHOHHHOHOOHODDIRHOOHOHOHOHODDIDDIDIRHOHOHOHOHODDIDDDDIIIDDIRHOOOHOOOHOHHODDDDIDROOHHIDDDIDIDROOHOHHOHHH"⟩
  | 2,2 => ⟨26822833,"OHOHHHOHOOHOHOHOHOHOHODDIDDIDIIDDIDDIRHOOOOHOHHOHHHODDIDDDDIIRHHODDIIGHOHHOHHIDIDIDIR"⟩
  | 2,3 => ⟨24320059,"OOHOOHHHOOHODDIRHORHI"⟩
  | 3,2 => ⟨3348539,"OOHOOHHHOOHODDIRHORH"⟩
  | 3,3 => ⟨15097193,"OHOOOOHHHHORHOHOOHODDIDDDDIDIRHOHOHHH"⟩
  | 4,2 => ⟨23485801,"OHOOOOHHHHORHI"⟩
  | 4,3 => ⟨14819107,"OOHHHHOHOHOOOHHOHODDIDDDDIDIRHOHOHHHH"⟩
  | 5,2 => ⟨19013411,"OOHHHHOR"⟩
  | 5,3 => ⟨3541601,"OHOHOOOHHHOOOHHIDDDDDIDIIRHHOOHOOHHI"⟩
  | 6,2 => ⟨24513121,"OHOHOOOHHHOOOHHOHODDIDDDDIDIRHOHOHHH"⟩
  | 6,3 => ⟨19355851,"OOHOHHHOOHOOHHOOOOHHIDIIR"⟩
  | 7,2 => ⟨10967243,"OOHOHHHOOHOOHH"⟩
  | 7,3 => ⟨9248153,"OHOOHHOHHI"⟩
  | 8,2 => ⟨5053849,"OHOOHHI"⟩
  | 8,3 => ⟨4480819,"OOHHOHH"⟩
  | 9,2 => ⟨21258035,"II"⟩
  | 9,3 => ⟨33649937,"II"⟩
  | _,_ => ⟨0,""⟩

private theorem lower_data : ∀ (i : Fin 9) (j : Fin 2), i.val≠0 ∨ j.val=1 →
    let d := i.val
    let D := d+2+j.val
    let w := lowerRow d (2+j.val)
    w.1<2^22*9 ∧ (2^d*w.1)%9=1 ∧ (3^D*w.1)%2^22=1 ∧
      checkInterval w.1 (2^22*9) (2^d) 869 (decode w.2)=true ∧
      869*3^D≤2^(d+22) := by decide +kernel

private theorem label {P : ℕ → Prop} (hp : ∀ n,P n ↔ P (shortcutStep n))
    (t a : ℕ) : P a ↔ P (shortcutStep^[t] a) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (hp _)

private theorem shallow_regular {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (oracle : GatePrices V)
    {d D g u v : ℕ} (hg : 22≤g) (hd : d≤8) (hod : Odd v)
    (adm : (2^d*u)%9=1) (nontriv : d≠0 ∨ D=3)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v)
    (rank : 2^d*u≤V (2^d*u)) (below : TriplingAgreementBelowWith V P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  let j : Fin 2 := ⟨D-(d+2),by omega⟩
  have dj : d+2+j.val=D := by dsimp [j];omega
  let w := lowerRow d (2+j.val)
  have f := lower_data ⟨d,by omega⟩ j (by dsimp only;omega)
  dsimp only at f
  rw [dj] at f
  obtain ⟨small,p9,p2,ready,price⟩ := f
  have bin : Nat.ModEq (2^22) (3^D*u) (3^D*w.1) := by
    change (3^D*u)%2^22=(3^D*w.1)%2^22
    rw [shape,show g=22+(g-22) by omega,pow_add,Nat.mul_assoc,Nat.add_mul_mod_self_left,p2]
    decide
  have ter : Nat.ModEq 9 (2^d*u) (2^d*w.1) := adm.trans p9.symm
  have both := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (2^22) 9)).mp
    ⟨bin.cancel_left_of_coprime (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _),
      ter.cancel_left_of_coprime ((by decide : Nat.Coprime 9 2).pow_right _)⟩
  change u%(2^22*9)=w.1%(2^22*9) at both
  have residue : u%(2^22*9)=w.1 := both.trans (Nat.mod_eq_of_lt small)
  let k := u/(2^22*9)
  have eqn : u=w.1+(2^22*9)*k := (Nat.mod_add_div u _).symm.trans
    (congrArg (fun z => z+(2^22*9)*k) residue)
  have hu : 0<u := by by_contra! z;simp [show u=0 by omega] at shape;omega
  have lo : P u ↔ P 1 := by
    have budget : 2^d*(w.1+(2^22*9)*k)≤V (2^d*u) := by rw [←eqn];exact rank
    obtain ⟨y,hy,py,path⟩ := route_sound hp oracle ready k budget below
    rw [←eqn] at path py
    exact path.trans (initial_interval hp oracle below hy (by omega))
  have scaled : 3^D*(2^d*u)=2^d+2^(d+g)*v := by
    rw [pow_add,show 3^D*(2^d*u)=2^d*(3^D*u) by ring,shape];ring
  have pp := Nat.mul_le_mul_right v
    (price.trans (Nat.pow_le_pow_right (by decide) (show d+22≤d+g by omega)))
  have high : 869*v<2^d*u := by
    apply (Nat.mul_lt_mul_left (by positivity : 0<(3:ℕ)^D)).mp
    rw [scaled,show 3^D*(869*v)=(869*3^D)*v by ring]
    have positive : 0<(2:ℕ)^d := by positivity
    omega
  have up := initial_interval hp oracle below hod.pos (show 38*v<V (2^d*u) by omega)
  have start := label hp d (2^d*u)
  rw [shortcutFork_halvings] at start
  exact start.trans (lo.trans (up.symm.trans
    (triplingUpperHalving_upperLabel hp hu (by omega) phase shape).symm))

private theorem zero_phase_two {P : ℕ → Prop} {V : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (oracle : GatePrices V)
    (raised : ∀ n,shallowAdaptiveTriplingWeight n≤V n)
    {g u v : ℕ} (hg : 22≤g) (shape : 9*u=1+2^g*v)
    (below : TriplingAgreementBelowWith V P u) : P u ↔ P (9*u-1) := by
  rw [show g=4+(g-4) by omega,pow_add,show (2:ℕ)^4=16 by decide,Nat.mul_assoc] at shape
  have hu : 0<u := by omega
  have residue : u%16=9 := by omega
  have price := raised u
  simp [shallowAdaptiveTriplingWeight,residue] at price
  exact (initial_interval hp oracle below hu (by omega)).trans
    (initial_interval hp oracle below (show 0<9*u-1 by omega) (by omega)).symm

/-- Every physical upper clock at least twenty-two is resolved under the
modified rank, at the original parent and its original strict-below hypothesis.
There is no upper bound on the depth or on the clock. -/
theorem agreement {P : ℕ → Prop} {base : ℕ → ℕ}
    (hp : ∀ n,P n ↔ P (shortcutStep n)) (hb : TriplingRaisedWeightCompatible base)
    (raised : ∀ n,shallowAdaptiveTriplingWeight n≤base n)
    {d D g u v : ℕ} (hg : 22≤g) (hod : Odd v) (adm : (2^d*u)%9=1)
    (phase : D=d+2 ∨ D=d+3) (shape : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith (weight152 base) P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  have hu : 0<u := by by_contra! z;simp [show u=0 by omega] at shape;omega
  by_cases high : 9≤d
  · apply all_high hp hb (by positivity : 0<2^d*u) _ below
    exact (show (512:ℕ)∣2^d by
      change 2^9∣2^d
      exact Nat.pow_dvd_pow 2 high).trans (dvd_mul_right _ _)
  have oracle := weight152_prices hb
  by_cases regular : d≠0 ∨ D=3
  · apply shallow_regular hp oracle hg (by omega) hod adm regular phase shape _ below
    exact (extendedTriplingWeight_ge _).trans ((hb.1 _).trans (weight152_bounds hb _).1)
  obtain ⟨rfl,rfl⟩ : d=0 ∧ D=2 := by omega
  simp only [pow_zero,one_mul] at adm below ⊢
  exact zero_phase_two hp oracle (fun n => (raised n).trans (weight152_bounds hb n).1)
    hg (by simpa using shape) below

#print axioms agreement
end CollatzConjecture.TriplingDyadicRankHighClocks
