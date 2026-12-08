import Collatz.Community.Ledger.TriplingJointClock26Width150
import Collatz.Ledger.TriplingChargedMinusOneReturn

namespace CollatzConjecture.TriplingPrunedClockBands
open TriplingAffineRoute

private structure Row where
  prec : ℕ
  v0 : ℕ
  c0 : ℕ
  cs : ℕ
  left : ℕ
  right : ℕ
  num : ℕ
  den : ℕ
  word : String
  deriving Inhabited

private def row (i : Fin 7) : Row := match i.val with
  | 0 => ⟨15,27200299,8059348,8503056,4,1,297,1000,"DIDIIIDIDROOHODDIRHORHHHI"⟩
  | 1 => ⟨14,1642727,2051092,11943936,13,0,125,100,"HHOHHHOHOHHOHODDIIIDDDIIIRHHH"⟩
  | 2 => ⟨14,7995817,35496883,42467328,19,1,445,100,"OOHHOHHHHHOHOHHOHHIDDDIR"⟩
  | 3 => ⟨12,12101,60436,5308416,15,0,5,1,"HHOHHHOHOHHOHHIDDDIRH"⟩
  | 4 => ⟨12,271771,2290483,8957952,12,1,843,100,"OOHHOHHOHHIDDDIDROOHHOHHIDDDDDIIIIDGOHHOHHHOOOHHIDIDDIDIDIDDIIIIGHOOHHHHHHIRHI"⟩
  | 5 => ⟨15,14750513,87311854,169869312,20,0,592,100,"HOOOHHOHOHOHOOHHOHHIDDDIDIIIDDIIDROOOOHODDIIIRHHHII"⟩
  | _ => ⟨15,200803,423091,60466176,10,1,211,100,"OOHHOHHIDDDIDIIIDDIIDROOOOHODDIIIRHHHOOHHHHI"⟩

private def decode (w : String) := w.toList.map fun c => match c with
  | 'D' => 0 | 'H' => 1 | 'O' => 2 | 'I' => 3 | 'G' => 4 | 'R' => 5 | _ => 6

private def valid (i : Fin 7) : Prop :=
  let w := row i
  let m := 2*3^w.prec
  let g := i.val+19
  w.v0 < m ∧ w.v0%2=1 ∧ (1+2^g*w.v0)%3^w.prec=0 ∧
  0<w.c0 ∧ w.c0%9=1 ∧ w.cs%9=0 ∧ light (w.c0,w.cs)=true ∧
  checkIntervalRoute w.c0 w.cs 1 869 (decode w.word)=true ∧
  w.den*w.c0≤w.num*w.v0 ∧ w.den*w.cs≤w.num*m ∧ 0<w.den ∧
  9*w.cs=2^w.left*((9*w.cs)/2^w.left) ∧ m=2^w.right*(m/2^w.right) ∧
  shortcutStep^[w.left] (9*w.c0-1)=shortcutStep^[w.right] w.v0 ∧
  shortcutSlope w.left (9*w.c0-1)*((9*w.cs)/2^w.left)=shortcutSlope w.right w.v0*(m/2^w.right)

private instance (i : Fin 7) : Decidable (valid i) := by unfold valid; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem rows_valid : ∀ i : Fin 7, valid i := by decide +kernel

private theorem label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) (h n : ℕ) :
    P n ↔ P (shortcutStep^[h] n) := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply']; exact ih.trans (hp _)

private theorem grow_ray (h x s k : ℕ) (hs : s=2^h*(s/2^h)) :
    shortcutStep^[h] (x+s*k) = shortcutStep^[h] x+(shortcutSlope h x*(s/2^h))*k := by
  rw [show x+s*k=x+2^h*((s/2^h)*k) by rw [← Nat.mul_assoc, ← hs]]
  rw [shortcutIterate_add_pow]; ring

private theorem unit_form {v g q a : ℕ} (hod : Odd v) (ha : a%2=1)
    (bound : a<2*3^q) (seed : (1+2^g*a)%3^q=0) (div : 3^q ∣ 1+2^g*v) :
    ∃ k, v=a+(2*3^q)*k := by
  have eqn : Nat.ModEq (3^q) (1+2^g*v) (1+2^g*a) :=
    (Nat.modEq_zero_iff_dvd.mpr div).trans (show Nat.ModEq (3^q) 0 (1+2^g*a) from seed.symm)
  have cop : Nat.Coprime (3^q) (2^g) := ((by decide : Nat.Coprime 3 2).pow_left _).pow_right _
  have v3 := Nat.ModEq.cancel_left_of_coprime cop (eqn.add_left_cancel' 1)
  have v2 : Nat.ModEq 2 v a := by change v%2=a%2; rw [ha,Nat.odd_iff.mp hod]
  have full := (Nat.modEq_and_modEq_iff_modEq_mul ((by decide : Nat.Coprime 2 3).pow_right q)).mp ⟨v2,v3⟩
  change v%(2*3^q)=a%(2*3^q) at full
  have rem : v%(2*3^q)=a := full.trans (Nat.mod_eq_of_lt bound)
  exact ⟨v/(2*3^q),by rw [← rem]; exact (Nat.mod_add_div _ _).symm⟩

private theorem afford_ray {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) (i : Fin 7) {v B : ℕ}
    (hod : Odd v) (div : 3^(row i).prec ∣ 1+2^(i.val+19)*v)
    (budget : (row i).num*v < (row i).den*B)
    (below : TriplingAgreementBelowWith W P B) : P v ↔ P 1 := by
  let w := row i
  let m := 2*3^w.prec
  obtain ⟨bound,par,seed,pos,res,sm,lightC,walk,b0,b1,denpos,sl,sr,cross,grade⟩ := rows_valid i
  obtain ⟨k,hv⟩ := unit_form hod par bound seed div
  change v=w.v0+m*k at hv
  let c := w.c0+w.cs*k
  change w.den*w.cs ≤ w.num*m at b1
  change 0 < w.c0 at pos
  have pc : w.den*c≤w.num*(w.v0+m*k) := by
    dsimp only [c]; rw [Nat.mul_add,Nat.mul_add]
    exact Nat.add_le_add b0 (by simpa only [←Nat.mul_assoc] using Nat.mul_le_mul_right k b1)
  have cheap : c<B := lt_of_not_ge (fun h => (pc.trans_lt (hv ▸ budget)).not_ge (Nat.mul_le_mul_left _ h))
  have pw := light_sound hw lightC k
  change W c ≤ c at pw
  have rank := (extendedTriplingWeight_ge B).trans (hw.1 B)
  have gate := below c (by dsimp only [c]; omega)
    (by dsimp only [c]; rw [Nat.add_mod,Nat.mul_mod,sm,zero_mul,Nat.zero_mod,Nat.add_zero,res])
    (pw.trans_lt (cheap.trans_le rank))
  have hmeet : shortcutStep^[w.left] (9*c-1) = shortcutStep^[w.right] v := by
    have base : 9*c-1=(9*w.c0-1)+(9*w.cs)*k := by
      dsimp only [c]; rw [Nat.mul_add,← Nat.mul_assoc]; omega
    rw [base,hv,grow_ray _ _ _ _ sl,grow_ray _ _ _ _ sr,cross,grade]
  have earlier : TriplingAgreementBelowWith W P c := fun x hx hc cost =>
    below x hx hc (cost.trans_le (pw.trans (cheap.le.trans rank)))
  obtain ⟨y,hy,py,hpy⟩ := interval_route_sound hp hw walk k (by simpa using earlier)
  have a := label hp w.right v
  rw [← hmeet] at a
  exact a.trans ((label hp w.left (9*c-1)).symm.trans (gate.symm.trans (hpy.trans
    (TriplingDescentWords.initial_interval hp hw below hy (by simp only [one_mul] at py; exact py.trans (cheap.trans_le rank))))))

/-- Largest depth certified by the indicated exact clock and phase. -/
def depthCap (g offset : ℕ) : ℕ := match g, offset with
  | 19,2 => 30 | 19,3 => 27
  | 20,2 => 28 | 20,3 => 25
  | 21,2 => 26 | 21,3 => 24
  | 22,2 => 28 | 22,3 => 25
  | 23,2 => 28 | 23,3 => 25
  | 24,2 => 31 | 24,3 => 28
  | 25,2 => 35 | 25,3 => 32
  | _,_ => 0

private theorem budget_data : ∀ (i : Fin 7) (d : Fin 40) (j : Fin 2),
    let w := row i
    let g := i.val+19
    let D := d.val+2+j.val
    (g=19 → 15≤D) → (g=20 → 14≤D) → d.val≤depthCap g (2+j.val) →
      (D<w.prec → 869*3^D≤2^(d.val+g)) ∧
      w.num*3^D ≤ w.den*2^(d.val+g) := by decide +kernel

/-- Pay both labels for every depth from ten through the two phase cutoffs.
Only the exact oddness of the upper cofactor and the parent induction hypothesis are used. -/
theorem high_depth_agreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {d D g u v : ℕ}
    (glo : 19≤g) (ghi : g≤25) (dlo : 10≤d) (dhi : d≤39) (hod : Odd v)
    (early19 : g=19 → 15≤D) (early20 : g=20 → 14≤D)
    (phase : D=d+2 ∨ D=d+3) (cap : d≤depthCap g (D-d))
    (shape : 3^D*u=1+2^g*v) (below : TriplingAgreementBelowWith W P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  let i : Fin 7 := ⟨g-19,by omega⟩
  let j : Fin 2 := ⟨D-(d+2),by omega⟩
  have gi : i.val+19=g := by dsimp [i]; omega
  have dj : d+2+j.val=D := by dsimp [j]; omega
  have jo : 2+j.val=D-d := by omega
  have bounds := budget_data i ⟨d,by omega⟩ j
  dsimp only at bounds
  rw [gi,dj,jo] at bounds
  obtain ⟨short,scale⟩ := bounds early19 early20 cap
  by_cases low : D<(row i).prec
  · exact TriplingPricedClockReturn.agreement_of_budget hp hw dlo (by omega) hod.pos phase shape (short low) below
  have dvd : 3^(row i).prec ∣ 1+2^(i.val+19)*v := by
    rw [gi,←shape]; exact (Nat.pow_dvd_pow 3 (by omega)).trans (dvd_mul_right _ _)
  let w := row i
  have hu : 0<u := by by_contra! z; simp [show u=0 by omega] at shape; omega
  have pos : 0<w.den := (rows_valid i).2.2.2.2.2.2.2.2.2.2.1
  have budget : w.num*v<w.den*(2^d*u) := by
    have bound := Nat.mul_le_mul_right v scale
    have lt' : 2^g*v<3^D*u := by omega
    have px : 0<w.den*2^d := by positivity
    have strict := Nat.mul_lt_mul_of_pos_left lt' px
    apply (Nat.mul_lt_mul_left (by positivity : 0<(3:ℕ)^D)).mp
    calc
      3^D*(w.num*v) = (w.num*3^D)*v := by ring
      _ ≤ (w.den*2^(d+g))*v := bound
      _ = (w.den*2^d)*(2^g*v) := by rw [pow_add]; ring
      _ < (w.den*2^d)*(3^D*u) := strict
      _ = 3^D*(w.den*(2^d*u)) := by ring
  have upper := afford_ray hp hw i hod dvd budget below
  have rank := (extendedTriplingWeight_ge _).trans (hw.1 (2^d*u))
  have lower := TriplingDescentWords.initial_interval hp hw below hu
    ((Nat.mul_lt_mul_of_pos_right ((by decide : 869<2^10).trans_le
      (Nat.pow_le_pow_right (by decide) dlo)) hu).trans_le rank)
  have start := label hp d (2^d*u)
  rw [shortcutFork_halvings] at start
  exact start.trans (lower.trans (upper.symm.trans
    ((triplingUpperHalving_upperLabel hp hu (by omega) phase shape).symm)))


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

private theorem lower_data : ∀ (i : Fin 10) (j : Fin 2), i.val≠0 ∨ j.val=1 →
    let d := i.val
    let D := d+2+j.val
    let w := lowerRow d (2+j.val)
    w.1<2^22*9 ∧ (2^d*w.1)%9=1 ∧ (3^D*w.1)%2^22=1 ∧
      checkIntervalRoute w.1 (2^22*9) (2^d) 869 (decode w.2)=true ∧
      869*3^D≤2^(d+22) := by decide +kernel

/-- All shallow families at clock at least 22, except depth zero with phase two. -/
theorem shallow_agreement {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W) {d D g u v : ℕ}
    (hg : 22≤g) (hd : d≤9) (hod : Odd v) (adm : (2^d*u)%9=1)
    (nontriv : d≠0 ∨ D=3) (phase : D=d+2 ∨ D=d+3)
    (shape : 3^D*u=1+2^g*v) (below : TriplingAgreementBelowWith W P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  let j : Fin 2 := ⟨D-(d+2),by omega⟩
  have dj : d+2+j.val=D := by dsimp [j]; omega
  let w := lowerRow d (2+j.val)
  have f := lower_data ⟨d,by omega⟩ j (by dsimp only; omega)
  dsimp only at f
  rw [dj] at f
  obtain ⟨small,p9,p2,ready,price⟩ := f
  have bin : Nat.ModEq (2^22) (3^D*u) (3^D*w.1) := by
    change (3^D*u)%2^22=(3^D*w.1)%2^22
    rw [shape,show g=22+(g-22) by omega,pow_add,Nat.mul_assoc,Nat.add_mul_mod_self_left,p2]; decide
  have ter : Nat.ModEq 9 (2^d*u) (2^d*w.1) := adm.trans p9.symm
  have both := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (2^22) 9)).mp
    ⟨bin.cancel_left_of_coprime (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _),
      ter.cancel_left_of_coprime ((by decide : Nat.Coprime 9 2).pow_right _)⟩
  change u%(2^22*9)=w.1%(2^22*9) at both
  have residue : u%(2^22*9)=w.1 := both.trans (Nat.mod_eq_of_lt small)
  let k := u/(2^22*9)
  have eqn : u=w.1+(2^22*9)*k := (Nat.mod_add_div u _).symm.trans
    (congrArg (fun z => z+(2^22*9)*k) residue)
  have hu : 0<u := by by_contra! z; simp [show u=0 by omega] at shape; omega
  have rank := (extendedTriplingWeight_ge _).trans (hw.1 (2^d*u))
  have lo : P u ↔ P 1 := by
    obtain ⟨y,hy,py,path⟩ := interval_route_sound hp hw ready k (eqn ▸ below)
    rw [←eqn] at path py
    exact path.trans (TriplingDescentWords.initial_interval hp hw below hy (py.trans_le rank))
  have scaled : 3^D*(2^d*u)=2^d+2^(d+g)*v := by
    rw [pow_add,show 3^D*(2^d*u)=2^d*(3^D*u) by ring,shape]; ring
  have pp := Nat.mul_le_mul_right v
    (price.trans (Nat.pow_le_pow_right (by decide) (show d+22≤d+g by omega)))
  have high : 869*v<2^d*u := by
    apply (Nat.mul_lt_mul_left (by positivity : 0<(3:ℕ)^D)).mp
    rw [scaled,show 3^D*(869*v)=(869*3^D)*v by ring]
    have : 0<(2:ℕ)^d := by positivity
    omega
  have up := TriplingDescentWords.initial_interval hp hw below hod.pos (high.trans_le rank)
  have start := label hp d (2^d*u)
  rw [shortcutFork_halvings] at start
  exact start.trans (lo.trans (up.symm.trans (triplingUpperHalving_upperLabel hp hu (by omega) phase shape).symm))

/-- Every compatible rank dominating the original shallow-adaptive rank
pays the depth-zero phase-two parent once its upper clock reaches four. -/
theorem zero_phase_two_shallow {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (hW : ∀ n, shallowAdaptiveTriplingWeight n ≤ W n)
    {g u v : ℕ} (hg : 4≤g) (shape : 9*u=1+2^g*v)
    (below : TriplingAgreementBelowWith W P u) : P u ↔ P (9*u-1) := by
  rw [show g=4+(g-4) by omega,pow_add,show (2:ℕ)^4=16 by decide,Nat.mul_assoc] at shape
  have hu : 0<u := by omega
  have residue : u%16=9 := by omega
  have price := hW u
  simp [shallowAdaptiveTriplingWeight,residue] at price
  exact (TriplingDescentWords.initial_interval hp hw below hu (by omega)).trans
    (TriplingDescentWords.initial_interval hp hw below (show 0<9*u-1 by omega) (by omega)).symm

/-- Both phases throughout the stated range at precisely the rank hypotheses
of the original shallow-adaptive weighted induction. -/
theorem agreement_shallowAdaptive {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {W : ℕ → ℕ} (hw : TriplingRaisedWeightCompatible W)
    (hW : ∀ n, shallowAdaptiveTriplingWeight n ≤ W n)
    {d D g u v : ℕ} (glo : 22≤g) (ghi : g≤25) (dhi : d≤39) (hod : Odd v)
    (adm : (2^d*u)%9=1) (phase : D=d+2 ∨ D=d+3)
    (cap : d≤depthCap g (D-d)) (shape : 3^D*u=1+2^g*v)
    (below : TriplingAgreementBelowWith W P (2^d*u)) :
    P (2^d*u) ↔ P (9*(2^d*u)-1) := by
  by_cases high : 10≤d
  · exact high_depth_agreement hp hw (by omega) ghi high dhi hod
      (by omega) (by omega) phase cap shape below
  by_cases regular : d≠0 ∨ D=3
  · exact shallow_agreement hp hw glo (by omega) hod adm regular phase shape below
  obtain ⟨rfl,rfl⟩ : d=0 ∧ D=2 := by omega
  simpa using zero_phase_two_shallow hp hw hW (by omega : 4≤g) (by simpa using shape) (by simpa using below)


/-- At each exact upper clock 22 through 25, it suffices to settle depths
strictly above the cap for that same witness. Lower clocks stay in the callback. -/
theorem collatz_of_pruned_clocks_with {W : ℕ → ℕ}
    (hw : TriplingRaisedWeightCompatible W) (hW : ∀ b, shallowAdaptiveTriplingWeight b ≤ W b)
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      TriplingJointReturnRemaining b →
      (∃ d u g v, TriplingFiniteUpperParameters b d u g v ∧ g < 26 ∧
        (22 ≤ g → depthCap g (triplingFiniteUpperPhase d u - d) < d)) →
      TriplingAgreementBelowWith W ReachesOne b → (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n := by
  have inv (x : ℕ) : ReachesOne x ↔ ReachesOne (shortcutStep x) := by
    rw [reachesOne_iff_shortcut x, reachesOne_iff_shortcut (shortcutStep x)]
    exact (shortcutReachesOne_step_iff x).symm
  apply TriplingUpperCofactorClock.collatz_of_joint_clock_26_width_150 hw hW ?_ n hn
  intro b hb adm uncovered remaining coord below
  obtain ⟨d,u,g,v,s,t,a,z,params,_,hg,_⟩ := coord
  by_cases residual : 22≤g → depthCap g (triplingFiniteUpperPhase d u-d)<d
  · exact hs b hb adm uncovered remaining ⟨d,u,g,v,params,hg,residual⟩ below
  push Not at residual
  have phase : triplingFiniteUpperPhase d u=d+2 ∨ triplingFiniteUpperPhase d u=d+3 := by
    unfold triplingFiniteUpperPhase; split <;> simp
  rw [params.base] at below adm ⊢
  exact agreement_shallowAdaptive inv hw hW residual.1 (by omega) params.depth_le
    params.odd_v adm phase residual.2 params.upper below

/-- The original maximal-rank formulation, with its full joint complement. -/
theorem collatz_of_pruned_clocks
    (hs : ∀ b : ℕ, 0 < b → b % 9 = 1 → ¬ TriplingShallowAdaptiveCovered b →
      TriplingJointReturnRemaining b →
      (∃ d u g v, TriplingFiniteUpperParameters b d u g v ∧ g < 26 ∧
        (22 ≤ g → depthCap g (triplingFiniteUpperPhase d u - d) < d)) →
      TriplingAgreementBelowWith triplingMaximalRaisedWeight ReachesOne b →
      (ReachesOne b ↔ ReachesOne (9*b-1)))
    (n : ℕ) (hn : 0 < n) : ReachesOne n :=
  collatz_of_pruned_clocks_with triplingMaximalRaisedWeight_compatible
    (triplingMaximalRaisedWeight_ge shallowAdaptiveTriplingWeight_compatible) hs n hn

#print axioms collatz_of_pruned_clocks_with
#print axioms collatz_of_pruned_clocks
end CollatzConjecture.TriplingPrunedClockBands
