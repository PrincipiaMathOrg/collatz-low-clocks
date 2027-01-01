import Collatz.Community.Ledger.Row314BoardM331ExactPrice
import Collatz.Community.Ledger.Row314M331MiddleDonor
import Collatz.Community.Ledger.Row314Shared54Source
import Collatz.Community.Ledger.Row314VolunteerAffineByteReplay
import Collatz.Community.Ledger.Row314Exact29Crest1865

namespace CollatzConjecture.Row314T31OddEntry

open Function
open Row314BoardPrefixRepresentatives (buyer markedIndex)
open Row314M331MiddleDonor (issuer owner stock parent_issuer owner_budget)
open Row314VolunteerAffineByteReplay (replay replay_sound)
open Row314SmallerTransfers (Meets)

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

/-- Apply the hosted Crest1865 normalization and six-step exit to the chosen phase. -/
theorem odd_entry (j v : ℕ) (pos : 0 < v) (phase : (3^j*v)%256=185) :
    shortcutStep^[j+8] (2^j*v-1) = shortcutStep^[j+8] (3*(2^j*v-1)+2) := by
  let n := (3^j*v)/256
  have rep : 3^j*v=4*(46+64*n)+1 := by dsimp [n]; omega
  obtain ⟨l,r⟩ := Row314Exact29Crest1865.normalize j v (46+64*n) pos rep
  have pos' := Nat.mul_pos (Nat.two_pow_pos j) pos
  rw [show 3*(2^j*v-1)+2 = 3*(2^j*v)-1 by omega,show j+8=6+(j+2) by omega]
  simp only [iterate_add_apply shortcutStep 6 (j+2),l,r]
  exact Row314Exact29Crest1865.six n

abbrev Form := ℕ × ℕ
private def atN (p : Form) (k : ℕ) := p.1+p.2*k
private def upper (p : Form) : Form := (9*p.1-1,9*p.2)
private def larger (p : Form) : Form := (3*p.1+2,3*p.2)
private theorem upper_at (p : Form) (pos : 0 < p.1) (k : ℕ) :
    9*atN p k-1 = atN (upper p) k := by
  change 9*(p.1+p.2*k)-1 = (9*p.1-1)+(9*p.2)*k
  rw [Nat.mul_add, ← Nat.mul_assoc]
  omega
private theorem larger_at (p : Form) (k : ℕ) : atN (larger p) k = 3*atN p k+2 := by
  dsimp [atN,larger]
  ring

/-- `false` is b41472_12772[0] and `true` is b41472_1714[9]. -/
structure Profile where
  s : Form
  d : Form
  u : Form
  lower : Form
  clock : ℕ
  slot : Form

def profile : Bool → Profile
  | false => ⟨(830,6561),(10509228222173712946,83010348331692982272),
      (78198330916232,617673396283947),(965411492795,7625597484987),63,(1579979314,1207959552)⟩
  | true => ⟨(9204,19683),(715516795769884957518130,1530046740449765049237504),
      (2599659931240592,5559060566555523),(10698189017453,22876792454961),74,(1420330314034,695784701952)⟩

def parameter (b : Bool) (k : ℕ) := atN (profile b).s k
def smallHead (b : Bool) (k : ℕ) := atN (profile b).u k
private def src (c : Profile) : Form := (owner c.s.1,36691771392*c.s.2)
private theorem src_at (b : Bool) (k : ℕ) : owner (parameter b k) = atN (src (profile b)) k := by
  simp only [Row314M331MiddleDonor.owner,parameter,src,atN,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

private def upperS (b : Bool) (c : Profile) := if b then c.u else larger c.u
private def upperD (b : Bool) (c : Profile) := if b then larger c.u else c.u
private def Good (b : Bool) (c : Profile) : Prop :=
  0 < (src c).1 ∧ 0 < c.d.1 ∧ c.d.1%9=1 ∧ c.d.2%9=0 ∧
  c.d.1 < 2^65*(src c).1 ∧ c.d.2 ≤ 2^65*(src c).2 ∧
  c.d.1%2304=2098 ∧ c.d.2%2304=0 ∧ c.d.1%2304≠1522 ∧
  c.d.1%4608≠370 ∧ c.d.2%4608=0 ∧ c.d.1%9216≠2674 ∧ c.d.2%9216=0 ∧
  c.d.1%9437184≠6010930 ∧ c.d.2%9437184=0 ∧
  c.d.1%c.slot.2=c.slot.1%c.slot.2 ∧ c.d.2%c.slot.2=0 ∧
  replay 24 (src c).1 (src c).2 = some c.lower ∧ replay c.clock c.d.1 c.d.2 = some c.lower ∧
  replay 24 (upper (src c)).1 (upper (src c)).2 = some (upperS b c) ∧
  replay c.clock (upper c.d).1 (upper c.d).2 = some (upperD b c)
private instance (b : Bool) (c : Profile) : Decidable (Good b c) := by unfold Good; infer_instance
private theorem profiles_ok (b : Bool) : Good b (profile b) := by cases b <;> decide +kernel

private theorem fixed_mod (p : Form) (k m : ℕ) (h : p.2%m=0) : (atN p k)%m=p.1%m := by
  unfold atN
  rw [Nat.add_mod,Nat.mul_mod,h]
  simp
private theorem fee (b : Bool) (x : ℕ) (live : x%2304=2098)
    (small : ¬Row314OwnThreeFourFive.Raised x)
    (slot : x%(profile b).slot.2=(profile b).slot.1%(profile b).slot.2) : stock x = x := by
  apply Row314Shared54Coupons.priced live small
  apply Or.inl
  apply Or.inr
  apply Or.inl
  cases b with
  | false => exact ⟨Row314JointInterior.b41472_12772,.b41472_12772Path,
      Row314JointInterior.b41472_12772[0]'(by decide +kernel),List.getElem_mem (by decide +kernel),slot⟩
  | true => exact ⟨Row314JointInterior.b41472_1714,.b41472_1714Path,
      Row314JointInterior.b41472_1714[9]'(by decide +kernel),List.getElem_mem (by decide +kernel),slot⟩

private theorem aff (h : ℕ) (p q : Form) (ok : replay h p.1 p.2=some q) (k : ℕ) :
    shortcutStep^[h] (atN p k)=atN q k := replay_sound h _ _ _ _ ok k

/-- A meeting at the smaller and larger upper ports buys the issuer using its designated donor. -/
theorem paid_of_meet (b : Bool) (k : ℕ) (hit : Meets (smallHead b k) (3*smallHead b k+2)) : Row314CommonRank.Paid stock (issuer (parameter b k)) := by
  let c := profile b
  obtain ⟨sp,dp,d1,d9,first,rate,live,m2304,x2304,x4608,m4608,x9216,m9216,x9437,m9437,slot,ms,sl,dl,su,du⟩ := profiles_ok b
  have small : ¬Row314OwnThreeFourFive.Raised (atN c.d k) := by
    unfold Row314OwnThreeFourFive.Raised
    rw [fixed_mod _ _ _ m2304,fixed_mod _ _ _ m4608,fixed_mod _ _ _ m9216,fixed_mod _ _ _ m9437]
    tauto
  have fee1 := fee b (atN c.d k) ((fixed_mod _ _ _ m2304).trans live) small ((fixed_mod _ _ _ ms).trans slot)
  have budget : stock (atN c.d k) < stock (owner (parameter b k)) := by
    rw [fee1]
    apply Nat.lt_of_lt_of_le _ (owner_budget _)
    rw [src_at]
    change c.d.1+c.d.2*k < 2^65*((src c).1+(src c).2*k)
    rw [Nat.mul_add,← Nat.mul_assoc]
    exact Nat.add_lt_add_of_lt_of_le first (Nat.mul_le_mul_right k rate)
  obtain ⟨h1,h2,merged⟩ := hit
  have terminals : Meets (atN (upperS b c) k) (atN (upperD b c) k) := by
    cases b with
    | false =>
      refine ⟨h2,h1,?_⟩
      change shortcutStep^[h2] (atN (larger (profile false).u) k) = shortcutStep^[h1] (atN (profile false).u k)
      rw [larger_at]
      exact merged.symm
    | true =>
      refine ⟨h1,h2,?_⟩
      change shortcutStep^[h1] (atN (profile true).u k) = shortcutStep^[h2] (atN (larger (profile true).u) k)
      rw [larger_at]
      exact merged
  obtain ⟨hs,hd,meet⟩ := terminals
  apply Or.inr
  apply Or.inr
  apply Or.inl
  rw [parent_issuer]
  refine ⟨atN c.d k,Nat.add_pos_left dp _,(fixed_mod _ _ _ d9).trans d1,budget,
      ⟨24,c.clock,?_⟩,⟨hs+24,hd+c.clock,?_⟩⟩
  · rw [src_at]
    exact (aff 24 _ _ sl k).trans (aff c.clock _ _ dl k).symm
  · rw [src_at,upper_at _ sp,upper_at _ dp,iterate_add_apply shortcutStep hs 24,
        iterate_add_apply shortcutStep hd c.clock,aff _ _ _ su k,aff _ _ _ du k]
    exact meet

/-- The general T3.1 consumer for any normalized exit, with independent clocks on its two arms. -/
theorem original_of_normalized (b : Bool) (k j v z : ℕ) (pos : 0 < v)
    (entry : smallHead b k+1=2^j*v) (phase : 3^j*v=4*z+1) (hit : Meets z (9*z+2))
    {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P (buyer (markedIndex (parameter b k)))) :
    ThreeLowPairRank.Q P (buyer (markedIndex (parameter b k))) := by
  obtain ⟨lo,hi⟩ := Row314Exact29Crest1865.normalize j v z pos phase
  rw [← entry] at lo hi
  have lt : smallHead b k+1-1=smallHead b k := by omega
  have ht : 3*(smallHead b k+1)-1=3*smallHead b k+2 := by omega
  rw [lt] at lo
  rw [ht] at hi
  obtain ⟨a,e,joined⟩ := hit
  apply Row314BoardM331ExactPrice.physical inv _ (Or.inl (paid_of_meet b k ?_)) below
  refine ⟨a+(j+2),e+(j+2),?_⟩
  rw [iterate_add_apply shortcutStep a (j+2),iterate_add_apply shortcutStep e (j+2),lo,hi]
  exact joined

theorem paid (b : Bool) (k j v : ℕ) (pos : 0 < v) (entry : smallHead b k+1=2^j*v)
    (phase : (3^j*v)%256=185) : Row314CommonRank.Paid stock (issuer (parameter b k)) := by
  apply paid_of_meet
  have ueq : smallHead b k=2^j*v-1 := by omega
  exact ⟨j+8,j+8,by rw [ueq]; exact odd_entry j v pos phase⟩

theorem original (b : Bool) (k j v : ℕ) (pos : 0 < v) (entry : smallHead b k+1=2^j*v)
    (phase : (3^j*v)%256=185) {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P (buyer (markedIndex (parameter b k)))) :
    ThreeLowPairRank.Q P (buyer (markedIndex (parameter b k))) :=
  Row314BoardM331ExactPrice.physical inv _ (Or.inl (paid b k j v pos entry phase)) below

private theorem phase_add (j v t : ℕ) (phase : (3^j*v)%256=185) :
    (3^j*(v+256*t))%256=185 := by
  have mul : 3^j*(v+256*t)=3^j*v+256*(3^j*t) := by ring
  rw [mul]
  omega

/-- A checked starting phase persists along the whole dyadic progression in either native ray. -/
theorem paid_lifts (b : Bool) (k j v : ℕ) (pos : 0 < v) (entry : smallHead b k+1=2^j*v)
    (phase : (3^j*v)%256=185) (n : ℕ) :
    Row314CommonRank.Paid stock (issuer (parameter b (k+2^(j+8)*n))) := by
  let t := (profile b).u.2*n
  apply paid b _ j (v+256*t) (by omega) _ (phase_add j v t phase)
  calc
    smallHead b (k+2^(j+8)*n)+1 = (smallHead b k+1)+2^j*(256*t) := by
      simp only [smallHead,atN,t,pow_add]
      ring
    _ = 2^j*(v+256*t) := by rw [entry]; ring

/-- Solve a binary congruence with an odd affine stride, keeping a nonnegative quotient. -/
private theorem lift_binary (a d target : ℕ) (positive : 0 < d) (odd : d%2=1) (h : ℕ) :
    ∃ k q : ℕ, a+d*k=target+2^h*q := by
  induction h with
  | zero =>
    refine ⟨target,a+d*target-target,?_⟩
    have bound : 1*target ≤ d*target := Nat.mul_le_mul_right target positive
    simp only [pow_zero,one_mul] at *
    omega
  | succ h ih =>
    obtain ⟨k,q,eqn⟩ := ih
    by_cases even : q%2=0
    · refine ⟨k,q/2,?_⟩
      have divided : q=2*(q/2) := by omega
      calc
        _ = target+2^h*q := eqn
        _ = _ := by simpa only [pow_succ,Nat.mul_assoc] using congrArg (fun z => target+2^h*z) divided
    · refine ⟨k+2^h,(q+d)/2,?_⟩
      have divided : q+d=2*((q+d)/2) := by omega
      calc
        _ = (a+d*k)+2^h*d := by ring
        _ = target+2^h*(q+d) := by rw [eqn]; ring
        _ = _ := by simpa only [pow_succ,Nat.mul_assoc] using congrArg (fun z => target+2^h*z) divided

private theorem unit_phase (j : ℕ) : (3^j*(185*171^j))%256=185 := by
  have un : ∀ i : ℕ, 513^i%256=1 := by
    intro i
    induction i with
    | zero => decide
    | succ i ih => rw [pow_succ,Nat.mul_mod,ih] <;> decide
  have product : 3^j*(185*171^j)=185*513^j := by
    rw [show (513:ℕ) = 3*171 by decide,mul_pow]
    ring
  rw [product,Nat.mul_mod,un j] <;> decide

/-- Both actual registered buyers have an infinite paid progression at every run length. -/
theorem every_length (b : Bool) (j : ℕ) : ∃ k : ℕ, ∀ n : ℕ,
    Row314CommonRank.Paid stock (issuer (parameter b (k+2^(j+8)*n))) := by
  have dp : 0 < (profile b).u.2 := by cases b <;> decide
  have odd : (profile b).u.2%2=1 := by cases b <;> decide
  let z := 185*171^j
  have zp : 0 < z := by dsimp [z]; positivity
  obtain ⟨k,q,eqn⟩ := lift_binary ((profile b).u.1+1) _ (2^j*z) dp odd (j+8)
  refine ⟨k,paid_lifts b k j (z+256*q) (by omega) ?_ (phase_add j z q (unit_phase j))⟩
  calc
    _ = ((profile b).u.1+1)+(profile b).u.2*k := by dsimp [smallHead,atN]; ring
    _ = 2^j*z+2^(j+8)*q := eqn
    _ = _ := by rw [pow_add]; ring

/-- The actual original Q on an infinite progression at each length, with its own Below. -/
theorem every_length_original (b : Bool) (j : ℕ) : ∃ k : ℕ, ∀ (n : ℕ) (P : ℕ → Prop),
    (∀ x, P x ↔ P (shortcutStep x)) →
    Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P
      (buyer (markedIndex (parameter b (k+2^(j+8)*n)))) →
    ThreeLowPairRank.Q P (buyer (markedIndex (parameter b (k+2^(j+8)*n)))) := by
  obtain ⟨k,rights⟩ := every_length b j
  exact ⟨k,fun n _ inv below => Row314BoardM331ExactPrice.physical inv _ (Or.inl (rights n)) below⟩

/-- Least profile indices for the 206 reported cylinders, for which j+8 ≤ 128. -/
def seed (b : Bool) (j : ℕ) : ℕ :=
  let inv128 := if b then 179587290490120445758986148060174134059 else 255156146727330157977376902814494360707
  ((2^j*((185*171^j)%256)+2^128-((profile b).u.1+1))*inv128)%2^(j+8)
private def startV (b : Bool) (j : ℕ) := (smallHead b (seed b j)+1)/2^j
private def SeedOK (b : Bool) (j : ℕ) : Prop :=
  0 < startV b j ∧ smallHead b (seed b j)+1=2^j*startV b j ∧ (3^j*startV b j)%256=185
private instance (b : Bool) (j : ℕ) : Decidable (SeedOK b j) := by unfold SeedOK; infer_instance
private theorem seeds_ok : ∀ i : Fin 103, ∀ b : Bool, SeedOK b (18+i.val) := by decide +kernel

/-- A named original Q on both signs' reported cells, at every natural lift. -/
theorem original206 (b : Bool) (i : Fin 103) (n : ℕ) {P : ℕ → Prop}
    (inv : ∀ x, P x ↔ P (shortcutStep x))
    (below : Row314CommonRank.Below Row314CrossedFloorBatchCriterion.weight P
      (buyer (markedIndex (parameter b (seed b (18+i.val)+2^(18+i.val+8)*n))))) :
    ThreeLowPairRank.Q P (buyer (markedIndex (parameter b (seed b (18+i.val)+2^(18+i.val+8)*n)))) := by
  obtain ⟨pos,entrance,phase⟩ := seeds_ok i b
  exact Row314BoardM331ExactPrice.physical inv _ (Or.inl (paid_lifts b _ _ _ pos entrance phase n)) below

#print axioms paid_of_meet
#print axioms original_of_normalized
#print axioms odd_entry
#print axioms paid
#print axioms original
#print axioms paid_lifts
#print axioms every_length
#print axioms every_length_original
#print axioms original206

end CollatzConjecture.Row314T31OddEntry
