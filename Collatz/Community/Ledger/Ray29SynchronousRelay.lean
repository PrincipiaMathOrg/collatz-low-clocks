import Collatz.Community.Ledger.CollatzSameClockFirstHit

namespace CollatzConjecture.Ray29SynchronousRelay

set_option maxRecDepth 8192

open CoefficientForms (shortcut)
open CollatzSequentialRay (ray29)
open CollatzSameClockFirstHit (run First)

private theorem commute (h x : Nat) : run h (shortcut x) = shortcut (run h x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg shortcut ih

private theorem step_shift (a z : Nat) :
    shortcut (a + 2*z) = shortcut a + (if a%2=0 then z else 3*z) := by
  unfold shortcut
  by_cases e : a%2=0
  · have ea : (a+2*z)%2=0 := by omega
    rw [ite_eq_left e, ite_eq_left ea, ite_eq_left e]
    omega
  · have ea : (a+2*z)%2≠0 := by omega
    rw [ite_eq_right e, ite_eq_right ea, ite_eq_right e]
    omega

/-- Reduce the intercept and update the slope after one known binary digit. -/
private def trace : Nat → Nat → Nat → Nat × Nat
  | 0, a, p => (a,p)
  | h+1, a, p => trace h (shortcut a) (if a%2=0 then p else 3*p)

private theorem sound (h a p v : Nat) :
    run h (a+2^h*p*v) = (trace h a p).1 + (trace h a p).2*v := by
  induction h generalizing a p with
  | zero =>
    change a + 2^0 * p * v = a + p * v
    simp
  | succ h ih =>
    change shortcut (run h (a+2^(h+1)*p*v)) = _
    rw [← commute, show 2^(h+1)*p*v=2*(2^h*p*v) by rw [Nat.pow_succ]; ac_rfl,
      step_shift]
    by_cases even : a%2=0
    · simpa only [trace, ite_eq_left even] using ih (shortcut a) p
    · have group : 3*(2^h*p*v)=2^h*(3*p)*v := by ac_rfl
      simp only [trace, ite_eq_right even, group]
      exact ih (shortcut a) (3*p)

private theorem run_add (k h x : Nat) : run (k+h) x = run h (run k x) := by
  induction h with
  | zero => rfl
  | succ h ih => exact congrArg shortcut ih


/-- The target and both donors on each positive parameter class modulo three.
    The order of r = 0,1,2 represents n = 1,2,3 mod 3 respectively. -/
private def offset (r a : Fin 3) : Nat :=
  if a.val = 1 then
    if r.val = 0 then 278413 else if r.val = 1 then 269789 else 271440
  else
    if r.val = 0 then 67873 else if r.val = 1 then 331376 else 100155

private def base (r a : Fin 3) : Nat :=
  if a.val = 0 then 2^102*(r.val+1)-90480
  else (2^102*(r.val+1)-offset r a)/3

private def stride (a : Fin 3) : Nat := if a.val = 0 then 3*2^102 else 2^102
private def seed (a : Fin 3) : Nat := if a.val = 0 then 3^12 else 3^11
private def amp (a : Fin 3) : Nat := if a.val = 0 then 3^54 else if a.val = 1 then 3^53 else 3^55
private def index (r a : Fin 3) (v : Nat) := base r a + stride a*v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem controls : ∀ r a : Fin 3,
    trace 126 (ray29 (base r a)) (seed a) = (amp a*(r.val+1)-1,amp a*3) ∧
    2972033482752*stride a=2^126*seed a ∧
    (a.val ≠ 0 → 2*ray29 (base r a)<ray29 (base r 0)) := by decide +kernel

private theorem affine_buyer (r a : Fin 3) (v : Nat) :
    ray29 (index r a v) = ray29 (base r a) + 2^126*seed a*v := by
  unfold index ray29
  rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, (controls r a).2.1]

private theorem frontier (r a : Fin 3) (v : Nat) :
    run 126 (ray29 (index r a v)) + 1 = amp a*(r.val+1+3*v) := by
  rw [affine_buyer, sound, (controls r a).1]
  have ap : 0 < amp a := by unfold amp; split <;> first | decide | split <;> decide
  have pos : 0 < amp a*(r.val+1) := Nat.mul_pos ap (Nat.zero_lt_succ _)
  change (amp a*(r.val+1)-1) + (amp a*3)*v + 1 = _
  rw [Nat.mul_add (amp a) (r.val+1) (3*v), ←Nat.mul_assoc]
  omega

private theorem half (r a : Fin 3) (v : Nat) (ha : a.val ≠ 0) :
    2*ray29 (index r a v)<ray29 (index r 0 v) := by
  rw [affine_buyer, affine_buyer]
  have p := (controls r a).2.2 ha
  have ea : seed a = 3^11 := ite_eq_right ha
  rw [ea]
  change 2*(ray29 (base r a)+2^126*3^11*v) < ray29 (base r 0)+2^126*3^12*v
  have scale : 2^126*3^12*v = 3*(2^126*3^11*v) := by
    rw [show 3^12 = 3*3^11 by decide]; ac_rfl
  rw [scale]
  omega

private theorem odd_step (v : Nat) (positive : 0 < v) : shortcut (2*v-1)=3*v-1 := by
  unfold shortcut
  split <;> omega

private theorem odds (k z : Nat) (positive : 0 < z) :
    run k (2^k*z-1) = 3^k*z-1 := by
  induction k generalizing z with
  | zero => simp [run]
  | succ k ih =>
    change shortcut (run k _) = _
    rw [←commute, show 2^(k+1)*z = 2*(2^k*z) by rw [Nat.pow_succ]; ac_rfl,
        odd_step _ (Nat.mul_pos (Nat.two_pow_pos k) positive),
        show 3*(2^k*z)=2^k*(3*z) by ac_rfl, ih (3*z) (by omega)]
    rw [Nat.pow_succ, Nat.mul_assoc]

private theorem final_pair (v : Nat) (phase : v%4=3) :
    run 2 (v-1)=(3*v-1)/4 ∧ run 2 (3*v-1)=(3*v-1)/4 := by
  change shortcut (shortcut (v-1)) = _ ∧ shortcut (shortcut (3*v-1)) = _
  have ev : (v-1)%2=0 := by omega
  have et : (3*v-1)%2=0 := by omega
  have ov : ((v-1)/2)%2≠0 := by omega
  have et2 : ((3*v-1)/2)%2=0 := by omega
  unfold shortcut
  rw [ite_eq_left ev, ite_eq_left et, ite_eq_right ov, ite_eq_left et2]
  constructor <;> omega

/-- At valuation k a common endpoint above 2 occurs in the lower or upper branch. -/
theorem alternating (k z : Nat) (big : 9 < z) (odd : z%2=1) :
    let w := 2^k*z
    let central := run (k+2) (3*w-1)
    2 < central ∧
      (if (3^k*z)%4=3 then central=run (k+2) (w-1)
       else central=run (k+2) (9*w-1)) := by
  dsimp only
  let m := 3^k*z
  have positive : 0 < 3^k := Nat.pow_pos (by decide)
  have mult : z ≤ m := by
    have hh := Nat.mul_le_mul_right z (show 1 ≤ 3^k from positive)
    simpa only [Nat.one_mul] using hh
  have pOdd : 3^k%2=1 := by
    rw [Nat.pow_mod]
    change 1^k%2=1
    simp
  have mOdd : m%2=1 := by rw [show m=3^k*z from rfl,Nat.mul_mod,pOdd,odd]
  have lo : run k (2^k*z-1)=m-1 := odds k z (by omega)
  have mid : run k (3*(2^k*z)-1)=3*m-1 := by
    rw [show 3*(2^k*z)=2^k*(3*z) by ac_rfl, odds k (3*z) (by omega)]
    change 3^k*(3*z)-1=3*(3^k*z)-1
    ac_rfl
  have hi : run k (9*(2^k*z)-1)=9*m-1 := by
    rw [show 9*(2^k*z)=2^k*(9*z) by ac_rfl, odds k (9*z) (by omega)]
    change 3^k*(9*z)-1=9*(3^k*z)-1
    ac_rfl
  by_cases phase : m%4=3
  · rw [ite_eq_left phase, run_add, run_add, mid, lo]
    obtain ⟨left,right⟩ := final_pair m phase
    omega
  · rw [ite_eq_right phase, run_add, run_add, mid, hi]
    obtain ⟨left,right⟩ := final_pair (3*m) (by omega)
    rw [show 3*(3*m)=9*m by omega] at left right
    omega

/-- The physical buyer on the admitted dyadic sheet. -/
def target (n : Nat) : Nat := 2^102*n-90480

private def residue (n : Nat) : Fin 3 := ⟨(n-1)%3,Nat.mod_lt _ (by decide)⟩

/-- The actual earlier index in each of the six positive lifts. -/
def donor (n : Nat) (upper : Bool) : Nat :=
  index (residue n) (if upper then 2 else 1) ((n-1)/3)

private theorem split_n (n : Nat) (pos : 0<n) : (residue n).val+1+3*((n-1)/3)=n := by
  change (n-1)%3+1+3*((n-1)/3)=n
  omega

/-- The positive numerator to subtract before division by three. -/
def deduction (n : Nat) (upper : Bool) : Nat :=
  offset (residue n) (if upper then 2 else 1)

private theorem numerator_base : ∀ r a : Fin 3, a.val ≠ 0 →
    3*base r a+offset r a=2^102*(r.val+1) := by decide +kernel

private theorem combine_trit (k r v : Nat) : k*r+3*(k*v) = k*(r+3*v) := by
  rw [Nat.mul_add]; ac_rfl

/-- The actual named donor has index (2^102*n - deduction n upper)/3. -/
theorem donor_numerator (n : Nat) (positive : 0 < n) (upper : Bool) :
    3*donor n upper+deduction n upper=2^102*n := by
  let r := residue n
  let v := (n-1)/3
  let a : Fin 3 := if upper then 2 else 1
  have nonzero : a.val ≠ 0 := by cases upper <;> decide
  change 3*(base r a+stride a*v)+offset r a=2^102*n
  have ea : stride a=2^102 := ite_eq_right nonzero
  calc
    _ = (3*base r a+offset r a)+3*(stride a*v) := by rw [Nat.mul_add]; omega
    _ = 2^102*(r.val+1)+3*(2^102*v) := by rw [numerator_base r a nonzero,ea]
    _ = 2^102*(r.val+1+3*v) := combine_trit _ _ _
    _ = _ := congrArg (fun x => 2^102*x) (split_n n positive)

private theorem regroup (K c x v n : Nat) (b : c ≤ K*x) (h : x+3*v=n) :
    K*x-c+(3*K)*v = K*n-c := by
  calc
    _ = K*x+(3*K)*v-c := (Nat.sub_add_comm b).symm
    _ = K*(x+3*v)-c := by
      rw [Nat.mul_add K x (3*v), Nat.mul_comm 3 K, Nat.mul_assoc]
    _ = _ := congrArg (fun a => K*a-c) h

private theorem target_base (r : Fin 3) :
    base r 0 = 2^102*(r.val+1)-90480 := by
  unfold base
  exact ite_eq_left (by decide)

private theorem target_stride : stride 0=3*2^102 := by decide +kernel

private theorem base_bound : 90480 ≤ 2^102 := by decide +kernel

private theorem target_index (n : Nat) (pos : 0<n) :
    index (residue n) 0 ((n-1)/3)=target n := by
  let r := residue n
  let v := (n-1)/3
  have b : 90480 ≤ 2^102*(r.val+1) :=
    Nat.le_trans base_bound (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))
  have e1 := congrArg (fun a => a + stride 0*v) (target_base r)
  have e2 := congrArg (fun a => (2^102*(r.val+1)-90480)+a*v) target_stride
  have e3 := regroup (2^102) 90480 (r.val+1) v n b (split_n n pos)
  exact (e1.trans e2).trans e3

/-- Explicit clock, selected index, strict buyer size and the whole first-hit relation.
    The odd factorization of n fixes k as the exact binary valuation. -/
theorem relay (n k u : Nat) (fact : n=2^k*(2*u+1)) :
    let upper := decide ((3^k*(3^53*(2*u+1)))%4 ≠ 3)
    let s := donor n upper
    let t := target n
    s<t ∧ 2*ray29 s<ray29 t ∧
      run (128+k) (ray29 t)=run (128+k) (ray29 s) ∧
      2<run (128+k) (ray29 t) ∧ (∀ h, First (ray29 t) h ↔ First (ray29 s) h) := by
  let z := 3^53*(2*u+1)
  let r := residue n
  let v := (n-1)/3
  have pos : 0<n := fact ▸ Nat.mul_pos (Nat.two_pow_pos k) (by omega)
  have digits : r.val+1+3*v=n := split_n n pos
  have source : index r 0 v=target n := target_index n pos
  have main := frontier r 0 v
  have low := frontier r 1 v
  have high := frontier r 2 v
  rw [digits,source] at main
  rw [digits] at low high
  have scale : 3^53*n=2^k*z := by rw [fact]; dsimp [z]; ac_rfl
  have scales : 3^54*n=3*(2^k*z) ∧ 3^55*n=9*(2^k*z) := by
    rw [←scale]
    constructor <;> rw [← Nat.mul_assoc]
  change run 126 (ray29 (target n)) + 1 = 3^54*n at main
  change run 126 (ray29 (index r 1 v)) + 1 = 3^53*n at low
  change run 126 (ray29 (index r 2 v)) + 1 = 3^55*n at high
  rw [scales.1] at main
  rw [scale] at low
  rw [scales.2] at high
  have m0 : run 126 (ray29 (target n)) = 3*(2^k*z)-1 := by omega
  have l0 : run 126 (ray29 (index r 1 v)) = 2^k*z-1 := by omega
  have h0 : run 126 (ray29 (index r 2 v)) = 9*(2^k*z)-1 := by omega
  have law := alternating k z (by dsimp [z]; omega) (by dsimp [z]; omega)
  have join (a : Fin 3) (sel : a.val≠0)
      (same : run (k+2) (3*(2^k*z)-1)=run (k+2) (run 126 (ray29 (index r a v)))) :
      index r a v<target n ∧ 2*ray29 (index r a v)<ray29 (target n) ∧
      run (128+k) (ray29 (target n))=run (128+k) (ray29 (index r a v)) ∧
      2<run (128+k) (ray29 (target n)) ∧
      (∀ h, First (ray29 (target n)) h ↔ First (ray29 (index r a v)) h) := by
    have hp := half r a v sel
    rw [source] at hp
    have earlier : index r a v<target n := by unfold ray29 at hp; omega
    have clock : 128+k=126+(k+2) := by omega
    have meet : run (128+k) (ray29 (target n))=run (128+k) (ray29 (index r a v)) := by
      rw [clock,run_add 126 (k+2) (ray29 (target n)),run_add 126 (k+2) (ray29 (index r a v)),m0]
      exact same
    have above : 2<run (128+k) (ray29 (target n)) := by
      rw [clock,run_add,m0]; exact law.1
    exact ⟨earlier,hp,meet,above,CollatzSameClockFirstHit.first_of_large_meet meet above⟩
  have alternative := law.2
  by_cases phase : (3^k*z)%4=3
  · rw [ite_eq_left phase] at alternative
    have result := join 1 (by decide) (by rw [l0]; exact alternative)
    have flag : decide ((3^k*z)%4 ≠ 3) = false := by simp [phase]
    have name : donor n false = index r 1 v := rfl
    simpa only [show 3^53*(2*u+1)=z from rfl,flag,name] using result
  · rw [ite_eq_right phase] at alternative
    have result := join 2 (by decide) (by rw [h0]; exact alternative)
    have flag : decide ((3^k*z)%4 ≠ 3) = true := decide_eq_true phase
    have name : donor n true = index r 2 v := rfl
    simpa only [show 3^53*(2*u+1)=z from rfl,flag,name] using result

private theorem decompose (n : Nat) (pos : 0<n) : ∃ k u : Nat, n=2^k*(2*u+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases odd : n%2=1
    · exact ⟨0,n/2, by change n=1*(2*(n/2)+1); omega⟩
    · have even : n=2*(n/2) := by omega
      obtain ⟨k,u,fact⟩ := ih (n/2) (Nat.div_lt_self pos (by decide)) (by omega)
      refine ⟨k+1,u,?_⟩
      calc
        n = 2*(n/2) := even
        _ = 2*(2^k*(2*u+1)) := congrArg (fun x => 2*x) fact
        _ = 2^(k+1)*(2*u+1) := by rw [Nat.pow_succ]; ac_rfl

/-- Every positive sheet parameter has an earlier donor below half the
    physical buyer and the same ordinary first-hit relation at every clock. -/
theorem whole (n : Nat) (positive : 0<n) :
    ∃ k u s : Nat, n=2^k*(2*u+1) ∧ s<target n ∧ ray29 s<ray29 (target n)/2 ∧
      run (128+k) (ray29 (target n))=run (128+k) (ray29 s) ∧
      2<run (128+k) (ray29 (target n)) ∧ (∀ h, First (ray29 (target n)) h ↔ First (ray29 s) h) := by
  obtain ⟨k,u,fact⟩ := decompose n positive
  obtain ⟨earlier,price,join,above,law⟩ := relay n k u fact
  refine ⟨k,u,_,fact,earlier,?_,join,above,law⟩
  change _ < (5004055690642+2972033482752*(target n))/2
  change 2*_ < 5004055690642+2972033482752*(target n) at price
  omega

end CollatzConjecture.Ray29SynchronousRelay
