import Collatz.Community.Ledger.CollatzSameClockFirstHit
import Collatz.Community.Ledger.Row314UnitContacts

namespace CollatzConjecture.Row314Ray29OneOdd

open CollatzSequentialRay (ray29)
open CoefficientForms (shortcut)
open CollatzSameClockFirstHit (run First)
open Row314CriticalOriginal (old L)

def index (k : ℕ) : ℕ := 201625+2^18*k
def lower (k : ℕ) : ℕ := ray29 (index k)
def upper (k : ℕ) : ℕ := 9*lower k-1
def head (k : ℕ) : ℕ := 1955062780049+3^26*k

/-- Number of odd inputs among the first h applications of the shortcut. -/
def odds : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, n => n%2 + odds h (shortcut n)

-- These identities unfold the imported functions definitionally. Giving the
-- simplifier our own lemmas also keeps its equation declarations local.
private theorem zero_clock (x : ℕ) : run 0 x = x := rfl
private theorem next_clock (h x : ℕ) : run (h+1) x = shortcut (run h x) := rfl
private theorem ordinary_step (x : ℕ) :
    shortcut x = if x%2=0 then x/2 else (3*x+1)/2 := rfl
private theorem physical_step (x : ℕ) :
    shortcutStep x = if Even x then x/2 else (3*x+1)/2 := rfl
private theorem buyer_value (t : ℕ) :
    ray29 t = 5004055690642 + 2972033482752*t := rfl

private theorem run_add (i j n : ℕ) : run (i+j) n = run j (run i n) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg shortcut ih

private theorem front (h x : ℕ) : run (h+1) x = run h (shortcut x) := by
  rw [Nat.add_comm h 1,run_add]
  rfl

private theorem odds_add (i j n : ℕ) : odds (i+j) n = odds i n + odds j (run i n) := by
  induction i generalizing n with
  | zero => simp [odds,zero_clock]
  | succ i ih =>
    rw [Nat.succ_add,odds,odds,ih,front]
    omega

private theorem solve_halves (d y : ℕ) :
    run d (2^d*y) = y ∧ odds d (2^d*y) = 0 := by
  induction d with
  | zero => simp [zero_clock,odds]
  | succ d ih =>
    have f : 2^(d+1)*y = 2*(2^d*y) := by rw [Nat.pow_succ]; ac_rfl
    rw [front,odds,f]
    simpa [ordinary_step] using ih

private theorem only_halves (d x : ℕ) (none : odds d x = 0) : x = 2^d*run d x := by
  induction d generalizing x with
  | zero => simp [zero_clock]
  | succ d ih =>
    simp only [odds,Nat.add_eq_zero_iff] at none
    have step : shortcut x = x/2 := by simp [ordinary_step,none.1]
    have smaller := ih (shortcut x) none.2
    rw [front,Nat.pow_succ,show 2^d*2=2*2^d by omega,Nat.mul_assoc,←smaller,step]
    omega

private theorem as_iterate (h n : ℕ) : run h n = shortcutStep^[h] n := by
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [next_clock,ih,Function.iterate_succ_apply']
    simp only [physical_step,ordinary_step,Nat.even_iff]

private theorem affine (h a u : ℕ) :
    run h (a+2^h*u) = run h a+shortcutSlope h a*u := by
  rw [as_iterate,shortcutIterate_add_pow,←as_iterate]

private theorem lower_form (k : ℕ) : lower k = 599241255015562642+779100745302540288*k := by
  unfold lower index
  rw [buyer_value]
  ring

private theorem upper_form (k : ℕ) : upper k = 5393171295140063777+7011906707722862592*k := by
  unfold upper
  rw [lower_form]
  omega

set_option maxRecDepth 6000 in
private theorem lower_controls :
    run 24 599241255015562642 = 170835992471011328 ∧
    shortcutSlope 24 599241255015562642 = 3^14 ∧
    run 42 599241255015562642 = 1955062780049 ∧
    shortcutSlope 42 599241255015562642 = 3^15 := by decide +kernel

set_option maxRecDepth 6000 in
private theorem upper_controls :
    run 41 5393171295140063777 = 3910125560098 ∧
    shortcutSlope 41 5393171295140063777 = 3^13 ∧
    run 42 5393171295140063777 = 1955062780049 ∧
    shortcutSlope 42 5393171295140063777 = 3^13 := by decide +kernel

private def predLower (k : ℕ) := 1303375186699+2*3^25*k

private theorem lower_section (k : ℕ) : run 24 (lower k) = 2^17*predLower k := by
  rw [lower_form, show 779100745302540288*k = 2^24*(2^18*3^11*k) by ring, affine,
    lower_controls.1,lower_controls.2.1]
  unfold predLower
  ring

theorem contact (k : ℕ) : run 42 (lower k) = head k ∧ run 42 (upper k) = head k := by
  constructor
  · rw [lower_form,show 779100745302540288*k = 2^42*(3^11*k) by ring,affine,
      lower_controls.2.2.1,lower_controls.2.2.2]
    unfold head
    ring
  · rw [upper_form,show 7011906707722862592*k = 2^42*(3^13*k) by ring,affine,
      upper_controls.2.2.1,upper_controls.2.2.2]
    unfold head
    ring

/-- Clock 42 is the first synchronous contact for every natural member. -/
theorem first_contact (k h : ℕ) (early : h < 42) : run h (lower k) ≠ run h (upper k) := by
  have left : run 41 (lower k) = predLower k := by
    rw [show 41=24+17 by decide,run_add,lower_section,(solve_halves 17 _).1]
  have right : run 41 (upper k) = 2*head k := by
    rw [upper_form, show 7011906707722862592*k=2^41*(2*3^13*k) by ring,affine,
      upper_controls.1,upper_controls.2.1]
    unfold head
    ring
  intro same
  have later : run 41 (lower k) = run 41 (upper k) := by
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show h ≤ 41 by omega)
    rw [hd,run_add,run_add,same]
  rw [left,right] at later
  unfold predLower head at later
  omega

theorem section_odds (k : ℕ) : odds 18 (run 24 (lower k)) = 1 := by
  rw [lower_section,show 18=17+1 by decide,odds_add,(solve_halves 17 _).1,(solve_halves 17 _).2]
  simp [odds,predLower]
  omega

/-- A strict original wallet at the physical buyer, for any external reserve R. -/
theorem price (k : ℕ) : old (lower k) = L*(599241255015562642+779100745302540288*k) := by
  rw [←lower_form]
  exact Row314UnitContacts.price29 _

/-- On this chart, all synchronous purchases at the one-lower-odd budget
are exactly the even tails of the first common endpoint. -/
theorem affordable_iff (y R : ℕ) :
    (∃ k h : ℕ, old (lower k) < R ∧ run (24+h) (lower k) = y ∧
      run (24+h) (upper k) = y ∧ odds h (run 24 (lower k)) ≤ 1) ↔
    ∃ k d : ℕ, L*(599241255015562642+779100745302540288*k) < R ∧ head k = 2^d*y := by
  constructor
  · rintro ⟨k,h,wallet,ly,uy,budget⟩
    have late : 18 ≤ h := by
      by_contra! small
      exact first_contact k (24+h) (by omega) (ly.trans uy.symm)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le late
    have meet := contact k
    have posHead : run 18 (run 24 (lower k)) = head k := by
      rw [←run_add]; exact meet.1
    rw [odds_add,section_odds,posHead] at budget
    rw [←Nat.add_assoc,run_add,meet.1] at ly
    refine ⟨k,d,(price k ▸ wallet),?_⟩
    simpa only [ly] using only_halves d (head k) (by omega)
  · rintro ⟨k,d,wallet,dyadic⟩
    obtain ⟨left,right⟩ := contact k
    have posHead : run 18 (run 24 (lower k))=head k := by rw [←run_add]; exact left
    have terminal := solve_halves d y
    refine ⟨k,18+d,price k ▸ wallet,?_,?_,?_⟩
    · rw [←Nat.add_assoc,run_add,left,dyadic,terminal.1]
    · rw [←Nat.add_assoc,run_add,right,dyadic,terminal.1]
    · rw [odds_add,section_odds,posHead,dyadic,terminal.2]

theorem equal_first (k h : ℕ) : First (lower k) h ↔ First (upper k) h := by
  obtain ⟨left,right⟩ := contact k
  apply CollatzSameClockFirstHit.first_of_large_meet (left.trans right.symm)
  rw [left]
  unfold head
  omega

-- Uniform bounds on all remaining clocks. At most one odd step costs at
-- most a factor four in 2^h times the endpoint.
private theorem scaled_lower (h x : ℕ) : x ≤ 2^h*run h x := by
  induction h generalizing x with
  | zero => simp [zero_clock]
  | succ h ih =>
    rw [front,Nat.pow_succ,show 2^h*2 = 2*2^h by omega,Nat.mul_assoc]
    have below : x ≤ 2*shortcut x := by rw [ordinary_step]; split <;> omega
    exact le_trans below (Nat.mul_le_mul_left 2 (ih _))

private theorem scaled_upper (h x : ℕ) (limit : odds h x ≤ 1) : 2^h*run h x ≤ 4*x := by
  induction h generalizing x with
  | zero => simp [zero_clock]; omega
  | succ h ih =>
    rw [front,Nat.pow_succ,show 2^h*2 = 2*2^h by omega,Nat.mul_assoc]
    rw [odds] at limit
    by_cases ev : x%2=0
    · have half : shortcut x=x/2 := by simp [ordinary_step,ev]
      have next := ih (shortcut x) (by omega)
      rw [half] at next ⊢
      omega
    · have none : odds h (shortcut x) = 0 := by omega
      rw [←only_halves h (shortcut x) none]
      rw [ordinary_step]
      rw [ite_eq_right ev]
      omega

-- The two affine forms and the index are evaluated on a common natural
-- parameter. used records lower odd inputs since physical clock 24.
private structure Row where
  t : ℕ
  p : ℕ
  x : ℕ
  a : ℕ
  v : ℕ
  b : ℕ
  used : ℕ

private def Row.left (r : Row) (k : ℕ) := r.x+r.a*k
private def Row.right (r : Row) (k : ℕ) := r.v+r.b*k
private def Row.atIndex (r : Row) (k : ℕ) := r.t+r.p*k

private def Row.child (r : Row) (u : ℕ) : Row :=
  ⟨r.atIndex u,2*r.p,shortcut (r.left u),(1+2*(r.left u%2))*r.a,
    shortcut (r.right u),(1+2*(r.right u%2))*r.b,r.used+r.left u%2⟩

private theorem doubling (x n : ℕ) :
    shortcut (x+2*n)=shortcut x+(1+2*(x%2))*n := by
  by_cases even : x%2=0
  · have branch : (x+2*n)%2=0 := by omega
    rw [ordinary_step,ite_eq_left branch,ordinary_step,ite_eq_left even,even]
    omega
  · have branch : (x+2*n)%2≠0 := by omega
    have odd : x%2=1 := by omega
    rw [ordinary_step,ite_eq_right branch,ordinary_step,ite_eq_right even,odd]
    omega

private theorem child_replay (r : Row) (u k : ℕ) :
    (r.child u).atIndex k = r.atIndex (u+2*k) ∧
    (r.child u).left k = shortcut (r.left (u+2*k)) ∧
    (r.child u).right k = shortcut (r.right (u+2*k)) ∧
    (r.child u).used = r.used + (r.left (u+2*k))%2 := by
  have lx : r.left (u+2*k)=r.left u+2*(r.a*k) := by unfold Row.left; ring
  have rx : r.right (u+2*k)=r.right u+2*(r.b*k) := by unfold Row.right; ring
  refine ⟨?_,?_,?_,?_⟩
  · unfold Row.child Row.atIndex; dsimp; ring
  · rw [lx,doubling]; unfold Row.child Row.left; dsimp; ring
  · rw [rx,doubling]; unfold Row.child Row.right; dsimp; ring
  · rw [lx]; change r.used+r.left u%2=r.used+(r.left u+2*(r.a*k))%2; omega

private def test : ℕ → Row → Bool
  | 0, r => decide (1 < r.used ∨ (r.t=201625 ∧ r.p=2^18) ∨
      (r.used=1 ∧ r.x<r.v ∧ r.a≤r.b) ∨ (4*r.x<r.v ∧ 4*r.a≤r.b))
  | n+1, r => if 1<r.used then true else
      decide ((r.x<r.v ∧ r.a≤r.b) ∨ (r.v<r.x ∧ r.b≤r.a)) &&
      test n (r.child 0) && test n (r.child 1)

private theorem test_sound (n : ℕ) (r : Row) (pass : test n r = true)
    (k h : ℕ) (limit : r.used+odds h (r.left k) ≤ 1)
    (eqn : run h (r.left k)=run h (r.right k)) : ∃ j, r.atIndex k=index j := by
  induction n generalizing r k h with
  | zero =>
    rcases of_decide_eq_true pass with _ | ⟨t,p⟩ | ⟨one,x,a⟩ | ⟨x,a⟩
    · omega
    · exact ⟨k,by simp [Row.atIndex,index,t,p]⟩
    · have none : odds h (r.left k)=0 := by omega
      have upper := scaled_lower h (r.right k)
      have left := only_halves h (r.left k) none
      rw [eqn] at left
      rw [←left] at upper
      have slope := Nat.mul_le_mul_right k a
      unfold Row.left Row.right at upper
      omega
    · have lower := scaled_upper h (r.left k) (by omega)
      rw [eqn] at lower
      have upper := le_trans (scaled_lower h (r.right k)) lower
      have slope := Nat.mul_le_mul_right k a
      rw [Nat.mul_assoc] at slope
      unfold Row.left Row.right at upper
      omega
  | succ n ih =>
    have live : ¬1<r.used := by omega
    simp only [test,ite_eq_right live,Bool.and_eq_true,decide_eq_true_eq] at pass
    obtain ⟨⟨separate,branches0⟩,branches1⟩ := pass
    cases h with
    | zero =>
      change r.x+r.a*k=r.v+r.b*k at eqn
      rcases separate with ⟨x,a⟩ | ⟨x,a⟩ <;> have hs := Nat.mul_le_mul_right k a <;> omega
    | succ h =>
      let u := k%2
      let j := k/2
      have decomp : k=u+2*j := by dsimp [u,j]; omega
      have branch : test n (r.child u)=true := by
        rcases (show u=0 ∨ u=1 by dsimp [u]; omega) with hh | hh
        · simpa only [hh] using branches0
        · simpa only [hh] using branches1
      obtain ⟨address,left,right,used⟩ := child_replay r u j
      rw [←decomp] at address left right used
      rw [front,front] at eqn
      rw [odds] at limit
      rw [←address]
      exact ih (r.child u) branch j h (by rw [used,left]; omega) (by rwa [left,right])

private def initial : Row := ⟨0,1,1426592066453,3^25,1956916415,3^19,0⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1500000 in
private theorem initial_test : test 18 initial = true := by decide +kernel

set_option maxRecDepth 5000 in
private theorem start_controls :
    run 24 5004055690642 = 1426592066453 ∧ shortcutSlope 24 5004055690642=3^14 ∧
    run 24 45036501215777 = 1956916415 ∧ shortcutSlope 24 45036501215777=3^6 := by
  decide +kernel

private theorem sections (t : ℕ) : run 24 (ray29 t)=initial.left t ∧
    run 24 (9*ray29 t-1)=initial.right t := by
  have lower_eq : ray29 t=5004055690642+2^24*(3^11*t) := by rw [buyer_value]; ring
  have upper_eq : 9*ray29 t-1=45036501215777+2^24*(3^13*t) := by rw [lower_eq]; omega
  constructor
  · rw [lower_eq,affine,start_controls.1,start_controls.2.1]; unfold initial Row.left; ring
  · rw [upper_eq,affine,start_controls.2.2.1,start_controls.2.2.2]; unfold initial Row.right; ring

/-- Exhaustion of every natural ray-29 index and every section duration. -/
theorem only_chart (t h : ℕ) (limit : odds h (run 24 (ray29 t)) ≤ 1)
    (same : run (24+h) (ray29 t)=run (24+h) (9*ray29 t-1)) : ∃ k, t=index k := by
  obtain ⟨x,v⟩ := sections t
  rw [x] at limit
  rw [run_add,run_add,x,v] at same
  simpa only [initial,Row.atIndex,zero_add,one_mul] using
    test_sound 18 initial initial_test t h (by simpa only [initial,zero_add] using limit) same

/-- An original-priced witness at any common target or clock exists exactly
when a dyadic multiple of the target lies on the priced common-endpoint ray. -/
theorem all_ray_iff (y R : ℕ) :
    (∃ t h : ℕ, old (ray29 t)<R ∧ run (24+h) (ray29 t)=y ∧
      run (24+h) (9*ray29 t-1)=y ∧ odds h (run 24 (ray29 t))≤1) ↔
    ∃ k d : ℕ, L*(599241255015562642+779100745302540288*k)<R ∧ head k=2^d*y := by
  rw [←affordable_iff]
  constructor
  · rintro ⟨t,h,fee,left,right,limit⟩
    obtain ⟨k,rfl⟩ := only_chart t h limit (left.trans right.symm)
    exact ⟨k,h,fee,left,right,limit⟩
  · rintro ⟨k,h,fee,left,right,limit⟩
    exact ⟨index k,h,fee,left,right,limit⟩

end CollatzConjecture.Row314Ray29OneOdd
