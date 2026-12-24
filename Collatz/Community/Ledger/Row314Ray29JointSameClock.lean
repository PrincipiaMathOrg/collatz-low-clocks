import Collatz.Community.Ledger.Row314Ray29Ordinary
import Collatz.Community.Ledger.CollatzSameClockFirstHit
import Collatz.Ledger.OddMergerObstruction
import Collatz.Ledger.BasinDensityBridge

namespace CollatzConjecture.Row314Ray29JointSameClock

open Function Row314Ray29Ordinary
open CollatzSameClockFirstHit (First run)

set_option maxRecDepth 3000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 512

private structure Seg where
  h : ℕ
  o : ℕ
  y : ℕ

private def clocks (xs : List Seg) := (xs.map Seg.h).sum
private def odds (xs : List Seg) := (xs.map Seg.o).sum
private def checks (last : ℕ) : ℕ → List Seg → Bool
  | x, [] => x == last
  | x, s::ss => decide (shortcutStep^[s.h] x = s.y ∧ shortcutSlope s.h x = 3^s.o) &&
      checks last s.y ss

private theorem sound {last : ℕ} (xs : List Seg) (x : ℕ) (ok : checks last x xs = true) :
    shortcutStep^[clocks xs] x = last ∧ shortcutSlope (clocks xs) x = 3^odds xs := by
  induction xs generalizing x with
  | nil =>
    have same : x = last := by simpa [checks] using ok
    subst last
    exact ⟨rfl,rfl⟩
  | cons s ss ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨hy,hs⟩ := of_decide_eq_true head
    obtain ⟨endValue,endSlope⟩ := ih _ tail
    change shortcutStep^[s.h + clocks ss] x = last ∧
      shortcutSlope (s.h + clocks ss) x = 3^(s.o + odds ss)
    constructor
    · rw [Nat.add_comm s.h, iterate_add_apply, hy, endValue]
    · rw [shortcutSlope_add,hy,hs,endSlope,pow_add]

private theorem affine {x last h o : ℕ}
    (cert : shortcutStep^[h] x = last ∧ shortcutSlope h x = 3^o) (v : ℕ) :
    shortcutStep^[h] (x + 2^h*v) = last + 3^o*v := by
  rw [shortcutIterate_add_pow,cert.1,cert.2]

private def tape_buyer317 : List Seg := [
  ⟨16,9,610294999972⟩, ⟨16,10,549885703337⟩, ⟨16,10,495455946296⟩,
  ⟨16,7,16533846353⟩, ⟨16,9,4965754667⟩, ⟨16,9,1491408530⟩,
  ⟨16,8,149309257⟩, ⟨16,9,44843357⟩, ⟨16,7,1496468⟩,
  ⟨16,5,5549⟩, ⟨16,8,557⟩, ⟨16,7,19⟩,
  ⟨16,7,1⟩, ⟨16,8,1⟩, ⟨16,8,1⟩,
  ⟨16,8,1⟩, ⟨16,8,1⟩, ⟨16,8,1⟩,
  ⟨16,8,1⟩, ⟨13,7,2⟩]
private theorem buyer317 : shortcutStep^[317] 2032022207890 = 2 ∧ shortcutSlope 317 2032022207890 = 3^160 :=
  sound tape_buyer317 2032022207890 (by decide +kernel)

private def tape_low39 : List Seg := [
  ⟨16,9,26337269175385252⟩, ⟨16,6,292966754590696⟩, ⟨7,2,20599224932159⟩]
private theorem low39 : shortcutStep^[39] 87691879930805650 = 20599224932159 ∧ shortcutSlope 39 87691879930805650 = 3^17 :=
  sound tape_low39 87691879930805650 (by decide +kernel)

private def tape_high39 : List Seg := [
  ⟨16,5,2926363241709472⟩, ⟨16,8,292966754590705⟩, ⟨7,2,20599224932159⟩]
private theorem high39 : shortcutStep^[39] 789226919377250849 = 20599224932159 ∧ shortcutSlope 39 789226919377250849 = 3^15 :=
  sound tape_high39 789226919377250849 (by decide +kernel)

private def tape_base33 : List Seg := [
  ⟨16,6,3028348292113⟩, ⟨16,7,101058925094⟩, ⟨16,11,273167196727⟩,
  ⟨16,11,738384237656⟩, ⟨16,7,24640599485⟩, ⟨16,9,7400526731⟩,
  ⟨16,10,6667994738⟩, ⟨16,9,2002657175⟩, ⟨16,4,2475208⟩,
  ⟨16,8,247805⟩, ⟨16,10,223279⟩, ⟨16,9,67060⟩,
  ⟨16,8,6716⟩, ⟨16,9,2020⟩, ⟨16,9,611⟩,
  ⟨16,6,7⟩, ⟨16,8,2⟩, ⟨6,3,2⟩]
private theorem base33 : shortcutStep^[278] 272243941936730 = 2 ∧ shortcutSlope 278 272243941936730 = 3^144 :=
  sound tape_base33 272243941936730 (by decide +kernel)

private def tape_base223 : List Seg := [
  ⟨16,8,172305085324967⟩, ⟨16,8,17249964367937⟩, ⟨16,9,5180832651586⟩,
  ⟨16,11,14004042995173⟩, ⟨16,11,37853610297659⟩, ⟨16,8,3789635271653⟩,
  ⟨16,8,379391433983⟩, ⟨16,14,27688865167412⟩, ⟨16,5,102667148372⟩,
  ⟨16,3,42297562⟩, ⟨16,10,38110799⟩, ⟨16,11,103015354⟩,
  ⟨16,6,1145908⟩, ⟨16,7,38242⟩, ⟨16,8,3833⟩,
  ⟨16,9,1154⟩, ⟨16,7,40⟩, ⟨6,1,2⟩]
private theorem base223 : shortcutStep^[278] 1721107464084260 = 2 ∧ shortcutSlope 278 1721107464084260 = 3^144 :=
  sound tape_base223 1721107464084260 (by decide +kernel)

private def tape_base209 : List Seg := [
  ⟨16,6,17957466024562⟩, ⟨16,10,16179968433910⟩, ⟨16,9,4859471415478⟩,
  ⟨16,10,4378462640576⟩, ⟨16,9,1315021975037⟩, ⟨16,11,3554568448067⟩,
  ⟨16,9,1067574627128⟩, ⟨16,9,320634023834⟩, ⟨16,6,3566622977⟩,
  ⟨16,6,39673892⟩, ⟨16,9,11915612⟩, ⟨16,5,44182⟩,
  ⟨16,5,164⟩, ⟨16,10,155⟩, ⟨16,11,425⟩,
  ⟨16,11,1154⟩, ⟨16,7,40⟩, ⟨6,1,2⟩]
private theorem base209 : shortcutStep^[278] 1614349099294442 = 2 ∧ shortcutSlope 278 1614349099294442 = 3^144 :=
  sound tape_base209 1614349099294442 (by decide +kernel)

private abbrev U : ℕ := 20599224932159
private abbrev upper (n : ℕ) := 9*n-1

private theorem base_of_key {k : ℕ} (key : k=33 ∨ k=223 ∨ k=209) :
    shortcutStep^[278] (U+3^27*k) = 2 ∧ shortcutSlope 278 (U+3^27*k) = 3^144 := by
  rcases key with rfl|rfl|rfl
  · exact base33
  · exact base223
  · exact base209

private theorem two_heads (v : ℕ) :
    shortcutStep^[39] (ray29 (29504+2^15*v)) = U+3^28*v ∧
    shortcutStep^[39] (upper (ray29 (29504+2^15*v))) = U+3^28*v := by
  have low_addr : ray29 (29504+2^15*v) = 87691879930805650+2^39*(3^11*v) := by
    unfold ray29
    norm_num1
    omega
  have high_addr : upper (ray29 (29504+2^15*v)) = 789226919377250849+2^39*(3^13*v) := by
    unfold upper ray29
    norm_num1
    omega
  rw [high_addr, low_addr, affine low39, affine high39]
  constructor <;> unfold U <;> norm_num1 <;> omega

private theorem choose_key (n : ℕ) :
    ∃ k v : ℕ, (k=33 ∨ k=223 ∨ k=209) ∧ 3*v = k+n := by
  by_cases a : n%3=0
  · exact ⟨33,(33+n)/3,Or.inl rfl,by omega⟩
  by_cases b : n%3=1
  · exact ⟨209,(209+n)/3,Or.inr (Or.inr rfl),by omega⟩
  · exact ⟨223,(223+n)/3,Or.inr (Or.inl rfl),by omega⟩

/-- The same strictly earlier original buyer supplies both ports at clock 317. -/
theorem contacts317 (m q : ℕ) (hm : m+1=2^293*q) :
    ∃ t < m, shortcutStep^[317] (ray29 m) = 2+3^171*q ∧
      shortcutStep^[317] (ray29 t) = 2+3^171*q ∧
      shortcutStep^[317] (9*ray29 t-1) = 2+3^171*q := by
  obtain ⟨k,v,key,hv⟩ := choose_key (2^278*q)
  have hk : k ≤ 223 := by rcases key with rfl|rfl|rfl <;> decide
  have earlier : 29504+2^15*v < m := by norm_num1 at hm hv ⊢; omega
  have buy_addr : ray29 m = 2032022207890+2^317*(3^11*q) := by
    unfold ray29
    norm_num1 at hm ⊢
    omega
  have mid_addr : U+3^28*v = (U+3^27*k) + 2^278*(3^27*q) := by
    unfold U
    norm_num1 at hv ⊢
    omega
  have end_value : shortcutStep^[278] (U+3^28*v) = 2+3^171*q := by
    rw [mid_addr, affine (base_of_key key)]
    norm_num1
    omega
  obtain ⟨lo,hi⟩ := two_heads v
  refine ⟨29504+2^15*v,earlier,?_,?_,?_⟩
  · rw [buy_addr, affine buyer317]
    norm_num1
    omega
  · exact (iterate_add_apply shortcutStep 278 39 _).trans ((congrArg (shortcutStep^[278]) lo).trans end_value)
  · exact (iterate_add_apply shortcutStep 278 39 _).trans ((congrArg (shortcutStep^[278]) hi).trans end_value)

private theorem half (n : ℕ) : shortcutStep (2*n) = n := by
  have ev : Even (2*n) := ⟨n, by omega⟩
  change (if Even (2*n) then (2*n)/2 else (3*(2*n)+1)/2) = n
  rw [ite_eq_left ev]
  omega

private theorem next318 (n z : ℕ) (h : shortcutStep^[317] n = 2*z) :
    shortcutStep^[318] n = z := by
  change shortcutStep^[317+1] n = z
  rw [iterate_succ_apply', h, half]

/-- The 294-bit specialization includes the upper port at both requested clocks. -/
theorem contacts318 (m q : ℕ) (hm : m+1=2^294*q) :
    ∃ t < m, shortcutStep^[318] (ray29 m) = 1+3^171*q ∧
      shortcutStep^[318] (ray29 t) = 1+3^171*q ∧
      shortcutStep^[317] (9*ray29 t-1) = 2*(1+3^171*q) ∧
      shortcutStep^[318] (9*ray29 t-1) = 1+3^171*q := by
  have twice : m+1=2^293*(2*q) := by norm_num1 at hm ⊢; omega
  obtain ⟨t,lt,b,d,u⟩ := contacts317 m (2*q) twice
  have eq : 2+3^171*(2*q) = 2*(1+3^171*q) := by ring
  rw [eq] at b d u
  exact ⟨t,lt,next318 _ _ b,next318 _ _ d,u,next318 _ _ u⟩

private theorem run_eq (h n : ℕ) : run h n = shortcutStep^[h] n := by
  have step (x : ℕ) : CoefficientForms.shortcut x = shortcutStep x := by
    change (if x%2 = 0 then x/2 else (3*x+1)/2) =
      (if Even x then x/2 else (3*x+1)/2)
    simp only [Nat.even_iff]
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [iterate_succ_apply']
    change CoefficientForms.shortcut (run h n) = shortcutStep (shortcutStep^[h] n)
    rw [ih]
    exact step _

/-- Any finite first duration on the given row already occurs at a smaller original index.
Both ports of that same donor have exactly the buyer's first-hit relation, including failure. -/
theorem earlier_duration (m : ℕ) (address : 2^293 ∣ m+1) :
    ∃ t < m, ∀ h : ℕ, (First (ray29 m) h ↔ First (ray29 t) h) ∧
      (First (ray29 m) h ↔ First (9*ray29 t-1) h) := by
  obtain ⟨q,hm⟩ := address
  have pos : 0 < q := by
    cases q with
    | zero => simp at hm
    | succ n => exact Nat.zero_lt_succ n
  obtain ⟨t,lt,b,d,u⟩ := contacts317 m q hm
  have large : 2 < run 317 (ray29 m) := by
    rw [run_eq,b]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) pos)
  have lower : run 317 (ray29 m) = run 317 (ray29 t) := by rw [run_eq,run_eq,b,d]
  have upper_eq : run 317 (ray29 m) = run 317 (9*ray29 t-1) := by rw [run_eq,run_eq,b,u]
  exact ⟨t,lt,fun h => ⟨CollatzSameClockFirstHit.first_of_large_meet lower large h,
    CollatzSameClockFirstHit.first_of_large_meet upper_eq large h⟩⟩

/-- Adjoining index m leaves the set of completed durations exactly equal. -/
theorem duration_set (m : ℕ) (address : 2^293 ∣ m+1) :
    {h : ℕ | ∃ j < m+1, First (ray29 j) h} =
      {h : ℕ | ∃ j < m, First (ray29 j) h} := by
  obtain ⟨t,earlier,hits⟩ := earlier_duration m address
  ext h
  constructor
  · rintro ⟨j,hj,first⟩
    by_cases eq : j = m
    · subst j
      exact ⟨t,earlier,(hits h).1.mp first⟩
    · exact ⟨j,by omega,first⟩
  · rintro ⟨j,hj,first⟩
    exact ⟨j,by omega,first⟩

/-- A first nonreaching ordinary lower buyer cannot lie on the 293-bit class. -/
theorem rooted_of_prior (m : ℕ) (address : 2^293 ∣ m+1)
    (prior : ∀ j < m, ReachesOne (ray29 j)) : ReachesOne (ray29 m) := by
  obtain ⟨q,hm⟩ := address
  obtain ⟨t,lt,b,d,_⟩ := contacts317 m q hm
  obtain ⟨a,ha⟩ := exists_collatzIterate_eq_shortcutIterate 317 (ray29 m)
  obtain ⟨c,hc⟩ := exists_collatzIterate_eq_shortcutIterate 317 (ray29 t)
  have reached := (reachesOne_iff_iterate c (ray29 t)).mpr (prior t lt)
  rw [hc,d,← b,← ha] at reached
  exact (reachesOne_iff_iterate a (ray29 m)).mp reached

#print axioms contacts317
#print axioms contacts318
#print axioms earlier_duration
#print axioms duration_set
#print axioms rooted_of_prior

end CollatzConjecture.Row314Ray29JointSameClock
