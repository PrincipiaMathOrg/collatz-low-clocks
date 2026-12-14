import Collatz.Ledger.MixedResiduesMore
import Collatz.Community.Ledger.CollatzSameClockFirstHit

namespace CollatzConjecture.Ray29TwelveTenTransfer

open CollatzSameClockFirstHit (First run)

abbrev T := shortcutStep
def buyer (i : ℕ) := 5004055690642 + 2972033482752*i
def Shift (d x z : ℕ) := ∀ t, First x t ↔ ∃ h, t = d+h ∧ First z h

private theorem run_iter (t x : ℕ) : run t x = T^[t] x := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change CoefficientForms.shortcut (run t x) = _
    rw [ih, Function.iterate_succ_apply']
    let u := T^[t] x
    change (if u%2=0 then u/2 else (3*u+1)/2) =
      (if Even u then u/2 else (3*u+1)/2)
    simp only [Nat.even_iff]

private theorem small (t : ℕ) {x : ℕ} (hx : x ≤ 2) : T^[t] x ≤ 2 := by
  induction t with
  | zero => exact hx
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    generalize T^[t] x = z at *
    have casesz : z=0 ∨ z=1 ∨ z=2 := by omega
    rcases casesz with rfl | rfl | rfl <;> decide

private theorem fresh {d x : ℕ} (h : 2 < T^[d] x) : ∀ i < d, T^[i] x ≠ 1 := by
  intro i hi hit
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le hi.le
  rw [hs, Nat.add_comm i s, Function.iterate_add_apply, hit] at h
  exact (Nat.not_lt_of_ge (small s (by decide : 1 ≤ 2))) h

private theorem shift_of_word {x z d : ℕ} (route : T^[d] x = z)
    (pre : ∀ i < d, T^[i] x ≠ 1) : Shift d x z := by
  have tail (h : ℕ) : T^[d+h] x = T^[h] z := by
    rw [Nat.add_comm d h, Function.iterate_add_apply, route]
  intro t
  change (run t x = 1 ∧ ∀ j < t, run j x ≠ 1) ↔
    ∃ h, t = d+h ∧ (run h z = 1 ∧ ∀ j < h, run j z ≠ 1)
  simp only [run_iter]
  constructor
  · rintro ⟨hit, earlier⟩
    have hd : d ≤ t := by by_contra! ht; exact pre t ht hit
    obtain ⟨h,rfl⟩ := Nat.exists_eq_add_of_le hd
    refine ⟨h, rfl, (tail h).symm.trans hit, ?_⟩
    intro j hj
    rw [← tail j]
    exact earlier (d+j) (by omega)
  · rintro ⟨h,rfl,hit,earlier⟩
    refine ⟨(tail h).trans hit, ?_⟩
    intro i hi
    by_cases he : i < d
    · exact pre i he
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : d ≤ i)
      rw [tail]
      exact earlier j (by omega)

private theorem shift_join {d e x y z : ℕ} (a : Shift d x y) (b : Shift e y z) :
    Shift (d+e) x z := by
  intro t
  rw [a]
  constructor
  · rintro ⟨k,rfl,first⟩
    obtain ⟨h,rfl,last⟩ := (b k).mp first
    exact ⟨h,by omega,last⟩
  · rintro ⟨h,rfl,last⟩
    exact ⟨e+h,by omega,(b _).mpr ⟨h,rfl,last⟩⟩

private theorem half (n : ℕ) : T (2*n) = n := by
  simp [T, shortcutStep]

private theorem halves (k n : ℕ) : T^[k] (2^k*n) = n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2^(k+1)*n = 2*(2^k*n) by ring, Function.iterate_succ_apply, half, ih]

private theorem proxy (k p : ℕ) (odd : Odd p) (large : 3 ≤ p) :
    Shift 2 (2^k*(4*p+1)) (2^k*p) := by
  obtain ⟨w,rfl⟩ := odd
  let p := 2*w+1
  let c := 3*w+2
  have left : T^[k+1] (2^k*p) = c := by
    rw [Nat.add_comm k 1, Function.iterate_add_apply, halves]
    simp [p,c,T,shortcutStep]
    omega
  have right : T^[k+3] (2^k*(4*p+1)) = c := by
    rw [Nat.add_comm k 3, Function.iterate_add_apply, halves]
    change T (T (T (4*p+1))) = c
    have a : T (4*p+1) = 6*p+2 := by simp only [T,shortcutStep,Nat.even_iff]; split <;> omega
    have b : T (6*p+2) = 3*p+1 := by simp only [T,shortcutStep,Nat.even_iff]; split <;> omega
    have e : T (3*p+1) = c := by simp only [T,shortcutStep,Nat.even_iff]; dsimp [p,c]; split <;> omega
    rw [a,b,e]
  have lower : 2 < c := by dsimp [c]; omega
  have clean₁ : 2 < T^[k+1] (2^k*p) := left.symm ▸ lower
  have clean₂ : 2 < T^[k+3] (2^k*(4*p+1)) := right.symm ▸ lower
  have l := shift_of_word left (fresh clean₁)
  have r := shift_of_word right (fresh clean₂)
  intro t
  rw [r]
  constructor
  · rintro ⟨h,rfl,last⟩
    exact ⟨k+1+h,by omega,(l _).mpr ⟨h,rfl,last⟩⟩
  · rintro ⟨j,rfl,first⟩
    obtain ⟨h,rfl,last⟩ := (l j).mp first
    exact ⟨h,by omega,last⟩

private def length (short : Bool) : ℕ := if short then 10 else 12

-- Intercepts for targets 1, 2, 4, 5, 7 and 8 modulo nine.
private def seed (short : Bool) (r : ℕ) : ℕ :=
  if short then #[0,340,680,0,1364,1706,0,2389,2728][r]!
  else #[0,1280,2560,0,5440,6656,0,9472,10880][r]!

def terminal (short : Bool) (y : ℕ) : ℕ :=
  seed short (y%9) + 2^(length short)*(3*(y/9))

private def observed (s : Bool) (r : Fin 9) : Prop :=
  let c := seed s r
  let k := length s
  2 < c ∧ c%3 ≠ 0 ∧ T^[k] c = r.val ∧ shortcutSlope k c = 3 ∧
    (∀ i : Fin k, 1 < T^[i.val] c) ∧
    (if s then ∀ i : Fin 10, 6 ≤ i.val → T^[i.val] c % 2 = 0
     else ∃ i : Fin 10, 6 ≤ i.val ∧ T^[i.val] c % 2 = 1)

private instance (s : Bool) (r : Fin 9) : Decidable (observed s r) := by
  unfold observed
  dsimp only
  split <;> infer_instance

set_option maxRecDepth 8192 in
private theorem table : ∀ s (r : Fin 9), r.val%3 ≠ 0 → observed s r := by decide +kernel

private theorem terminal_facts (s : Bool) (y : ℕ) (unit : y%3 ≠ 0) :
    2 < terminal s y ∧ terminal s y % 3 ≠ 0 ∧ T^[length s] (terminal s y) = y ∧
    Shift (length s) (terminal s y) y ∧
    (if s then ∀ i : Fin 10, 6 ≤ i.val → T^[i.val] (terminal s y) % 2 = 0
     else ∃ i : Fin 10, 6 ≤ i.val ∧ T^[i.val] (terminal s y) % 2 = 1) := by
  let r : Fin 9 := ⟨y%9, by omega⟩
  obtain ⟨large,unitc,target,slope,pre,marker⟩ := table s r (by dsimp [r]; omega)
  let c := seed s r.val
  let k := length s
  let u := 3*(y/9)
  have form : terminal s y = c + 2^k*u := rfl
  have hit : T^[k] (terminal s y) = y := by
    rw [form,shortcutIterate_add_pow]
    change T^[k] c + shortcutSlope k c*u = y
    rw [target,slope]
    dsimp [r,u]
    omega
  have translated (i : ℕ) (hi : i < k) :
      ∃ n, T^[i] (terminal s y) = T^[i] c + 2*n := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le (by omega : i+1 ≤ k)
    have pow : 2^k*u = 2^i*(2*(2^a*u)) := by rw [ha,Nat.pow_add,Nat.pow_succ]; ring
    rw [form,pow,shortcutIterate_add_pow]
    exact ⟨shortcutSlope i c*(2^a*u),by ring⟩
  have safe (i : ℕ) (hi : i < k) : T^[i] (terminal s y) ≠ 1 := by
    obtain ⟨n,hn⟩ := translated i hi
    have p := pre ⟨i,hi⟩
    dsimp only at p
    change 1 < T^[i] c at p
    omega
  have mark_parity (i : Fin 10) : T^[i.val] (terminal s y) % 2 = T^[i.val] c % 2 := by
    have hi : i.val < k := by cases s <;> simp [k,length]; omega
    obtain ⟨n,hn⟩ := translated i.val hi
    omega
  refine ⟨by rw [form]; omega, ?_, hit, shift_of_word hit safe, ?_⟩
  · rw [form]; change (c+2^k*(3*(y/9)))%3 ≠ 0
    rw [show 2^k*(3*(y/9)) = 3*(2^k*(y/9)) by ring]
    change c%3 ≠ 0 at unitc
    omega
  · cases s with
    | false =>
      obtain ⟨i,hi,hp⟩ := marker
      exact ⟨i,hi,(mark_parity i).trans hp⟩
    | true =>
      intro i hi
      exact (mark_parity i).trans (marker i hi)

/-- A terminal unit on one of the two physical channels. -/
def Ticket (j z : ℕ) : Prop :=
  (j%3 ≠ 0 ∧ z = terminal false j) ∨
  ∃ k p, Odd p ∧ 3 ≤ p ∧ p%3 = 0 ∧ j = 2^k*p ∧ z = terminal true (2^k*(4*p+1))

private theorem pow_two_unit (k : ℕ) : 2^k%3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ,Nat.mul_mod]; omega

private theorem proxy_unit (k p : ℕ) (hp : p%3 = 0) : (2^k*(4*p+1))%3 ≠ 0 := by
  rw [Nat.mul_mod]
  have : (4*p+1)%3 = 1 := by omega
  rw [this,Nat.mul_one,Nat.mod_mod]
  exact pow_two_unit k

private theorem odd_part (j : ℕ) (positive : 0 < j) :
    ∃ k p : ℕ, Odd p ∧ j = 2^k*p := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases isOdd : j%2=1
    · exact ⟨0,j,Nat.odd_iff.mpr isOdd,by simp⟩
    · obtain ⟨k,p,odd,form⟩ := ih (j/2) (by omega) (by omega)
      refine ⟨k+1,p,odd,?_⟩
      rw [show 2^(k+1)*p = 2*(2^k*p) by ring, ← form]
      omega

/-- Every positive original column has a genuine terminal unit. -/
theorem exists_ticket (j : ℕ) (positive : 0 < j) : ∃ z, Ticket j z := by
  by_cases unit : j%3 ≠ 0
  · exact ⟨_,Or.inl ⟨unit,rfl⟩⟩
  obtain ⟨k,p,odd,form⟩ := odd_part j positive
  have punit := pow_two_unit k
  have pmod : p%3 = 0 := by
    rw [form,Nat.mul_mod] at unit
    have a : 2^k%3=1 ∨ 2^k%3=2 := by omega
    rcases a with a|a <;> rw [a] at unit <;> omega
  have large : 3 ≤ p := by have := Nat.odd_iff.mp odd; omega
  exact ⟨_,Or.inr ⟨k,p,odd,large,pmod,form,rfl⟩⟩

/-- The terminal word itself transports the *first* ordinary hit by twelve ticks
on both channels. The multiple-of-three channel lands on its proxy at tick ten. -/
theorem ticket_shift {j z : ℕ} (ticket : Ticket j z) :
    2 < z ∧ z%3 ≠ 0 ∧ Shift 12 z j := by
  rcases ticket with ⟨unit,rfl⟩ | ⟨k,p,odd,large,md,rfl,rfl⟩
  · obtain ⟨a,b,_,d,_⟩ := terminal_facts false j unit
    exact ⟨a,b,d⟩
  · obtain ⟨a,b,_,d,_⟩ := terminal_facts true _ (proxy_unit k p md)
    exact ⟨a,b,shift_join d (proxy k p odd large)⟩

private theorem power_odd_unique (k l x y : ℕ) (hx : Odd x) (hy : Odd y)
    (eqn : 2^k*x=2^l*y) : k=l ∧ x=y := by
  induction k generalizing l with
  | zero =>
    cases l with
    | zero => simpa using eqn
    | succ l =>
      have := Nat.odd_iff.mp hx
      rw [pow_zero,Nat.one_mul,show 2^(l+1)*y=2*(2^l*y) by ring] at eqn
      omega
  | succ k ih =>
    cases l with
    | zero =>
      have := Nat.odd_iff.mp hy
      rw [pow_zero,Nat.one_mul,show 2^(k+1)*x=2*(2^k*x) by ring] at eqn
      omega
    | succ l =>
      rw [show 2^(k+1)*x=2*(2^k*x) by ring,show 2^(l+1)*y=2*(2^l*y) by ring] at eqn
      obtain ⟨rfl,rfl⟩ := ih l (by omega)
      exact ⟨rfl,rfl⟩

private theorem marker_disjoint {x y : ℕ} (ux : x%3 ≠ 0) (uy : y%3 ≠ 0) :
    terminal false x ≠ terminal true y := by
  intro eqn
  obtain ⟨i,hi,odd⟩ := (terminal_facts false x ux).2.2.2.2
  have even := (terminal_facts true y uy).2.2.2.2 i hi
  rw [eqn] at odd
  omega

/-- The last odd departure before clock ten distinguishes the two channels,
even if the two ordinary states at clock twelve happen to coincide. -/
theorem unique_source {i j z : ℕ} (a : Ticket i z) (b : Ticket j z) : i=j := by
  rcases a with ⟨ui,ai⟩ | ⟨k,p,_,_,mp,fi,ai⟩ <;>
    rcases b with ⟨uj,aj⟩ | ⟨l,s,_,_,ms,fj,aj⟩
  · exact ((terminal_facts false i ui).2.2.1).symm.trans
      ((congrArg (T^[12]) (ai.symm.trans aj)).trans (terminal_facts false j uj).2.2.1)
  · exact (marker_disjoint ui (proxy_unit l s ms) (ai.symm.trans aj)).elim
  · exact (marker_disjoint uj (proxy_unit k p mp) (aj.symm.trans ai)).elim
  · have eqn := ((terminal_facts true _ (proxy_unit k p mp)).2.2.1).symm.trans
      ((congrArg (T^[10]) (ai.symm.trans aj)).trans (terminal_facts true _ (proxy_unit l s ms)).2.2.1)
    have odd₁ : Odd (4*p+1) := ⟨2*p,by ring⟩
    have odd₂ : Odd (4*s+1) := ⟨2*s,by ring⟩
    obtain ⟨rfl,heq⟩ := power_odd_unique k l _ _ odd₁ odd₂ eqn
    have : p=s := by omega
    simp [fi,fj,this]

/-- One literal 1943-clock visit to the ticket gives the 1955-clock transfer. -/
theorem of_endpoint {i j z : ℕ} (ticket : Ticket j z) (hit : T^[1943] (buyer i) = z) :
    Shift 1955 (buyer i) j := by
  obtain ⟨large,_,last⟩ := ticket_shift ticket
  have u : 2 < T^[1943] (buyer i) := by rw [hit]; exact large
  exact shift_join (shift_of_word hit (fresh u)) last

/-- The native statement accepts only the ordinary 1943-step endpoint theorem on
the named ray. The large terminal unit supplies pre-root protection automatically. -/
theorem all_columns
    (select : ∀ y : ℕ, 2 < y → y%3 ≠ 0 → ∃ i, T^[1943] (buyer i) = y) :
    ∃ f : { j : ℕ // 0 < j } → ℕ, Function.Injective f ∧
      ∀ j, Shift 1955 (buyer (f j)) j.val := by
  classical
  have provides (j : { j : ℕ // 0 < j }) :
      ∃ i, Ticket j.val (T^[1943] (buyer i)) ∧ Shift 1955 (buyer i) j.val := by
    obtain ⟨z,ticket⟩ := exists_ticket j.val j.property
    obtain ⟨large,unit,_⟩ := ticket_shift ticket
    obtain ⟨i,hit⟩ := select z large unit
    exact ⟨i,hit.symm ▸ ticket,of_endpoint ticket hit⟩
  choose f hf hs using provides
  refine ⟨f,?_,hs⟩
  intro i j same
  apply Subtype.ext
  have at_i := hf i
  rw [same] at at_i
  exact unique_source at_i (hf j)

end CollatzConjecture.Ray29TwelveTenTransfer
