import Collatz.Community.Ledger.PreparedUpperDeepConditioningNow
import Collatz.Community.Ledger.PreparedMersenneClockSync

namespace CollatzConjecture.PreparedUpperExactContactCylinderNow
open Function
open PreparedPureUpperSharpNow (U)
open PureUpperMersenneEntry (b)
open private periodic_power from Collatz.Community.Ledger.PreparedDyadicPhases
set_option maxHeartbeats 6000000
set_option maxRecDepth 9000

private theorem odd_count_shift (K x d : ℕ) :
    shortcutOddCount K (x+2^K*d)=shortcutOddCount K x := by
  induction K generalizing x d with
  | zero => simp [shortcutOddCount]
  | succ K ih =>
    have hs : x+2^(K+1)*d=x+2*(2^K*d) := by rw [pow_succ];ring
    rw [shortcutOddCount_succ_mod,shortcutOddCount_succ_mod,hs,shortcutStep_add_two_mul]
    have hp : (x+2*(2^K*d))%2=x%2 := by omega
    rw [hp]
    by_cases hx : x%2=0
    · simp only [hx,ite_true,one_mul,add_zero]
      exact ih (shortcutStep x) d
    · simp only [hx,ite_false]
      rw [show 3*(2^K*d)=2^K*(3*d) by ring,ih]

/-- Given synchronization headroom, exact equal-clock contact is preserved
in both directions by a grade shift whose exponential ratio is 1 mod 2^K. -/
theorem equal_contact_shift (K t h d w : ℕ) (ht : K≤t) (hh : 1≤h)
    (hw : (3:ℕ)^(42*d)=1+2^K*w) :
    (shortcutStep^[K] (U t)=shortcutStep^[K] (3^h-1)) ↔
    (shortcutStep^[K] (U (t+d))=shortcutStep^[K] (3^(h+42*d)-1)) := by
  have hb : b (t+d)=b t+42*d := by unfold b;ring
  have h17 : 17≤(3:ℕ)^(b t) := by
    have h := Nat.pow_le_pow_right (by decide : 1≤(3:ℕ)) (show 3≤b t by unfold b;omega)
    omega
  have hpos : 0<(3:ℕ)^h := by positivity
  have hx : U (t+d)=U t+2^K*(3^(b t)*w) := by
    unfold U
    rw [hb,pow_add,hw,Nat.mul_add,Nat.mul_one]
    rw [show 3^b t*(2^K*w)=2^K*(3^b t*w) by ring]
    omega
  have hy : (3:ℕ)^(h+42*d)-1=(3^h-1)+2^K*(3^h*w) := by
    rw [pow_add,hw,Nat.mul_add,Nat.mul_one]
    rw [show 3^h*(2^K*w)=2^K*(3^h*w) by ring]
    omega
  let p := b t+shortcutOddCount K (U t)
  let q := h+shortcutOddCount K (3^h-1)
  have hU : shortcutStep^[K] (U (t+d))=shortcutStep^[K] (U t)+3^p*w := by
    rw [hx,shortcutIterate_add_two_pow_mul]
    dsimp only [p]
    rw [pow_add]
    ring
  have hR : shortcutStep^[K] (3^(h+42*d)-1)=shortcutStep^[K] (3^h-1)+3^q*w := by
    rw [hy,shortcutIterate_add_two_pow_mul]
    dsimp only [q]
    rw [pow_add]
    ring
  constructor
  · intro hit
    have hs := (PreparedMersenneClockSync.pure_upper t h K K (by omega) hit).2.1
    have he : p=q := hs
    rw [hU,hR,hit,he]
  · intro hit
    have hs := (PreparedMersenneClockSync.pure_upper (t+d) (h+42*d) K K (by omega) hit).2.1
    change b (t+d)+shortcutOddCount K (U (t+d))=
      h+42*d+shortcutOddCount K (3^(h+42*d)-1) at hs
    rw [hb,hx,hy,odd_count_shift,odd_count_shift] at hs
    have he : p=q := by dsimp [p,q];omega
    rw [hU,hR,he] at hit
    omega

def capped (t h K : ℕ) : Prop :=
  ∃ I J : ℕ, I≤K ∧ J≤K ∧ shortcutStep^[I] (U t)=shortcutStep^[J] (3^h-1)

private theorem capped_iff (t h K : ℕ) (ht : K≤t) :
    capped t h K ↔ shortcutStep^[K] (U t)=shortcutStep^[K] (3^h-1) := by
  constructor
  · rintro ⟨I,J,hI,hJ,hit⟩
    have hm : max I J≤K := max_le hI hJ
    have hs := PreparedMersenneClockSync.pure_upper t h I J (by omega) hit
    rw [hs.1] at hit
    have hk : K=(K-J)+J := by omega
    calc
      _ = shortcutStep^[K-J] (shortcutStep^[J] (U t)) := by rw [←iterate_add_apply,←hk]
      _ = shortcutStep^[K-J] (shortcutStep^[J] (3^h-1)) := by rw [hit]
      _ = _ := by rw [←iterate_add_apply,←hk]
  · intro hit
    exact ⟨K,K,le_rfl,le_rfl,hit⟩

/-- Entire refined phase: no isolated accidental equalities on the tail,
for any positive starting Mersenne exponent, including negative offsets
relative to b(t). Independent clocks are allowed. -/
theorem capped_dyadic_stride (m H t h v : ℕ) (ht : m+3+H≤t) (hh : 1≤h) :
    capped t h (m+3+H) ↔
    capped (t+2^(m+H)*v) (h+42*(2^(m+H)*v)) (m+3+H) := by
  let A : ℕ := 3^42
  let z : ℕ := (A-1)/8
  let K := m+3+H
  have ha : A=1+8*z := by decide +kernel
  have hz : z%2=1 := by decide +kernel
  obtain ⟨u,_,hu⟩ := PreparedDyadicPhases.dyadic_power A z ha hz (m+H)
  obtain ⟨w,hw⟩ := periodic_power A (2^(m+H)) (2^(m+H+3)) u hu v
  have hw' : (3:ℕ)^(42*(2^(m+H)*v))=1+2^K*w := by
    rw [pow_mul (3:ℕ) 42 (2^(m+H)*v)]
    change A^(2^(m+H)*v)=1+2^K*w
    rw [hw]
    have hk : m+H+3=K := by dsimp [K];omega
    rw [hk]
  rw [capped_iff _ _ _ ht,capped_iff _ _ _ (by omega)]
  exact equal_contact_shift K t h (2^(m+H)*v) w ht hh hw'

/-- All indices in a given refined fibre have the same capped-contact
truth value throughout the synchronization tail. -/
theorem capped_phase_iff (m H r N c i j : ℕ) (hr : m+3+H≤r) (hc : 1≤c)
    (hij : i%2^H=j%2^H) :
    capped (r+2^m*N*i) (c+42*(2^m*N*i)) (m+3+H) ↔
    capped (r+2^m*N*j) (c+42*(2^m*N*j)) (m+3+H) := by
  let a := i%2^H
  have hi : i=a+2^H*(i/2^H) := (Nat.mod_add_div i (2^H)).symm
  have hj : j=a+2^H*(j/2^H) := by
    dsimp [a]
    rw [hij]
    exact (Nat.mod_add_div j (2^H)).symm
  let t := r+2^m*N*a
  let h := c+42*(2^m*N*a)
  have hi' : r+2^m*N*i=t+2^(m+H)*(N*(i/2^H)) := by
    conv_lhs => rw [hi]
    rw [pow_add]
    dsimp [t]
    ring
  have hj' : r+2^m*N*j=t+2^(m+H)*(N*(j/2^H)) := by
    conv_lhs => rw [hj]
    rw [pow_add]
    dsimp [t]
    ring
  have hhi : c+42*(2^m*N*i)=h+42*(2^(m+H)*(N*(i/2^H))) := by
    conv_lhs => rw [hi]
    rw [pow_add]
    dsimp [h]
    ring
  have hhj : c+42*(2^m*N*j)=h+42*(2^(m+H)*(N*(j/2^H))) := by
    conv_lhs => rw [hj]
    rw [pow_add]
    dsimp [h]
    ring
  rw [hi',hj',hhi,hhj]
  have ht : m+3+H≤t := by dsimp [t];omega
  have hh : 1≤h := by dsimp [h];omega
  exact (capped_dyadic_stride m H t h (N*(i/2^H)) ht hh).symm.trans
    (capped_dyadic_stride m H t h (N*(j/2^H)) ht hh)

open SymbolicAffineFairBits SymbolicFiniteFailureNow
open SymbolicPreparedFailureMassNow SymbolicFiniteWordMassNow SymbolicSurvivalDirectNow
open SymbolicAffineMerger (step)
open private sym_iff from Collatz.Community.Ledger.SymbolicPreparedFailureMassNow
noncomputable section

/-- A forward-closed actual contact on its dyadic phase cannot be
an accidental isolated meeting. This upgrades bad-phase containment
to equality whenever the contact propagation is known. -/
theorem exact_failure_phases (f : ℕ → ℤ) (delta : Delta f) (s : State) (H X : ℕ)
    (hprop : ∀ i : ℕ, step^[H] (f i)=step^[H] (other s (f i)) →
      step^[H] (f (i+2^H))=step^[H] (other s (f (i+2^H)))) :
    failures f s H X=syms (badPhases f delta s H) (2^H) X := by
  ext i
  constructor
  · exact fun hi => failures_subset f delta s H X hi
  intro hi
  obtain ⟨hir,hib⟩ := Finset.mem_filter.mp hi
  apply Finset.mem_filter.mpr
  refine ⟨hir,?_⟩
  intro hmi
  obtain ⟨w,hw,hwi⟩ := (sym_iff f delta s H i).1 hib
  have hlen := ((mem_bad s H w).1 hw).1
  have hphase : (i+2^H)%2^H=i%2^H := by
    rw [Nat.add_mod]
    simp
  have hwj : follows s (f (i+2^H)) w := (phase_iff f delta s w _).2 (by
    rw [hlen,hphase]
    simpa only [hlen] using (phase_iff f delta s w i).1 hwi)
  obtain ⟨u,hu,hfu⟩ := delta H i
  have hneq : f i≠f (i+2^H) := by
    intro he
    have hzero : (2:ℤ)^H*u=0 := by rw [←he] at hfu;omega
    have hu0 : u=0 := (mul_eq_zero.mp hzero).resolve_left (by positivity)
    omega
  have hab := two_meetings s (f i) (f (i+2^H)) w hwi hwj hneq
    (by simpa only [hlen] using hmi) (by simpa only [hlen] using hprop i hmi)
  exact ((mem_bad s H w).1 hw).2 hab

/-- On an exact full dyadic block with contact propagation, the actual
failure fraction is precisely the symbolic survival mass. -/
theorem exact_period_mass (f : ℕ → ℤ) (delta : Delta f) (s : State) (H : ℕ)
    (hprop : ∀ i : ℕ, step^[H] (f i)=step^[H] (other s (f i)) →
      step^[H] (f (i+2^H))=step^[H] (other s (f (i+2^H)))) :
    ((failures f s H (2^H)).card:ℝ)/(2:ℝ)^H=surv absorb H s := by
  rw [exact_failure_phases f delta s H _ hprop]
  have he : syms (badPhases f delta s H) (2^H) (2^H)=badPhases f delta s H := by
    ext i
    simp only [syms,Finset.mem_filter,Finset.mem_range]
    constructor
    · rintro ⟨hi,hm⟩
      simpa only [Nat.mod_eq_of_lt hi] using hm
    · intro hm
      have hi := badPhases_lt f delta s H i hm
      exact ⟨hi,by simpa only [Nat.mod_eq_of_lt hi] using hm⟩
  rw [he,badPhases_card,bad_mass]

#print axioms exact_failure_phases
#print axioms exact_period_mass
end

#print axioms equal_contact_shift
#print axioms capped_dyadic_stride
#print axioms capped_phase_iff
end CollatzConjecture.PreparedUpperExactContactCylinderNow
