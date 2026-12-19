import Collatz.Ledger.PowerPairedSpoke

/-!
# Earlier arrivals at a negative translate of every high trit multiple

Let u be any positive 3-unit. For s ≥ 40 an inverse address reaches
u, while its partner reaches 9·3^s u − 7. Their common clock b has
2b ≤ 3s+39. Four addresses suffice, using a variable number of turns
around the negative cycle with magnitudes 5,7,10.
-/
namespace CollatzConjecture.PowerPairedClock
open PowerSignedEntry (atTime odds lift count clock)
open PowerWindowDense (halves)
set_option maxHeartbeats 5600000
set_option maxRecDepth 65000
variable {u v y z s b i l m p n h k a x : ℕ}

def Arrival (u z b : ℕ) : Prop :=
  ∃ v, 0 < v ∧ shortcutStep^[b] v=u ∧ shortcutStep^[b] (9*v+2)=z

theorem Arrival.more (q : Arrival (2^a*u) z b) :
    Arrival u (shortcutStep^[a] z) (a+b) := by
  obtain ⟨v,w,d,r⟩:=q
  refine ⟨v,w,?_,?_⟩
  · rw [Function.iterate_add_apply,d,halves]
  rw [Function.iterate_add_apply,r]

/-- No hypothesis on how a negative trajectory terminates. -/
theorem address (e : b=i+l) (g : 0 < i) (d : 2^i*u%3=1)
    (r : m+2=3*2^l) :
    Arrival u (3^(odds b m+1)*u-atTime b m) b := by
  obtain ⟨a,rfl⟩ : ∃ a, i=a+1 := ⟨i-1,by omega⟩
  obtain ⟨v,t⟩ : ∃ v, 3*v+1=2^(a+1)*u := ⟨(2^(a+1)*u)/3,by omega⟩
  have t' := t
  rw [pow_succ',Nat.mul_assoc] at t'
  have f : 0 < v := by omega
  refine ⟨2^l*v,by positivity,?_,?_⟩
  · rw [e,Function.iterate_add_apply,halves,Function.iterate_succ_apply,
      odd (x:=v) (y:=2^a*u) (by omega) t',halves]
  have eq : 9*(2^l*v)+2+m=2^b*(3*u) := by
    calc
      _ = 9*(2^l*v)+(m+2) := by omega
      _ = 3*2^l*(3*v+1) := by rw [r];ring
      _ = _ := by rw [t,e,pow_add];ring
  have q:=lift eq
  rw [pow_succ, Nat.mul_assoc]
  omega

theorem seven_laps (k : ℕ) : atTime (3*k) 7=7 ∧ odds (3*k) 7=2*k := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Nat.mul_succ,Nat.mul_succ,clock,count,ih.1,ih.2,
      show atTime 3 7=7 by decide,show odds 3 7=2 by decide]
    exact ⟨rfl,rfl⟩

theorem address_seven (e : b=i+l) (g : 0 < i) (d : 2^i*u%3=1)
    (r : m+2=3*2^l) (hit : atTime h m=7) (o : odds h m=p)
    (dur : b=h+3*k) (step : s+1=p+2*k) :
    Arrival u (9*(3^s*u)-7) b := by
  have q:=address e g d r
  have hit' : atTime b m=7 := by rw [dur,clock,hit,(seven_laps k).1]
  have o' : odds b m=s+1 := by rw [dur,count,hit,o,(seven_laps k).2,step]
  rw [hit',o',show 3^(s+1+1)*u=9*(3^s*u) by ring] at q
  exact q

theorem two_period (d : 2^n*u%3=1) (r : ℕ) : 2^(n+2*r)*u%3=1 := by
  rw [pow_add,pow_mul,mul_comm (2^n),mul_assoc,Nat.mul_mod,d,Nat.pow_mod]
  norm_num

/-- Address settings l=2,8 for even s, and l=5,16 for odd s. -/
theorem seven_arrival (w : u%3 ≠ 0) (low : 40 ≤ s) :
    ∃ b, 2*b ≤ 3*s+39 ∧ Arrival u (9*(3^s*u)-7) b := by
  obtain ⟨n,e⟩ : ∃ n, s=2*n ∨ s=2*n+1 := ⟨s/2,by omega⟩
  rcases e with e|e
  · rcases unit w n with d|d
    · refine ⟨3*n+2,by omega,?_⟩
      exact address_seven (m:=10) (h:=2) (p:=1) (k:=n) (l:=2)
        (by omega) (by omega) (two_period d n) (by decide)
        (by decide +kernel) (by decide +kernel) (by omega) (by omega)
    refine ⟨3*n+9,by omega,?_⟩
    exact address_seven (m:=766) (h:=21) (p:=9) (k:=n-4) (l:=8)
      (by omega) (by omega) (two_period d n) (by decide)
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  rcases unit w n with d|d
  · refine ⟨3*n+7,by omega,?_⟩
    exact address_seven (m:=94) (h:=10) (p:=4) (k:=n-1) (l:=5)
      (by omega) (by omega) (two_period d (n+1)) (by decide)
      (by decide +kernel) (by decide +kernel) (by omega) (by omega)
  refine ⟨3*n+21,by omega,?_⟩
  exact address_seven (m:=196606) (h:=75) (p:=38) (k:=n-18) (l:=16)
    (by omega) (by omega) (two_period d (n+2)) (by decide)
    (by decide +kernel) (by decide +kernel) (by omega) (by omega)

#print axioms Arrival.more
#print axioms address
#print axioms seven_laps
#print axioms address_seven
#print axioms two_period
#print axioms seven_arrival
end CollatzConjecture.PowerPairedClock
