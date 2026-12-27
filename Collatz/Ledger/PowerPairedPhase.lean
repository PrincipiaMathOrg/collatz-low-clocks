import Collatz.Ledger.PowerPairedAddress

/-!
# Paying at all three phases of the negative cycle and at −1

Given a long halving run on a 3-unit, the successful arm of a
least discrepancy cannot lead to any of these matched exits.
-/
namespace CollatzConjecture.PowerPairedClock
open PowerSignedEntry (atTime odds lift count clock)
set_option maxHeartbeats 4600000
set_option maxRecDepth 65000
variable {u v y z s b i l m p n h k a x j c : ℕ}

theorem one_arrival (w : u%3 ≠ 0) (p : 0 < s) :
    ∃ b, b ≤ s+2 ∧ Arrival u (3^(s+1)*u-1) b := by
  rcases unit w s with d|d
  · obtain ⟨v,f,r,q⟩:=inverse p d
    exact ⟨s,by omega,v,f,r,q⟩
  have q:=address (b:=s+2) (l:=1) (m:=4) (by omega) (by omega) d (by decide)
  have e : atTime (s+2) 4=1 ∧ odds (s+2) 4=s := by
    have r:=PowerSignedEntry.laps
      (show PowerSignedEntry.Cycle 1 1 1 from .inl ⟨rfl,rfl,rfl⟩) s
    rw [one_mul] at r
    rw [add_comm s,clock,count,show atTime 2 4=1 by decide,show odds 2 4=0 by decide,zero_add]
    exact r
  rw [e.1,e.2] at q
  exact ⟨s+2,le_rfl,q⟩

theorem unit_scale (w : u%3 ≠ 0) (a : ℕ) : (2^a*u)%3 ≠ 0 := by
  intro e
  have q:=unit w a
  rw [pow_succ',Nat.mul_assoc] at q
  omega

theorem phase_arrival (w : u%3 ≠ 0) (p : 41 ≤ s) (d : c=5 ∨ c=7 ∨ c=10) :
    ∃ b, 2*b ≤ 3*s+40 ∧ Arrival u (9*(3^s*u)-c) b := by
  have lo : 0 < u := by omega
  rcases d with rfl|rfl|rfl
  · obtain ⟨b,l,q⟩:=seven_arrival (unit_scale w 2) (s:=s-1) (by omega)
    refine ⟨2+b,by omega,?_⟩
    have g:=q.more
    have r : 9*(3^(s-1)*(2^2*u))-7+7=2^2*(9*(3^(s-1)*u)) := by
      have : 0 < 3^(s-1)*u := by positivity
      rw [show 9*(3^(s-1)*(2^2*u))=36*(3^(s-1)*u) by ring]
      omega
    have e:=lift r
    rw [show atTime 2 7=5 by decide,show odds 2 7=1 by decide,
      show 3^1*(9*(3^(s-1)*u))=9*(3^s*u) by
        rw [←show (3:ℕ)^(s-1+1)=3^s by rw [show s-1+1=s by omega]]; ring] at e
    rw [show 9*(3^s*u)-5=shortcutStep^[2] (9*(3^(s-1)*(2^2*u))-7) by omega]
    exact g
  · obtain ⟨b,l,q⟩:=seven_arrival w (s:=s) (by omega)
    exact ⟨b,by omega,q⟩
  obtain ⟨b,l,q⟩:=seven_arrival (unit_scale w 1) (s:=s-1) (by omega)
  refine ⟨1+b,by omega,?_⟩
  have r : 9*(3^(s-1)*(2^1*u))-7+7=2^1*(9*(3^(s-1)*u)) := by
    have : 0 < 3^(s-1)*u := by positivity
    rw [show 9*(3^(s-1)*(2^1*u))=18*(3^(s-1)*u) by ring]
    omega
  have e:=lift r
  rw [show atTime 1 7=10 by decide,show odds 1 7=1 by decide,
    show 3^1*(9*(3^(s-1)*u))=9*(3^s*u) by
      rw [←show (3:ℕ)^(s-1+1)=3^s by rw [show s-1+1=s by omega]]; ring] at e
  rw [show 9*(3^s*u)-10=shortcutStep^[1] (9*(3^(s-1)*(2^1*u))-7) by omega]
  exact q.more

theorem Least.arrival (L : Least (2^(2*j)*u) x y h)
    (a : Arrival u z b) (l : b < 2*j) (g : Sync (9*(3^j*u)+2) z) : False := by
  obtain ⟨v,f,e,r⟩:=a
  exact L.relay f l e (g.save (plus_two j u) r l)

theorem Least.one (L : Least (2^(2*j)*u) x y h) (w : u%3 ≠ 0)
    (p : 0 < s) (l : s+2 < 2*j) (g : Sync (9*(3^j*u)+2) (3^(s+1)*u-1)) : False := by
  obtain ⟨b,k,q⟩:=one_arrival w p
  exact L.arrival q (by omega) g

theorem Least.phase (L : Least (2^(2*j)*u) x y h) (w : u%3 ≠ 0)
    (p : 41 ≤ s) (d : c=5 ∨ c=7 ∨ c=10) (l : 3*s+40 < 4*j)
    (g : Sync (9*(3^j*u)+2) (9*(3^s*u)-c)) : False := by
  obtain ⟨b,k,q⟩:=phase_arrival w p d
  exact L.arrival q (by omega) g

theorem Least.seven (L : Least (2^(2*j)*u) x y h) (w : u%3 ≠ 0)
    (p : 40 ≤ j) (g : Sync (9*(3^j*u)+2) (9*(3^j*u)-7)) : False := by
  obtain ⟨b,k,q⟩:=seven_arrival w p
  exact L.arrival q (by omega) g

#print axioms one_arrival
#print axioms phase_arrival
#print axioms Least.arrival
#print axioms Least.one
#print axioms Least.phase
#print axioms Least.seven
end CollatzConjecture.PowerPairedClock
