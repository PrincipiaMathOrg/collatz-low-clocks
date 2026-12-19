import Collatz.Ledger.PowerPairedLocked
import Collatz.Ledger.PowerWindowDense

/-!
# Removing every odd halving run of length at least five at a 3-adic unit

The true side of the least timed discrepancy may be either arm.
For t=2^(2j+1)u we choose either t/2 or an odd preimage
(2^b u−1)/3 of 2^(b−1)u. The other arm then has a negative
constant after b steps. One of two consecutive b always works.
-/
namespace CollatzConjecture.PowerPairedClock
open PowerWindowDense (halves)
set_option maxHeartbeats 4200000
set_option maxRecDepth 65000

variable {t x y z h a b m v u j k : ℕ}

theorem Sync.save (s : Sync x y) (r : shortcutStep^[a] t=x) (q : shortcutStep^[b] v=y)
    (l : b<a) : Ahead t v := by
  obtain ⟨p,e,w⟩:=s
  refine ⟨p+a,p+b,by omega,?_⟩
  rw [Function.iterate_add_apply,Function.iterate_add_apply shortcutStep p b v,r,q]
  exact ⟨e,w⟩

theorem Least.relay (L : Least (2^a*u) x y h) (pos : 0<v) (l : b<a)
    (r : shortcutStep^[b] v=u) (s : Ahead (9*(2^a*u)+2) (9*v+2)) : False := by
  rcases L.order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have k : a≤h := by
      by_contra! g
      obtain ⟨d,e⟩ : ∃ d, a=h+(d+1) := ⟨a-h-1,by omega⟩
      have z:=L.hit
      rw [e,pow_add,Nat.mul_assoc,halves,pow_succ',Nat.mul_assoc] at z
      omega
    apply L.failed
    apply s.meet.same.mpr
    apply L.prior pos (.inl ⟨rfl,rfl⟩ : Side v v (9*v+2))
    refine ⟨h-a+b,by omega,?_⟩
    have z:=L.hit
    rw [show h=h-a+a by omega,Function.iterate_add_apply,halves] at z
    rw [Function.iterate_add_apply,r,z]
  · apply L.transfer pos (.inr ⟨rfl,rfl⟩ : Side v (9*v+2) v) s
    exact ⟨a,b,(halves a u).trans r.symm⟩

theorem plus_two (j u : ℕ) : shortcutStep^[2*j] (9*(2^(2*j)*u)+2)=9*(3^j*u)+2 := by
  induction j generalizing u with
  | zero => simp
  | succ j ih =>
    have a : 9*(2^(2*(j+1))*u)+2=2*(18*(2^(2*j)*u)+1) := by ring
    have b : shortcutStep (18*(2^(2*j)*u)+1)=9*(2^(2*j)*(3*u))+2 := by
      apply odd
      · omega
      ring
    rw [show 2*(j+1)=2*j+2 by omega] at a ⊢
    have e : shortcutStep^[2] (9*(2^(2*j+2)*u)+2)=9*(2^(2*j)*(3*u))+2 :=
      (congrArg shortcutStep (even a)).trans b
    rw [Function.iterate_add_apply,e,ih,pow_succ (3:ℕ) j,Nat.mul_assoc (3^j)]

theorem plus_one (j u : ℕ) :
    shortcutStep^[2*j+1] (9*(2^(2*j+1)*u)+2)=9*(3^j*u)+1 := by
  rw [Function.iterate_succ_apply',pow_succ,Nat.mul_assoc,plus_two]
  apply even
  ring

theorem inverse (l : 0<b) (e : 2^b*u%3=1) :
    ∃ v, 0<v ∧ shortcutStep^[b] v=u ∧ shortcutStep^[b] (9*v+2)=3^(b+1)*u-1 := by
  obtain ⟨k,rfl⟩ : ∃ k, b=k+1 := ⟨b-1,by omega⟩
  obtain ⟨v,r⟩ : ∃ v, 3*v+1=2^(k+1)*u := ⟨(2^(k+1)*u)/3,by omega⟩
  have a:=r
  rw [pow_succ',Nat.mul_assoc] at a
  refine ⟨v,by omega,?_,?_⟩
  · rw [Function.iterate_succ_apply,odd (x:=v) (y:=2^k*u) (by omega) a,halves]
  have b : (9*v+2)+1=2^(k+1)*(3*u) := by
    calc
      _ = 3*(3*v+1) := by ring
      _ = _ := by rw [r];ring
  have q:=minus b
  rw [pow_succ (3:ℕ) (k+1),Nat.mul_assoc]
  omega

theorem unit (l : u%3≠0) (b : ℕ) : 2^b*u%3=1 ∨ 2^(b+1)*u%3=1 := by
  have r : ¬(3:ℕ) ∣ 2^b*u := by
    intro d
    rcases Nat.prime_three.dvd_mul.mp d with d|d
    · have:=Nat.prime_three.dvd_of_dvd_pow d
      omega
    omega
  rw [pow_succ',Nat.mul_assoc]
  omega

theorem Least.flip (L : Least (2^a*u) x y h) (r : shortcutStep^[a] (9*(2^a*u)+2)=z)
    (l : u%3≠0) (p : 0<b) (q : b+1<a)
    (f : Sync z (3^(b+1)*u-1)) (g : Sync z (3^(b+1+1)*u-1)) : False := by
  rcases unit l b with e|e
  · obtain ⟨v,w,s,t⟩:=inverse p e
    exact L.relay w (by omega) s (f.save r t (by omega))
  obtain ⟨v,w,s,t⟩:=inverse (by omega) e
  exact L.relay w q s (g.save r t q)

theorem Least.odd_power (L : Least (2^(2*j+1)*u) x y h)
    (l : 2≤j) (o : u%2=1) (d : u%3≠0) : False := by
  have a : 27≤9*(3^j*u) := by
    have p : 0<u := by omega
    have q : 3^1≤(3:ℕ)^j:=Nat.pow_le_pow_right (by decide) (by omega)
    have :=Nat.le_mul_of_pos_right (3^j) p
    omega
  have b : (3^j*u)%2=1 := by
    rw [Nat.mul_mod,o,Nat.pow_mod]
    norm_num
  rcases exits a b with f|⟨f,g⟩|⟨f,g⟩
  · have p : 0<u := by omega
    exact L.relay (v:=2^(2*j)*u) (by positivity)
      (by omega) (halves (2*j) u) (f.save (plus_one j u) (plus_two j u) (by omega))
  · apply L.flip (plus_one j u) d (b:=j) (by omega) (by omega)
    · rw [show 3^(j+1)*u=3*(3^j*u) by ring]
      exact f
    rw [show 3^(j+1+1)*u=9*(3^j*u) by ring]
    exact g
  · apply L.flip (plus_one j u) d (b:=j-1) (by omega) (by omega)
    · rw [show j-1+1=j by omega]
      exact f
    rw [show j-1+1=j by omega,show 3^(j+1)*u=3*(3^j*u) by ring]
    exact g

#print axioms Least.relay
#print axioms plus_one
#print axioms inverse
#print axioms Least.odd_power
end CollatzConjecture.PowerPairedClock
