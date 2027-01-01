import Collatz.Community.Ledger.Lower16PhysicalAdjacent
namespace CollatzConjecture.Lower16AdjacentProgressions
open Lower16DutyEndpoints (X b)
open Lower16PhysicalAdjacent (First coarse)
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
private theorem crt {g p : ℕ} (cop : g.Coprime p) (gpos : 0<g) (ppos : 0<p) (f a : ℕ) :
    ∃ u v,f+g*u=a+p*v :=by
  let c:=Nat.chineseRemainder cop f a
  let n:=(c:ℕ)+g*p*(f+a+1)
  have gp : 0<g*p :=Nat.mul_pos gpos ppos
  have large : f+a+1≤n :=by
    have bound:=Nat.le_mul_of_pos_left (f+a+1) gp
    dsimp [n];omega
  have left : n≡f [MOD g] :=by
    change ((c:ℕ)+g*p*(f+a+1))%g=f%g
    rw [Nat.mul_assoc,Nat.add_mul_mod_self_left];exact c.property.1
  have right : n≡a [MOD p] :=by
    change ((c:ℕ)+g*p*(f+a+1))%p=a%p
    rw [Nat.mul_comm g p,Nat.mul_assoc,Nat.add_mul_mod_self_left];exact c.property.2
  obtain ⟨u,hu⟩:=left.symm.dvd'
  obtain ⟨v,hv⟩:=right.symm.dvd'
  exact ⟨u,v,by omega⟩

private theorem digit (j k : ℕ) : 3^j*(3^(j+1)+8*k)%8=3 :=by
  have rem : 3^(j+1)+8*k≡3^(j+1) [MOD 8] :=by change (_+8*k)%8=_%8;simp
  have odd : (9:ℕ)^j≡1^j [MOD 8] := (show (9:ℕ)≡1 [MOD 8] by decide).pow j
  have eq : 3^j*3^(j+1)=3*9^j :=by rw [←pow_add,show j+(j+1)=2*j+1 by omega,pow_succ,pow_mul];ring
  have tail : 3*9^j≡3 [MOD 8] :=by simpa only [one_pow,Nat.mul_one] using odd.mul_left 3
  have all:=rem.mul_left (3^j)
  rw [eq] at all
  exact all.trans tail

def stride (j : ℕ):=2048*(8*4^j)
theorem every (j seed m : ℕ) (odd : Odd m) : ∃ offset,∀ n,
    let t:=seed+m*(offset+stride j*n)
    First (b t) (9*b t-1) (64+2*j) :=by
  have g : Odd (3^39*m):=(show Odd (3^39:ℕ) by decide +kernel).mul odd
  have pos : 0 < m := odd.pos
  have cop : (3^39*m).Coprime 2048 :=g.coprime_two_right.pow_right 11
  obtain ⟨a,v,one⟩:=crt cop (by positivity) (by decide) (X seed) 499
  have g2 : Odd (2187*(3^39*m)):=(show Odd (2187:ℕ) by decide).mul g
  have cop2 : (2187*(3^39*m)).Coprime (8*4^j) :=by
    rw [show 8*4^j=2^(3+2*j) by rw [pow_add,pow_mul];rfl]
    exact g2.coprime_two_right.pow_right _
  obtain ⟨d,w,two⟩:=crt cop2 (by positivity) (by positivity) (531+2187*v) (4^j*3^(j+1))
  refine ⟨a+2048*d,?_⟩
  intro n
  let t:=seed+m*((a+2048*d)+stride j*n)
  let v' :=v+(3^39*m)*(d+(8*4^j)*n)
  let w' :=3^(j+1)+8*(w+(2187*(3^39*m))*n)
  have hit : X t=499+2048*v' :=by
    calc
      _ = (X seed+(3^39*m)*a)+2048*((3^39*m)*(d+(8*4^j)*n)) :=by dsimp [X,t,stride];ring
      _ = _ :=by rw [one];dsimp [v'];ring
  have run : 531+2187*v'=4^j*w' :=by
    calc
      _ = (531+2187*v+(2187*(3^39*m))*d)+(2187*(3^39*m))*(8*4^j)*n :=by dsimp [v'];ring
      _ = _ :=by rw [two];dsimp [w'];ring
  exact coarse hit run (digit j _)
#print axioms every
end CollatzConjecture.Lower16AdjacentProgressions
