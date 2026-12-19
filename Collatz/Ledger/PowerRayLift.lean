import Collatz.Ledger.PowerRayUniversal

/-!
# Moving the exponent along the dyadic residues

Multiplying an odd argument by 81 fixes it modulo 16 and visits
every lift of that residue modulo 1024. Six successive choices
of a bit suffice. This only uses the assumed common period four.
-/
namespace CollatzConjecture.PowerRayLift
open PowerPairTransfer (Inv)
open PowerRayUniversal (Pair Period later)
open ThreeHeightSixGateCertificates (Form endpoint value)
open private label endpoint_value from Collatz.Community.Ledger.ThreeHeightSixGateCertificates
set_option maxRecDepth 68000
set_option maxHeartbeats 6400000

variable {P : ℕ → Prop} {x r j k s d n p b : ℕ}

def Hit (x r p : ℕ) := ∃ d : ℕ, 81^d*x%p=r%p

theorem step (h : Hit x r p) (e : 81^d ≡ p+1 [MOD 2*p])
    (b : ∀ y : ℕ, y%p=r%p → y%(2*p)=r%(2*p) ∨ ((p+1)*y)%(2*p)=r%(2*p)) :
    Hit x r (2*p) := by
  obtain ⟨j,hj⟩:=h
  rcases b _ hj with t|t
  · exact ⟨j,t⟩
  refine ⟨d+j,?_⟩
  rw [pow_add,Nat.mul_assoc]
  exact (e.mul_right _).trans (show (p+1)*(81^j*x) ≡ r [MOD 2*p] from t)

theorem bit (pos : p>0) (v : 2∣p) (o : r%2=1) (y : ℕ) (e : y%p=r%p) :
    y%(2*p)=r%(2*p) ∨ ((p+1)*y)%(2*p)=r%(2*p) := by
  have eq : y%2=1 := by
    rw [←Nat.mod_mod_of_dvd y v,e,Nat.mod_mod_of_dvd r v,o]
  have rep : ∀ x : ℕ, x%(2*p)=x%p+p*((x/p)%2) := by
    intro x
    have h : x=x%p+p*((x/p)%2)+(2*p)*((x/p)/2) := by
      calc
        _ = x%p+p*(x/p) := (Nat.mod_add_div x p).symm
        _ = x%p+p*((x/p)%2+2*((x/p)/2)) :=
          congrArg (fun z=>x%p+p*z) (Nat.mod_add_div (x/p) 2).symm
        _ = _ := by ring
    calc
      _ = (x%p+p*((x/p)%2)+(2*p)*((x/p)/2))%(2*p) := congrArg (·%(2*p)) h
      _ = _ := by
        rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt]
        have a:=Nat.mod_lt x pos
        have b : (x/p)%2=0 ∨ (x/p)%2=1 := by omega
        rcases b with b|b <;> rw [b] <;> simp <;> omega
  have a : ((p+1)*y)%(2*p)=(y%(2*p)+p)%(2*p) := by
    have hy : 2*(y/2)+1=y := by omega
    have f : (p+1)*y=y+p+(2*p)*(y/2) := by
      calc
        _ = y+p*y := by ring
        _ = y+p*(2*(y/2)+1) := by rw [hy]
        _ = _ := by ring
    rw [f,Nat.add_mul_mod_self_left,Nat.mod_add_mod]
  rw [a,rep y,rep r,e]
  have u : (y/p)%2=0 ∨ (y/p)%2=1 := by omega
  have w : (r/p)%2=0 ∨ (r/p)%2=1 := by omega
  have l : r%p < p:=Nat.mod_lt r (by omega)
  rcases u with u|u <;> rcases w with w|w <;> rw [u,w] <;> simp only [mul_zero,mul_one,add_zero]
  · exact .inl trivial
  · exact .inr (Nat.mod_eq_of_lt (by omega))
  · right
    rw [show r%p+p+p=r%p+2*p by omega,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  exact .inl trivial

theorem reach (h : x%16=r%16) (o : r%2=1) : Hit x r 1024 := by
  have a : Hit x r 16 := ⟨0,by simpa using h⟩
  have a : Hit x r 32 := step (d:=1) (p:=16) a (by decide +kernel)
    (bit (by decide) (by decide) o)
  have a : Hit x r 64 := step (d:=2) (p:=32) a (by decide +kernel)
    (bit (by decide) (by decide) o)
  have a : Hit x r 128 := step (d:=4) (p:=64) a (by decide +kernel)
    (bit (by decide) (by decide) o)
  have a : Hit x r 256 := step (d:=8) (p:=128) a (by decide +kernel)
    (bit (by decide) (by decide) o)
  have a : Hit x r 512 := step (d:=16) (p:=256) a (by decide +kernel)
    (bit (by decide) (by decide) o)
  have a : Hit x r 1024 := step (d:=32) (p:=512) a (by decide +kernel)
    (bit (by decide) (by decide) o)
  exact a

theorem meet (inv : Inv P) (f g : Form) (j k : ℕ)
    (p : 2^j∣f.slope) (q : 2^j∣g.slope) (e : endpoint f j=endpoint g j) :
    P (value f k) ↔ P (value g k) := by
  have a:=label inv j (value f k)
  have b:=label inv j (value g k)
  rw [endpoint_value _ _ _ p,e] at a
  rw [endpoint_value _ _ _ q] at b
  exact a.trans b.symm

def F (P : ℕ → Prop) (x : ℕ) := P (1+x)

theorem stretch (h : Period P s) (f : 3^s ∣ x) (d : ℕ) :
    F P x ↔ F P (81^d*x) := by
  obtain ⟨n,rfl⟩:=f
  induction d with
  | zero => simp
  | succ d ih =>
    refine ih.trans ?_
    have g : Pair P s (81^d*n) := h _
    unfold F
    unfold Pair at g
    rw [show 81^d*(3^s*n)=3^s*(81^d*n) by ring,
        show 81^(d+1)*(3^s*n)=3^(s+4)*(81^d*n) by ring]
    exact g.symm

theorem promote (h : Period P s) (f : 3^s ∣ x) (li : x%16=r%16)
    (o : r%2=1) (small : r < 1024) (gate : ∀ n : ℕ, F P (r+1024*n) ↔ F P (b*(r+1024*n))) :
    F P x ↔ F P (b*x) := by
  obtain ⟨d,a⟩:=reach li o
  have p : r < 1024 → 81^d*x=r+1024*(81^d*x/1024) := by omega
  have l:=stretch h f d
  have m:=stretch h (dvd_mul_of_dvd_right f b) d
  rw [show 81^d*(b*x)=b*(81^d*x) by ring] at m
  refine l.trans (Iff.trans ?_ m.symm)
  rw [p small]
  exact gate _

#print axioms step
#print axioms reach
#print axioms meet
#print axioms stretch
#print axioms promote
end CollatzConjecture.PowerRayLift
