import Collatz.Ledger.PowerRayUnit

/-!
# An explicit clock bound for each ternary unit

At 4^b x the signed comparison admits two different input
positions. The residue of x modulo 3 determines which position
to use. Each full turn of the ternary congruence changes the
binary test by a generator of the order-four subgroup modulo 16.
-/
namespace CollatzConjecture.PowerSignedClock
open PowerRayUnit (odd)
set_option maxHeartbeats 5000000
set_option maxRecDepth 45000

variable {s b x y z d : ℕ}

def limit (s : ℕ) := s+2+4*3^s
def Place (s t : ℕ) := 3^s ∣ t+1 ∨ 3^(s+1) ∣ t+2
def Good (y : ℕ) := y%16=3 ∨ y%8=5
def Clock (s x b : ℕ) := s+2 ≤ b ∧ Place s (4^b*x) ∧ Good (3^b*x)

theorem period (s : ℕ) : 4^(3^s) ≡ 1 [MOD 3^(s+1)] := by
  have f : ∀ i : ℕ, ∃ j : ℕ, 4^(3^i)=1+3^(i+1)*j := by
    intro i
    induction i with
    | zero => exact ⟨1,rfl⟩
    | succ i ih =>
      obtain ⟨j,e⟩:=ih
      refine ⟨j+3^(i+1)*j^2+3^(2*i+1)*j^3,?_⟩
      rw [pow_succ 3 i,pow_mul,e]
      ring
  obtain ⟨j,e⟩:=f s
  rw [e]
  exact Nat.add_mul_mod_self_left _ _ _

theorem keep (t : Place s y) (c : z ≡ y [MOD 3^(s+1)]) : Place s z := by
  rcases t with t|t
  · left
    have v:=c.of_dvd (pow_dvd_pow 3 (by omega : s ≤ s+1))
    exact Nat.modEq_zero_iff_dvd.mp ((v.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr t))
  right
  exact Nat.modEq_zero_iff_dvd.mp ((c.add_right 2).trans (Nat.modEq_zero_iff_dvd.mpr t))

theorem initial (s : ℕ) (u : x%3≠0) :
    ∃ b, s+2 ≤ b ∧ Place s (4^b*x) := by
  have p : 3 ≤ 3^(s+1) := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 1 ≤ s+1)
  have dvd : 3 ∣ 3^(s+1) := dvd_pow_self _ (by omega)
  obtain ⟨a,l,e⟩:=WalletTernaryPower.scaled (s+1) (3^(s+1)-1) x (2*(s+2))
    (Or.inr (by omega)) (by omega)
  have g : 3^(s+1) ∣ 2^a*x+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    refine (e.add_right 1).trans ?_
    rw [Nat.sub_add_cancel (by omega)]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  by_cases h : a%2=0
  · refine ⟨a/2,by omega,.inl ?_⟩
    rw [show (4:ℕ)=2^2 by decide,←pow_mul,show 2*(a/2)=a by omega]
    exact dvd_trans (pow_dvd_pow 3 (by omega : s ≤ s+1)) g
  refine ⟨(a+1)/2,by omega,.inr ?_⟩
  rw [show (4:ℕ)=2^2 by decide,←pow_mul,show 2*((a+1)/2)=a+1 by omega,pow_succ' 2 a]
  rw [show 2*2^a*x+2=2*(2^a*x+1) by ring]
  exact dvd_mul_of_dvd_right g _

theorem short (s : ℕ) (u : x%3≠0) :
    ∃ b, s+2 ≤ b ∧ b < s+2+3^s ∧ Place s (4^b*x) := by
  obtain ⟨a,l,e⟩:=initial s u
  let d:=3^s
  let b:=s+2+(a-(s+2))%d
  have z:=Nat.mod_lt (a-(s+2)) (by positivity : 0<d)
  refine ⟨b,by unfold b;omega,by change b<s+2+d; unfold b;omega,keep e ?_⟩
  have t : a=b+d*((a-(s+2))/d) := by
    unfold b
    rw [Nat.add_assoc,Nat.mod_add_div,Nat.add_sub_of_le l]
  have m : 4^a ≡ 4^b [MOD 3^(s+1)] := by
    calc
      _ = 4^b*(4^d)^((a-(s+2))/d) := by rw [←pow_mul,←pow_add,←t]
      _ ≡ 4^b*1^((a-(s+2))/d) [MOD 3^(s+1)] := ((period s).pow _).mul_left _
      _ = 4^b := by simp
  exact m.symm.mul_right _

theorem phase (s : ℕ) : 3^(3^s) ≡ 3 [MOD 16] ∨ 3^(3^s) ≡ 11 [MOD 16] := by
  induction s with
  | zero => left;decide
  | succ s ih =>
    rw [pow_succ 3 s,pow_mul]
    rcases ih with h|h
    · exact .inr ((h.pow 3).trans (by decide))
    exact .inl ((h.pow 3).trans (by decide))

theorem choose (o : y%2=1) (a : d ≡ 3 [MOD 16] ∨ d ≡ 11 [MOD 16]) :
    ∃ j ≤ 3, Good (d^j*y) := by
  have f : ∀ c r : Fin 16, (c.val=3 ∨ c.val=11) → r.val%2=1 →
      ∃ j : Fin 4, (c.val^j.val*r.val)%16=3 ∨ (c.val^j.val*r.val)%8=5 := by
    decide +kernel
  let c : Fin 16:=⟨d%16,by omega⟩
  let r : Fin 16:=⟨y%16,by omega⟩
  obtain ⟨j,h⟩:=f c r (by unfold Nat.ModEq at a;exact a) (by dsimp [r];omega)
  have v : d ≡ c.val [MOD 16] := by simp [c,Nat.ModEq]
  have w : y ≡ r.val [MOD 16] := by simp [r,Nat.ModEq]
  have g:=(v.pow j.val).mul w
  refine ⟨j.val,by omega,?_⟩
  rcases h with h|h
  · exact .inl (Eq.trans g h)
  exact .inr (Eq.trans (g.of_dvd (by decide : 8 ∣ 16)) h)

theorem bounded (s : ℕ) (o : x%2=1) (u : x%3≠0) :
    ∃ b, b ≤ limit s ∧ Clock s x b := by
  obtain ⟨b,l,m,e⟩:=short s u
  obtain ⟨j,a,g⟩:=choose (odd x b o) (phase s)
  have h:=Nat.mul_le_mul_left (3^s) a
  refine ⟨3^s*j+b,by unfold limit;omega,by omega,keep e ?_,?_⟩
  · rw [pow_add 4,pow_mul 4,Nat.mul_assoc]
    simpa only [one_pow,one_mul] using ((period s).pow j).mul_right (4^b*x)
  rw [pow_add,pow_mul,Nat.mul_assoc]
  exact g

#print axioms period
#print axioms short
#print axioms choose
#print axioms bounded
end CollatzConjecture.PowerSignedClock
