import Collatz.Ledger.PowerTritData

/-!
# A finite route for every input, with a length bound per binary digit

The route is in the augmented relation with the directed steps
27x to 9x. It is not a claim about ordinary stopping times.
-/
namespace CollatzConjecture.PowerTritRecursion
open PowerTritRoute (Step Path Block)
set_option maxHeartbeats 5400000
set_option maxRecDepth 65000

variable {n m x y a b k j : ℕ}

theorem ordinary (h : 1 < n) (e : n%2=0 ∨ n%4=1 ∨ n%3=2) : Block n := by
  rcases e with q|q|q
  · have g : Step n n (n/2) 0 := by
      simpa only [show 2*(n/2)=n by omega] using Step.half (m:=n) (n/2)
    exact ⟨n/2,1,0,by omega,by omega,by decide,by decide,.cons g (.stay _)⟩
  · have g : Step n n (2*((3*n+1)/4)) 0 := .odd (by omega) (by omega)
    exact ⟨(3*n+1)/4,2,0,by omega,by omega,by decide,by decide,
      .cons g (.cons (.half _) (.stay _))⟩
  have g : Step n n ((2*n-1)/3) 0 := .back (by omega) (by omega)
  exact ⟨(2*n-1)/3,1,0,by omega,by omega,by decide,by decide,.cons g (.stay _)⟩

theorem three (h : 1 < n) (r : n%8=3) (u : n%32≠27) : Block n := by
  let z:=(9*n+5)/8
  have g : Step n n ((3*n+1)/2) 0 := .odd (by omega) (by omega)
  have f : Step n ((3*n+1)/2) (2*z) 0 := .odd (by omega) (by unfold z;omega)
  have e : 8*z=9*n+5 := by unfold z;omega
  by_cases t : z%2=0
  · have k : Step n z (z/2) 0 := by
      simpa only [show 2*(z/2)=z by omega] using Step.half (m:=n) (z/2)
    exact ⟨z/2,4,0,by omega,by omega,by decide,by decide,
      .cons g (.cons f (.cons (.half _) (.cons k (.stay _))))⟩
  have s : Step n z (2*((3*z+1)/4)) 0 := .odd (by omega) (by omega)
  exact ⟨(3*z+1)/4,5,0,by omega,by omega,by decide,by decide,
    .cons g (.cons f (.cons (.half _) (.cons s (.cons (.half _) (.stay _)))))⟩

theorem block (h : 1 < n) : Block n := by
  by_cases g : n%2=0 ∨ n%4=1 ∨ n%3=2
  · exact ordinary h g
  by_cases e : n%8=3 ∧ n%32≠27
  · exact three h e.1 e.2
  have a : n%24=7 ∨ n%24=15 ∨ n%96=27 ∨ n%96=91 := by omega
  rcases a with a|a|a|a
  · rw [show n=24*(n/24)+7 by omega]
    exact PowerTritData.Row7.block _
  · rw [show n=24*(n/24)+15 by omega]
    exact PowerTritData.Row15.block _
  · rw [show n=96*(n/96)+27 by omega]
    exact PowerTritData.Row27.block _
  rw [show n=96*(n/96)+91 by omega]
  exact PowerTritData.Row91.block _

theorem blocks (p : 0<n) (j : ℕ) :
    ∃ y l k, 0<y ∧ (y=1 ∨ 16^j*y ≤ 15^j*n) ∧ l ≤ 181*j ∧ k ≤ 16*j ∧ Path n n y l k := by
  induction j generalizing n with
  | zero => exact ⟨n,0,0,p,.inr (by simp),by simp,by simp,.stay _⟩
  | succ j ih =>
    by_cases h : n=1
    · exact ⟨n,0,0,p,.inl h,by omega,by omega,.stay _⟩
    obtain ⟨x,a,b,q,d,c,r,g⟩:=block (n:=n) (by omega)
    obtain ⟨y,i,t,s,e,f,u,w⟩:=ih q
    refine ⟨y,a+i,b+t,s,?_,by omega,by omega,g.append (w.mono (by omega))⟩
    rcases e with l|l
    · exact .inl l
    right
    calc
      16^(j+1)*y=16*(16^j*y) := by ring
      _ ≤ 16*(15^j*x) := Nat.mul_le_mul_left _ l
      _ = 15^j*(16*x) := by ring
      _ ≤ 15^j*(15*n) := Nat.mul_le_mul_left _ d
      _ = 15^(j+1)*n := by ring

theorem halve (p : 0<n) :
    ∃ y l k, 0<y ∧ (y=1 ∨ 2*y ≤ n) ∧ l ≤ 1991 ∧ k ≤ 176 ∧ Path n n y l k := by
  obtain ⟨y,l,k,q,r,s,t,g⟩:=blocks p 11
  refine ⟨y,l,k,q,?_,s,t,g⟩
  rcases r with z|z
  · exact .inl z
  right
  norm_num at z
  omega

/-- Path length and number of additional comparisons for every binary size. -/
theorem route (p : 0<n) (b : n ≤ 2^j) :
    ∃ l k, l ≤ 1991*j ∧ k ≤ 176*j ∧ Path n n 1 l k := by
  induction j generalizing n with
  | zero =>
    have h : n=1 := by norm_num at b;omega
    subst n
    exact ⟨0,0,by simp,by simp,.stay 1⟩
  | succ j ih =>
    obtain ⟨y,a,c,q,r,s,t,g⟩:=halve p
    have l : y ≤ 2^j := by
      rw [pow_succ] at b
      have u : 0<2^j := by positivity
      omega
    obtain ⟨i,k,h,e,w⟩:=ih q l
    exact ⟨a+i,c+k,by omega,by omega,g.append (w.mono (by omega))⟩

theorem total (p : 0<n) : ∃ l k, Path n n 1 l k := by
  obtain ⟨l,k,_,_,w⟩:=route p (Nat.lt_two_pow_self (n:=n)).le
  exact ⟨l,k,w⟩

#print axioms ordinary
#print axioms three
#print axioms block
#print axioms blocks
#print axioms halve
#print axioms route
#print axioms total
end CollatzConjecture.PowerTritRecursion
