import Collatz.Community.Ledger.Ray40IntervalGeometry

/- Physical first-contact bound from n-47ff87dca4. The two arm clocks are
independent. No upper bound on the old tariff follows from a lower bound
on the physical helper. -/
namespace CollatzConjecture.Ray40ContactFloor
open Function

set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def oddSteps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => oddSteps n (shortcutStep x) + (if Even x then 0 else 1)

private theorem odd_next {x : ℕ} (h : ¬Even x) :
    2*shortcutStep x=3*x+1 := by
  rw [shortcutStep,if_neg h]
  rw [Nat.even_iff] at h
  omega

private theorem even_next {x : ℕ} (h : Even x) :
    2*shortcutStep x=x := by
  rw [shortcutStep,if_pos h]
  rw [Nat.even_iff] at h
  omega

private theorem tail {y n : ℕ} (dy : 2^(n+1) ∣ y+1) :
    ¬Even y ∧ 2^n ∣ shortcutStep y+1 := by
  obtain ⟨t,ht⟩ := dy
  rw [pow_succ' (2:ℕ) n,Nat.mul_assoc] at ht
  have odd : ¬Even y := by rw [Nat.even_iff]; omega
  refine ⟨odd,3*t,?_⟩
  have link := odd_next odd
  rw [show 2^n*(3*t)=3*(2^n*t) by ac_rfl]
  omega

theorem count_le (n x : ℕ) : oddSteps n x≤n := by
  induction n generalizing x with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have lt := ih (shortcutStep x)
    rw [oddSteps]
    split <;> omega

theorem count_add (b n x : ℕ) :
    oddSteps (b+n) x = oddSteps b (shortcutStep^[n] x) + oddSteps n x := by
  induction n generalizing x with
  | zero => simp [oddSteps]
  | succ n ih =>
    rw [←Nat.add_assoc b n 1,oddSteps,iterate_succ_apply,ih,oddSteps,Nat.add_assoc]

/-- If the right path is all odd, any equal-time preimage is the input
itself or an affine expansion by a power of three with restricted offset. -/
theorem sync {b x y : ℕ} (dy : 2^b ∣ y+1)
    (meet : shortcutStep^[b] x=shortcutStep^[b] y) :
    ∃ s r : ℕ, x=s*y+r ∧ 3^(oddSteps b x)*s=3^b ∧
      ((s=1 ∧ r=0) ∨ (3≤ s ∧ r+2≤ s)) := by
  induction b generalizing x y with
  | zero =>
    change x=y at meet
    exact ⟨1,0,by omega,rfl,Or.inl ⟨rfl,rfl⟩⟩
  | succ b ih =>
    obtain ⟨yo,d⟩ := tail dy
    have hy := odd_next yo
    rw [iterate_succ_apply shortcutStep b x,iterate_succ_apply shortcutStep b y] at meet
    obtain ⟨s,r,eq,pow,shape⟩ := ih d meet
    have link : 2*shortcutStep x=3*(s*y)+s+2*r := by
      rw [eq,show 2*(s*shortcutStep y+r)=s*(2*shortcutStep y)+2*r by ring,hy]
      ring
    rw [oddSteps]
    by_cases xe : Even x
    · rw [if_pos xe,Nat.add_zero]
      have hx := even_next xe
      refine ⟨s*3,s+2*r,?_,?_,Or.inr ?_⟩
      · rw [show s*3*y=3*(s*y) by ac_rfl]
        omega
      · rw [←Nat.mul_assoc,pow,pow_succ]
      · omega
    · rw [if_neg xe]
      have hx := odd_next xe
      refine ⟨s,x-s*y,by omega,?_,by omega⟩
      rw [pow_succ' (3:ℕ) (oddSteps b (shortcutStep x)),Nat.mul_assoc,pow,pow_succ']

private def Good (q h z : ℕ) : Prop :=
  0<h ∧ (h+1)*q≤z ∧ (h=4 → 6*q≤z) ∧ (h=8 → 12*q≤z)

private theorem even_back {q h z : ℕ} (ok : Good q h z) :
    Good q (2*h) (2*z) := by
  obtain ⟨hp,sz,four,_⟩ := ok
  refine ⟨by omega,?_,?_,?_⟩
  · rw [Nat.add_mul,Nat.mul_assoc,one_mul]
    rw [Nat.add_mul,one_mul] at sz
    omega
  · intro e
    rw [show h=2 by omega] at sz
    omega
  · intro e
    have := four (by omega)
    omega

private theorem odd_back {q h z r t : ℕ} (ok : Good q h z)
    (zh : z=3*t) (rh : 3*r+1=2*h) : Good q r (2*t) := by
  obtain ⟨hp,sz,_,_⟩ := ok
  refine ⟨by omega,?_,by omega,by omega⟩
  have scale : 3*((r+1)*q)=2*((h+1)*q) := by
    rw [←Nat.mul_assoc,←Nat.mul_assoc,show 3*(r+1)=2*(h+1) by omega]
  omega

private theorem undo {x n z h q M : ℕ} (hit : shortcutStep^[n] x=z+h)
    (ok : Good q h z) (div : M*3^(oddSteps n x) ∣ z) :
    ∃ u r : ℕ, x=u+r ∧ M ∣ u ∧ Good q r u := by
  induction n generalizing x M with
  | zero =>
    rw [oddSteps,pow_zero,Nat.mul_one] at div
    exact ⟨z,h,hit,div,ok⟩
  | succ n ih =>
    rw [iterate_succ_apply] at hit
    rw [oddSteps] at div
    by_cases xe : Even x
    · rw [if_pos xe,Nat.add_zero] at div
      obtain ⟨u,r,eq,mu,g⟩ := ih hit div
      have link := even_next xe
      exact ⟨2*u,2*r,by omega,dvd_mul_of_dvd_right mu 2,even_back g⟩
    · rw [if_neg xe,pow_succ' (3:ℕ) (oddSteps n (shortcutStep x)),←Nat.mul_assoc] at div
      obtain ⟨u,r,eq,mu,g⟩ := ih hit div
      obtain ⟨j,hj⟩ := mu
      have hu : u=3*(M*j) := by rw [hj]; ac_rfl
      have link := odd_next xe
      have step : 3*(x-2*(M*j))+1=2*r := by omega
      exact ⟨2*(M*j),x-2*(M*j),by omega,dvd_mul_of_dvd_right (dvd_mul_right M j) 2,
        odd_back g hu step⟩

private theorem late {b n k q x : ℕ} (dq : 3^k ∣ q) (dy : 2^b ∣ q+1)
    (depth : oddSteps (b+n) x+1≤b+k)
    (meet : shortcutStep^[b+n] x=shortcutStep^[b] (3*q+2)) :
    ∃ u r : ℕ, x=u+r ∧ 9 ∣ u ∧ Good q r u := by
  have ydiv : 2^b ∣ (3*q+2)+1 := by
    rw [show 3*q+2+1=3*(q+1) by omega]
    exact dvd_mul_of_dvd_right dy _
  rw [iterate_add_apply] at meet
  obtain ⟨s,r,eq,pow,shape⟩ := sync ydiv meet
  have hit : shortcutStep^[n] x=(3*s)*q+(2*s+r) := by rw [eq]; ring
  have gd : Good q (2*s+r) ((3*s)*q) :=
    ⟨by omega,Nat.mul_le_mul_right q (by omega),
     fun he => Nat.mul_le_mul_right q (by omega),fun he => Nat.mul_le_mul_right q (by omega)⟩
  have div : 9*3^(oddSteps n x) ∣ 3*s*q := by
    rw [count_add] at depth
    let t := oddSteps b (shortcutStep^[n] x)
    have z : 3^t*(9*3^(oddSteps n x)) ∣ 3^t*(3*s*q) := by
      have l : 3^t*(9*3^(oddSteps n x))=3^(t+oddSteps n x+2) := by
        rw [pow_add,pow_add,show (3:ℕ)^2=9 by decide]
        ac_rfl
      have rhs : 3^t*(3*s*q)=3^(b+1)*q := by
        rw [show 3^t*(3*s*q)=3*(3^t*s)*q by ac_rfl,show 3^t*s=3^b from pow,pow_succ' (3:ℕ) b]
      rw [l,rhs]
      apply (Nat.pow_dvd_pow 3 (show t+oddSteps n x+2≤b+1+k by dsimp only [t]; omega)).trans
      rw [pow_add]
      exact Nat.mul_dvd_mul_left _ dq
    exact Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<(3:ℕ)^t) z
  exact undo hit gd div

private theorem longer {q d : ℕ} (dy : 2^d ∣ q+1) :
    2^d*(shortcutStep^[d] (3*q+2)+1)=3^(d+1)*(q+1) := by
  have law (n y : ℕ) (dv : 2^n ∣ y+1) :
      2^n*(shortcutStep^[n] y+1)=3^n*(y+1) := by
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      obtain ⟨odd,rest⟩ := tail dv
      have link : 2*(shortcutStep y+1)=3*(y+1) := by have := odd_next odd; omega
      rw [iterate_succ_apply,pow_succ' (2:ℕ) n,Nat.mul_assoc,ih _ rest,
          show 2*(3^n*(shortcutStep y+1))=3^n*(2*(shortcutStep y+1)) by ac_rfl,
          link,pow_succ (3:ℕ) n,Nat.mul_assoc]
  have eq : 3*q+2+1=3*(q+1) := by omega
  have fit : 2^d ∣ 3*q+2+1 := by rw [eq]; exact dvd_mul_of_dvd_right dy _
  rw [law d _ fit,eq,pow_succ (3:ℕ) d,Nat.mul_assoc]

private theorem early {a d q x : ℕ} (dy : 2^(a+d) ∣ q+1) (dp : 0<d)
    (meet : shortcutStep^[a] x=shortcutStep^[a+d] (3*q+2)) :
    2*(3*q+2)≤2*x ∧ (x=shortcutStep^[d] (3*q+2) ∨ 12*q+8≤x) := by
  have ys : 2^d ∣ q+1 := (Nat.pow_dvd_pow 2 (show d≤a+d by omega)).trans dy
  let y := shortcutStep^[d] (3*q+2)
  have eq : 2^d*(y+1)=3^(d+1)*(q+1) := longer ys
  have dv : 2^a ∣ y+1 := by
    rw [pow_add,Nat.mul_comm (2^a) (2^d)] at dy
    apply Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<(2:ℕ)^d)
    rw [eq]
    exact dvd_mul_of_dvd_right dy _
  have size : 9*(q+1)≤2*(y+1) := by
    have p (j : ℕ) (jp : 1≤j) : 9*2^j ≤ 2*3^(j+1) := by
      induction j, jp using Nat.le_induction with
      | base => decide
      | succ i _ ih =>
        rw [pow_succ (2:ℕ) i,pow_succ (3:ℕ) (i+1)]
        omega
    have z := Nat.mul_le_mul_right (q+1) (p d dp)
    rw [Nat.mul_assoc 9,Nat.mul_assoc 2,←eq] at z
    exact Nat.le_of_mul_le_mul_left
      (by simpa only [mul_left_comm (2^d) 9,mul_left_comm (2^d) 2] using z :
        2^d*(9*(q+1)) ≤ 2^d*(2*(y+1))) (by positivity : 0<(2:ℕ)^d)
  rw [iterate_add_apply] at meet
  obtain ⟨s,r,link,_,caseset⟩ := sync dv meet
  rcases caseset with ⟨rfl,rfl⟩ | ⟨big,_⟩
  · rw [one_mul,add_zero] at link
    exact ⟨by omega,Or.inl link⟩
  · have large := Nat.mul_le_mul_right y big
    exact ⟨by omega,Or.inr (by omega)⟩

private theorem not_upper {q c d : ℕ} (qu : 9 ∣ q) (cu : c%9=1)
    (dy : 2^d ∣ q+1) (dp : 0<d) :
    9*c-1 ≠ shortcutStep^[d] (3*q+2) := by
  intro hit
  have eq := longer dy
  rw [←hit,show 9*c-1+1=9*c by omega] at eq
  obtain ⟨j,rfl⟩ : ∃ j, d=j+1 := ⟨d-1,by omega⟩
  have e : 2^(j+1)*c=3^j*(q+1) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<9)
    rw [show 9*(2^(j+1)*c)=2^(j+1)*(9*c) by ac_rfl,eq]
    rw [show j+1+1=2+j by omega,pow_add (3:ℕ) 2,show (3:ℕ)^2=9 by decide,Nat.mul_assoc]
  cases j with
  | zero => norm_num at e; omega
  | succ i =>
    have dv : 3 ∣ 2^(i+1+1)*c := by
      rw [e,pow_succ' (3:ℕ) i,Nat.mul_assoc]
      exact dvd_mul_right _ _
    have := ((by decide : Nat.Coprime 3 2).pow_right _).dvd_of_dvd_mul_left dv
    omega

/-- Contact through the first side of an eligible comparison. -/
theorem first {a b k q c : ℕ} (dq : 3^k ∣ q) (dy : 2^b ∣ q+1)
    (depth : oddSteps a c+1≤b+k)
    (meet : shortcutStep^[a] c=shortcutStep^[b] (3*q+2)) :
    1+2*q≤c := by
  by_cases ord : b≤a
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ord
    obtain ⟨u,r,eq,_,hp,sz,_,_⟩ := late dq dy depth meet
    have bound := Nat.mul_le_mul_right q (show 2≤r+1 by omega)
    omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show a≤b by omega)
    have := (early dy (by omega) meet).1
    omega

/-- Contact through the second side. Equality is achieved by the
previous two-step block when 27 divides q. -/
theorem second {a b k q c : ℕ} (hk : 2≤k) (dq : 3^k ∣ q) (dy : 2^b ∣ q+1)
    (cu : c%9=1) (depth : oddSteps a (9*c-1)+1≤b+k)
    (meet : shortcutStep^[a] (9*c-1)=shortcutStep^[b] (3*q+2)) :
    3+4*q≤3*c := by
  have qu : 9∣q := (Nat.pow_dvd_pow 3 hk).trans dq
  by_cases ord : b≤a
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le ord
    obtain ⟨u,r,eq,du,hp,sz,_,eight⟩ := late dq dy depth meet
    by_cases h : r=8
    · have := eight h
      omega
    · have bound := Nat.mul_le_mul_right q (show 12≤r+1 by omega)
      omega
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show a≤b by omega)
    have dp : 0<d := by omega
    rcases (early dy dp meet).2 with h | h
    · exact (not_upper qu cu ((Nat.pow_dvd_pow 2 (show d≤a+d by omega)).trans dy) dp h).elim
    · omega

theorem sharp {q : ℕ} (h : 27 ∣ q) :
    ∃ c : ℕ, 0<c ∧ c%9=1 ∧ 3*c=3+4*q ∧
      shortcutStep^[2] c=1+q ∧ shortcutStep^[2] (9*c-1)=3*q+2 := by
  obtain ⟨t,rfl⟩ := h
  obtain ⟨l,r⟩ := Ray40IntervalGeometry.terminal_arms (by decide : 0<1) (9*t)
  change shortcutStep^[2] (1+4*(9*t))=1+3*(9*t) at l
  change shortcutStep^[2] (9*(1+4*(9*t))-1)=2+9*(9*t) at r
  exact ⟨1+4*(9*t),by omega,by omega,by omega,l.trans (by omega),r.trans (by omega)⟩

#print axioms count_le
#print axioms count_add
#print axioms sync
#print axioms first
#print axioms second
#print axioms sharp
end CollatzConjecture.Ray40ContactFloor
