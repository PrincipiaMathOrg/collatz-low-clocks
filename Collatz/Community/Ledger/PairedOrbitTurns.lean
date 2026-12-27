import Collatz.Community.Ledger.PairedGapTransfer

/-!
# Direct purchases for the two orbit covers

A root of x, doubled k times, meets the B ray after any number 21+j
of complete negative-five turns. The certificate checks one divisibility
and the strict integer price, allowing j and k to vary independently.
C indices with seven trits separately descend without using the H cover.
-/
namespace CollatzConjecture.PairedOrbitTurns
open PairedOrbitCover
open PairedGapTransfer (threshold factor band)
set_option maxHeartbeats 6000000
set_option maxRecDepth 50000

variable {x y v m q j k : ℕ} {P : ℕ → Prop} 

private theorem labels (h : ∀ P, Stable P → (P x ↔ P y)) : Same x y := by
  have i : Stable (fun z => Same z y) := by
    intro z
    constructor
    · rintro ⟨a,b,e⟩
      exact ⟨a,b+1,by rw [← Function.iterate_succ_apply,Function.iterate_succ_apply',
        e,Function.iterate_succ_apply']⟩
    rintro ⟨a,b,e⟩
    exact ⟨a+1,b,by rw [Function.iterate_succ_apply,e]⟩
  exact (h _ i).mpr ⟨0,0,rfl⟩

private theorem cross (h : ∀ P, Stable P → (P x ↔ P y))
    (p : Hit y m) (l : m ≤ q) : Hit x q := by
  rcases p with ⟨_,_,e⟩|⟨r,u,z,_,_,e⟩
  · exact .inl (labels fun P i => (h _ i).trans (invariantLabel_of_meet i e))
  exact .inr ⟨r,u,lt_of_lt_of_le z l,labels fun P i =>
    (h _ i).trans (invariantLabel_of_meet i e)⟩

private theorem turns (i : Stable P) {a b c d f g : ℕ} (p : 0 < x)
    (l : c ≤ a) (r : d ≤ b)
    (u : 2^f ∣ a) (v : 2^g ∣ b)
    (h : shortcutStep^[f] (a-c) = shortcutStep^[g] (b-d))
    (s : shortcutSlope f (a-c) * (a/2^f) = shortcutSlope g (b-d) * (b/2^g)) :
    P (a*x-c) ↔ P (b*x-d) := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  apply invariantLabel_of_meet i (i:=f) (j:=g)
  rw [Nat.mul_succ, Nat.mul_succ,
    show a*w+a-c = a-c+a*w by omega, show b*w+b-d = b-d+b*w by omega,
    shortcutIterate_add_mul_of_dvd u, shortcutIterate_add_mul_of_dvd v,h,s]

private theorem laps (i : Stable P) (p : 0 < x) (j : ℕ) :
    P (8^j*x-5) ↔ P (9^j*x-5) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    have z : 0 < 8^j*x := Nat.mul_pos (pow_pos (by decide) _) p
    have a : P (8*(8^j*x)-5) ↔ P (9*(8^j*x)-5) :=
      turns i (f:=3) (g:=0) z (by decide) (by decide) (by decide) (by decide)
        (by decide +kernel) (by decide +kernel)
    rw [pow_succ',Nat.mul_assoc,a,mul_left_comm 9,ih (by omega),pow_succ, Nat.mul_assoc]

private theorem binary (i : Stable P) (k x : ℕ) : P (2^k*x) ↔ P x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc]
    apply Iff.trans (i _) _
    rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega), Nat.mul_div_cancel_left _ (by decide)]
    exact ih

/-- Exact strict price at a dyadically lifted root. -/
theorem direct (q : ℕ) (div : 9^(21+j) ∣ 2^k*x+5)
    (cost : 8^j*(2^k*x+5) < 9^(21+j)*q) : Hit x q := by
  obtain ⟨s,e⟩ := div
  have h : 0 < s := Nat.pos_of_mul_pos_left (show 0 < 9^(21+j)*s by omega)
  have g : 8^j*s < q := by
    apply Nat.lt_of_mul_lt_mul_left (a:=9^(21+j))
    rw [mul_left_comm,← e]
    exact cost
  refine .inr ⟨_,Nat.mul_pos (pow_pos (by decide) _) h,g,labels ?_⟩
  intro P i
  unfold B
  rw [show 2^63*(8^j*s) = 8^(21+j)*s by
    rw [pow_add, Nat.mul_assoc]; rfl, laps i h,← e,Nat.add_sub_cancel]
  exact (binary i k x).symm

private theorem short (n : ℕ) : shortcutStep n ≤ 2*n := by
  unfold shortcutStep
  split <;> omega

private theorem steps (r n : ℕ) : shortcutStep^[r] n ≤ 2^r*n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply',pow_succ',Nat.mul_assoc]
    exact (short _).trans (Nat.mul_le_mul_left _ ih)

/-- The actual bound used at the center of a signed ray. A forward walk
    of arbitrary length and a dyadic lift use the same ordinary meet. -/
theorem capture {r : ℕ} (q : ℕ)
    (div : 9^(21+j) ∣ 2^k*shortcutStep^[r] x+5)
    (cost : 8^j*(2^k*shortcutStep^[r] x+5) < 9^(21+j)*q) : Hit x q :=
  cross (fun _ i => invariantLabel_iterate i r x) (direct q div cost) le_rfl

private theorem scaled (j : ℕ) : 8^(6*j)*2^j ≤ 9^(6*j) := by
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

private theorem scaled_cost {d z : ℕ} (slack : d ≤ z+j) :
    8^(6*j)*(2^d+5) ≤ 9^(6*j)*(2^z+5) := by
  have h := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) slack
  rw [pow_add] at h
  have p := Nat.two_pow_pos j
  have l : 2^d+5 ≤ 2^j*(2^z+5) := by
    rw [Nat.mul_add,mul_comm (2^j)]; omega
  apply (Nat.mul_le_mul_left (8^(6*j)) l).trans
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (scaled j)

private theorem prebound {r : ℕ} (p : 0 < x) :
    2^k*shortcutStep^[r] x+5 ≤ (2^(k+r)+5)*x := by
  have h := Nat.mul_le_mul_left (2^k) (steps r x)
  rw [pow_add,Nat.add_mul,Nat.mul_assoc]
  omega

/-- A certified H contact. Every six extra minus-five turns allow one
    more unit of total clock on the other side after 26 free units. -/
theorem cover_H {r : ℕ} (p : 0 < x)
    (d : k+r ≤ 26+j) (div : 9^(21+6*j) ∣ 2^k*shortcutStep^[r] x+5) :
    Hit x (x/2^40+1) := by
  apply capture _ div
  have u := Nat.mul_le_mul_left (8^(6*j)) (prebound (k:=k) (r:=r) p)
  have f := Nat.mul_le_mul_right x (scaled_cost d)
  rw [Nat.mul_assoc,Nat.mul_assoc] at f
  apply lt_of_le_of_lt (u.trans f)
  rw [pow_add,mul_comm (9^21),Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (pow_pos (by decide) _)

/-- A certified J contact for the full threshold, including every
    index that falls on the 257 tariff. -/
theorem cover_J {r : ℕ} (p : 0 < v)
    (d : k+r ≤ 19+j) (div : 9^(21+6*j) ∣ 2^k*shortcutStep^[r] (C v)+5) :
    Hit (C v) (threshold v) := by
  apply capture _ div
  have b := Nat.mul_le_mul_right v (band v).1
  have min : 1184256*v ≤ threshold v := by unfold threshold; rw [Nat.mul_assoc]; omega
  have u := Nat.mul_le_mul_left (8^(6*j)) (prebound (k:=k) (r:=r) (show 0 < C v by unfold C; omega))
  have f := Nat.mul_le_mul_right (C v) (scaled_cost d)
  rw [Nat.mul_assoc,Nat.mul_assoc] at f
  apply lt_of_le_of_lt (u.trans f)
  rw [pow_add,mul_comm (9^21),Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (by unfold C; omega) (pow_pos (by decide) _)

/-- No success of the two-clock test. Failure of a bounded search does
    not establish this predicate. -/
def Unseen (x b : ℕ) := ∀ j k r : ℕ, k+r ≤ b+j →
    ¬9^(21+6*j) ∣ 2^k*shortcutStep^[r] x+5

def Floor (x b : ℕ) := ∀ y, 0 < y → Same x y → b ≤ y

structure HardH (n : ℕ) : Prop where
  high : 1 < n
  least : Floor n n
  unseen : Unseen n 26

structure HardJ (v : ℕ) : Prop where
  pos : 0 < v
  low : 3∣v ∨ 32∣v
  reduced : ¬2187∣v
  least : ∀ u, 0 < u → Same (C v) (C u) → threshold v ≤ threshold u
  floor : Floor (C v) (2^40*threshold v)
  unseen : Unseen (C v) 19

private theorem change (e : Same x y) (p : Hit y m) (l : m ≤ q) : Hit x q := by
  obtain ⟨_,_,a⟩ := e
  exact cross (fun _ i => invariantLabel_of_meet i a) p l

theorem reduce_H (res : ∀ n, HardH n → Hit n (n/2^40+1)) :
    ∀ n, 0 < n → Hit n (n/2^40+1) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro pos
    by_contra bad
    have hi : 1 < n := by
      by_contra no
      have e : n=1 := by omega
      exact bad (.inl ⟨0,0,e⟩)
    apply bad
    apply res
    refine ⟨hi,?_,?_⟩
    · intro y o e
      exact Nat.le_of_not_gt fun l => bad (change e (ih y l o) (by omega))
    intro j k r d h
    exact bad (cover_H pos d h)

private theorem contract (p : 0 < v) : Same (C (2187*v)) (C (2048*v)) := by
  unfold C
  rw [← Nat.mul_assoc,← Nat.mul_assoc]
  apply labels
  intro P i
  exact turns i (f:=0) (g:=11) p (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)

private theorem cheaper (p : 0 < v) : threshold (2048*v)<threshold (2187*v) := by
  have a : factor (2048*v)=257 := by unfold factor; split_ifs <;> omega
  have b : factor (2187*v)=257 := by unfold factor; split_ifs <;> omega
  rw [threshold,threshold,a,b]
  omega

theorem reduce_J (h : ∀ n, 0 < n → Hit n (n/2^40+1))
    (res : ∀ v, HardJ v → Hit (C v) (threshold v)) :
    ∀ v, 0 < v → Hit (C v) (threshold v) := by
  classical
  suffices ∀ k, ∀ v, threshold v=k → 0 < v → Hit (C v) (threshold v) from
    fun v p => this _ v rfl p
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro v e p
    by_contra bad
    have cheap : ∀ u, 0 < u → Same (C v) (C u) → threshold v ≤ threshold u := by
      intro u a b
      exact Nat.le_of_not_gt fun lt => bad (change b (ih _ (lt.trans_eq e) u rfl a) lt.le)
    have large : Floor (C v) (2^40*threshold v) := by
      intro n pos m
      exact Nat.le_of_not_gt fun lt => bad (change m (h n pos) (by omega))
    apply bad
    apply res
    refine ⟨p,?_,?_,cheap,large,?_⟩
    · by_contra no
      have x : 32769 ≤ factor v := by unfold factor; split_ifs <;> omega
      have y := Nat.mul_le_mul_right v x
      have z := large _ (by unfold C; omega) ⟨0,0,rfl⟩
      unfold C threshold at z
      rw [Nat.mul_assoc 4608] at z
      omega
    · rintro ⟨w,rfl⟩
      have u : 0 < w := by omega
      exact (cheaper u).not_ge (cheap _ (by omega) (contract u))
    intro j k r d a
    exact bad (cover_J p d a)

/-- The same two ordinary orbit goals with the certified families removed.
    This equivalence does not assert either residual. -/
theorem covers_iff : Covers threshold ↔
    (∀ n, HardH n → Hit n (n/2^40+1)) ∧
    (∀ v, HardJ v → Hit (C v) (threshold v)) := by
  exact ⟨fun u => ⟨fun n g => u.1 n (by have := g.high; omega),fun v g => u.2 v g.pos⟩,
    fun u => ⟨reduce_H u.1,reduce_J (reduce_H u.1) u.2⟩⟩

#print axioms direct
#print axioms capture
#print axioms cover_H
#print axioms cover_J
#print axioms reduce_H
#print axioms reduce_J
#print axioms covers_iff
end CollatzConjecture.PairedOrbitTurns

/-!
# Every positive arithmetic progression has a subprogression in both orbit covers

The underlying mechanism is uniform throughout each subprogression.
One odd shortcut after stripping the binary factors yields an affine
family of ternary units. Choose a dyadic lift at the existing ternary
depth, then lift the free cofactor to any greater depth required to pay
the whole clock. The two subprogression constructions compose.
-/
namespace CollatzConjecture.PairedOrbitProgressions
open PairedOrbitCover
open PairedGapTransfer (threshold)
open PairedOrbitTurns (cover_J cover_H)
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
private theorem period (a : ℕ) :
    ∃ z : ℕ, 2^(2*3^a) = 1+3^(a+1)*z ∧ z%3=1 := by
  induction a with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ a ih =>
    obtain ⟨z,h,o⟩ := ih
    refine ⟨z + 3*(3^a*z*z + 3^a*3^a*z*z*z),?_,by omega⟩
    rw [pow_succ,←mul_assoc,pow_mul,h,pow_succ,pow_succ]
    ring

private theorem advance {a k u x : ℕ} (h : 2^k*x+5=3^(a+1)*u) :
    ∃ v : ℕ, 2^(k+2*3^a)*x+5=3^(a+1)*v ∧ v%3=(u+1)%3 := by
  obtain ⟨z,g,o⟩ := period a
  refine ⟨u+2^k*x*z,?_,?_⟩
  · rw [pow_add,g, Nat.mul_add (3^(a+1)),← h]
    ring
  have f : (2^k*x)%3=1 := by rw [pow_succ',Nat.mul_assoc] at h; omega
  rw [Nat.add_mod,Nat.mul_mod,f,o,one_mul]
  omega

private theorem lift (x : ℕ) (p : x%3=2) (a : ℕ) :
    ∃ k u : ℕ, 2^k*x+5=3^(a+1)*u := by
  induction a with
  | zero => exact ⟨1,(2*x+5)/3,by omega⟩
  | succ a ih =>
    obtain ⟨k,u,h⟩ := ih
    have done {k u : ℕ} (g : 2^k*x+5=3^(a+1)*u) (b : u%3=0) :
        ∃ k u : ℕ, 2^k*x+5=3^(a+1+1)*u := by
      obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero b
      exact ⟨k,m,by rw [pow_succ,Nat.mul_assoc]; exact g⟩
    by_cases z : u%3=0
    · exact done h z
    obtain ⟨v,g,b⟩ := advance h
    by_cases y : v%3=0
    · exact done g y
    obtain ⟨w,j,c⟩ := advance g
    exact done j (by omega)

private theorem split3 (d : ℕ) (p : 0 < d) :
    ∃ a v : ℕ, d = 3^a*v ∧ v%3≠0 := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases o : d%3=0
    · obtain ⟨a,v,e,f⟩ := ih (d/3) (by omega) (by omega)
      exact ⟨a+1,v,by rw [pow_succ', Nat.mul_assoc,← e]; omega,f⟩
    exact ⟨0,d,by simp,o⟩

private theorem linear (x d : ℕ) (p : d%3≠0) (a : ℕ) :
    ∃ l : ℕ, 3^a ∣ x+d*l := by
  induction a with
  | zero => exact ⟨0,by simp⟩
  | succ a ih =>
    obtain ⟨l,y,r⟩ := ih
    have extra : ∃ t : ℕ, 3 ∣ y+d*t := by
      by_cases f : y%3=0
      · exact ⟨0,by omega⟩
      by_cases g : (y+d)%3=0
      · exact ⟨1,by omega⟩
      refine ⟨2,Nat.dvd_of_mod_eq_zero ?_⟩
      by_cases i : y%3=1 <;> by_cases h : d%3=1 <;> omega
    obtain ⟨t,v,h⟩ := extra
    refine ⟨l+3^a*t,v,?_⟩
    rw [Nat.mul_add,← Nat.add_assoc,r,mul_left_comm d (3^a),← Nat.mul_add,h,pow_succ,
      Nat.mul_assoc]

private theorem unit (k v : ℕ) (u : v%3≠0) : (2^k*v)%3≠0 := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ',Nat.mul_assoc]; omega

/-- Match the existing trits just once. Then the remaining congruence
    can be lifted linearly with no change to the dyadic exponent. -/
theorem affine (x d : ℕ) (p : x%3=2) (o : 0 < d) :
    ∃ k : ℕ, ∀ M : ℕ, ∃ l : ℕ, ∀ n : ℕ,
      3^M ∣ 2^k*(x+3*d*(l+3^M*n))+5 := by
  obtain ⟨a,v,rfl,b⟩ := split3 d o
  obtain ⟨k,u,h⟩ := lift x p a
  refine ⟨k,fun M => ?_⟩
  obtain ⟨l,g,e⟩ := linear u _ (unit k v b) M
  refine ⟨l, fun n => ⟨3^(a+1)*(g+2^k*v*n),?_⟩⟩
  calc
    _ = (2^k*x+5)+3^(a+1)*(2^k*v)*(l+3^M*n) := by rw [pow_succ]; ring
    _ = 3^(a+1)*((u+2^k*v*l)+2^k*v*3^M*n) := by rw [h]; ring
    _ = _ := by rw [e]; ring

private theorem split2 (h : ℕ) (p : 0 < h) :
    ∃ b u : ℕ, h = 2^b*u ∧ u%2=1 := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases o : h%2=0
    · obtain ⟨a,v,e,f⟩ := ih (h/2) (by omega) (by omega)
      exact ⟨a+1,v,by rw [pow_succ', Nat.mul_assoc,← e]; omega,f⟩
    exact ⟨0,h,by simp,by omega⟩

private theorem binary (x b : ℕ) : shortcutStep^[b] (2^b*x) = x := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply,pow_succ',Nat.mul_assoc, shortcutStep,
      ite_eq_left (by rw [Nat.even_iff]; omega), Nat.mul_div_cancel_left _ (by decide), ih]

private theorem odd_turn {u : ℕ} (o : u%2=1) :
    (shortcutStep u)%3=2 ∧ ∀ d n : ℕ, shortcutStep (u+2*d*n)=shortcutStep u+3*d*n := by
  unfold shortcutStep
  rw [ite_eq_right (by rw [Nat.even_iff]; omega)]
  refine ⟨by omega,?_⟩
  intro d n
  rw [Nat.mul_assoc 2,Nat.mul_assoc 3 d,ite_eq_right (by rw [Nat.even_iff]; omega)]
  omega

/-- Every positive progression contains an entire H progression. -/
theorem progression_H (h d : ℕ) (p : 0 < h) (o : 0 < d) :
    ∃ l m : ℕ, 0 < m ∧ ∀ n : ℕ,
      Hit (h+d*(l+m*n)) ((h+d*(l+m*n))/2^40+1) := by
  obtain ⟨b,u,rfl,z⟩ := split2 h p
  obtain ⟨c,f⟩ := odd_turn z
  obtain ⟨k,a⟩ := affine _ d c o
  let j := k+(b+1)
  let M := 2*(21+6*j)
  obtain ⟨l,y⟩ := a M
  refine ⟨2^(b+1)*l,2^(b+1)*3^M,Nat.mul_pos (Nat.two_pow_pos _) (pow_pos (by decide) _),?_⟩
  intro n
  apply cover_H (j:=j) (k:=k) (r:=b+1) (by omega) (by unfold j; omega)
  have eq : 2^b*u+d*(2^(b+1)*l+2^(b+1)*3^M*n) =
      2^b*(u+2*d*(l+3^M*n)) := by rw [pow_succ]; ring
  rw [eq,Function.iterate_succ_apply',binary,f]
  have w := y n
  rw [show 9^(21+6*j)=3^M by unfold M; rw [pow_mul]; rfl]
  exact w

/-- The same result for the stricter J threshold. -/
theorem progression_J (h d : ℕ) (p : 0 < h) (o : 0 < d) :
    ∃ l m : ℕ, 0 < m ∧ ∀ n : ℕ,
      Hit (C (h+d*(l+m*n))) (threshold (h+d*(l+m*n))) := by
  obtain ⟨c,f⟩ := odd_turn (show C h%2=1 by unfold C; omega)
  obtain ⟨k,a⟩ := affine _ (2^66*d) c (by omega)
  let M := 2*(21+6*k)
  obtain ⟨l,y⟩ := a M
  refine ⟨l,3^M,pow_pos (by decide) _,?_⟩
  intro n
  apply cover_J (j:=k) (k:=k) (r:=1) (by omega) (by omega)
  have eq : C (h+d*(l+3^M*n)) = C h+2*(2^66*d)*(l+3^M*n) := by
    unfold C
    rw [Nat.mul_add, Nat.mul_assoc 2,Nat.mul_assoc (2^66),←Nat.mul_assoc 2]
    omega
  rw [eq,Function.iterate_one,f]
  rw [show 9^(21+6*k)=3^M by unfold M; rw [pow_mul]; rfl]
  exact y n

def Rich (P : ℕ → Prop) := ∀ h d, 0 < h → 0 < d →
    ∃ l m : ℕ, 0 < m ∧ ∀ n : ℕ, P (h+d*(l+m*n))

private theorem inter {P Q : ℕ → Prop} (p : Rich P) (q : Rich Q) :
    Rich (fun x => P x ∧ Q x) := by
  intro h d a b
  obtain ⟨l,m,g,u⟩ := p h d a b
  obtain ⟨i,j,f,v⟩ := q (h+d*l) (d*m) (by omega) (Nat.mul_pos b g)
  refine ⟨l+m*i,m*j,Nat.mul_pos g f,?_⟩
  intro n
  constructor
  · rw [show l+m*i+m*j*n = l+m*(i+j*n) by ring]
    exact u _
  rw [show h+d*(l+m*i+m*j*n) = h+d*l+d*m*(i+j*n) by ring]
  exact v _

private theorem translate {P : ℕ → Prop} (p : Rich P) (a b : ℕ) (z : 0 < b) :
    Rich (fun x => P (a+b*x)) := by
  intro h d u v
  have g := Nat.mul_pos z u
  obtain ⟨l,m,f,w⟩ := p (a+b*h) (b*d) (by omega) (Nat.mul_pos z v)
  refine ⟨l,m,f,fun n => ?_⟩
  dsimp only
  rw [show a+b*(h+d*(l+m*n))=a+b*h+b*d*(l+m*n) by ring]
  exact w _

def Both (x : ℕ) := Hit x (x/2^40+1) ∧ Hit (C x) (threshold x)

theorem both : Rich Both :=
  inter (P:=fun x => Hit x (x/2^40+1)) (Q:=fun x => Hit (C x) (threshold x))
    progression_H progression_J

/-- Even a finite list of positive-slope affine forms cannot force
    a failed orbit cover on a whole arithmetic progression. -/
theorem simultaneous (L : List (ℕ × ℕ)) (pos : ∀ a ∈ L, 0 < a.2) :
    Rich (fun x => ∀ a ∈ L, Both (a.1+a.2*x)) := by
  induction L with
  | nil =>
    intro h d _ _
    exact ⟨0,1,by decide,by simp⟩
  | cons a L ih =>
    have q := ih (fun w z => pos w (List.mem_cons_of_mem _ z))
    have y := inter (translate both a.1 a.2 (pos a (List.mem_cons_self ..))) q
    intro h d u v
    obtain ⟨l,m,g,w⟩ := y h d u v
    refine ⟨l,m,g,fun n b e => ?_⟩
    rcases List.mem_cons.mp e with rfl|z
    · exact (w n).1
    exact (w n).2 _ z

#print axioms affine
#print axioms progression_H
#print axioms progression_J
#print axioms both
#print axioms simultaneous
end CollatzConjecture.PairedOrbitProgressions
