import Collatz.Community.Ledger.PairedOrbitTurns

/-!
# Late J contacts invisible to the unbounded signed test

The sufficient test PairedOrbitTurns.cover_J fails at every permissible
clock pair. Even the exact price check in capture, with unrestricted k
and every count of extra turns, fails throughout a growing initial segment.
The ordinary orbit condition nevertheless has a forward witness.
-/
namespace CollatzConjecture.PairedOrbitDelay
open PairedOrbitCover
open PairedGapTransfer (factor threshold)
open PairedOrbitTurns (Unseen)
local notation "T" => shortcutStep
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
variable {x y a k j r v u N d : ℕ}

private def Phase (d : ℕ) := d=17 ∨ d=25 ∨ d=37 ∨ d=55 ∨ d=82 ∨ d=41 ∨
  d=61 ∨ d=91 ∨ d=136 ∨ d=68 ∨ d=34

private theorem phase {R : ℕ} (h : x+17=2^r*R) :
    ∃ z d : ℕ, z≤3^r ∧ Phase d ∧ 2^r*d≤17*z ∧ T^[r] x + d=z*R ∧ ∃ w : ℕ, z=3^w := by
  induction r generalizing R with
  | zero => exact ⟨1,17,le_rfl,.inl rfl,by decide,h,0,rfl⟩
  | succ r ih =>
    rw [pow_succ,Nat.mul_assoc] at h
    obtain ⟨z,d,b,t,w,e,i,j⟩ := ih h
    rw [Function.iterate_succ_apply',pow_succ',pow_succ']
    rw [Nat.mul_left_comm] at e
    by_cases o : d%2=0
    · refine ⟨z,d/2,by omega,by unfold Phase at *; omega,?_,?_,i,j⟩
      · rw [Nat.mul_assoc,Nat.mul_left_comm]
        have b : 2*(d/2)=d := by omega
        rw [b]
        exact w
      rw [shortcutStep]
      rw [ite_eq_left (by rw [Nat.even_iff]; omega)]
      omega
    refine ⟨3*z,(3*d-1)/2,by omega,by unfold Phase at *; omega,?_,?_,i+1,by rw [pow_succ',j]⟩
    · rw [Nat.mul_assoc,Nat.mul_left_comm]
      have b : 2*((3*d-1)/2)≤3*d := by omega
      have g := Nat.mul_le_mul_left (2^r) b
      rw [Nat.mul_left_comm _ 3] at g
      omega
    rw [shortcutStep]
    rw [ite_eq_right (by rw [Nat.even_iff]; omega),Nat.mul_assoc]
    omega

private theorem obs {R : ℕ} (h : x+17=2^r*R) (o : 2^63 ∣ R) :
    x ≤ T^[r] x ∧ ∀ p, 0<p → T^[r] x ≠ B p := by
  obtain ⟨z,d,_,t,w,e,_⟩ := phase h
  have lo : 17 ≤ d := by unfold Phase at t; omega
  have hi : d ≤ 136 := by unfold Phase at t; omega
  constructor
  · have m := Nat.mul_le_mul_right R w
    rw [Nat.mul_right_comm,←h,Nat.mul_assoc,←e,Nat.add_mul,Nat.mul_add] at m
    have g := Nat.mul_le_mul_left x lo
    rw [Nat.mul_comm x 17] at g
    omega
  intro p po eq
  obtain ⟨l,rfl⟩ := o
  rw [eq,Nat.mul_left_comm] at e
  unfold B at e
  omega

private theorem laps (a u : ℕ) (p : 0<u) :
    T^[11*a] (C (2048^a*u))=C (2187^a*u) := by
  induction a generalizing u with
  | zero => rfl
  | succ a ih =>
    have step (t : ℕ) (pos : 0<t) : T^[11] (C (2048*t))=C (2187*t) := by
      obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      have g := shortcutIterate_add_mul_of_dvd (k:=11)
        (show 2^11 ∣ 2^67*2048 by decide) (2^67*2048-17) s
      have b : T^[11] (2^67*2048-17)=2^67*2187-17 := by decide +kernel
      have c : shortcutSlope 11 (2^67*2048-17)=2187 := by decide +kernel
      unfold C
      rw [b,c] at g
      rw [show 2^67*(2048*s.succ)-17 = 2^67*2048-17+2^67*2048*s by omega,g]
      omega
    rw [Nat.mul_succ,Function.iterate_add_apply,pow_succ',Nat.mul_assoc,
      step _ (Nat.mul_pos (pow_pos (by decide) _) p),Nat.mul_left_comm,ih _ (by omega),
      pow_succ,Nat.mul_assoc]

private theorem exit43 (u : ℕ) (p : 0<u) :
    T^[67] (C u)=3^43*u-25 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  have g := shortcutIterate_add_mul_of_dvd (k:=67)
    (show 2^67 ∣ 2^67 by decide) (2^67-17) s
  have b : T^[67] (2^67-17)=3^43-25 := by decide +kernel
  have c : shortcutSlope 67 (2^67-17)=3^43 := by decide +kernel
  rw [b,c] at g
  unfold C
  rw [show 2^67*s.succ-17 = 2^67-17+2^67*s by omega,g]
  omega

/-- The negative proxy x ≡ −20 obstructs a signed hit in any of the
    eleven phases, independently of r once the binary prefix is fixed. -/
private theorem signed {R M : ℕ} (h : x+17=2^r*R) (t : 3^M ∣ x+17+3)
    (l : 2^(2*k+12)≤3^M) : ¬3^M ∣ 2^k*T^[r] x+5 := by
  intro g
  obtain ⟨z,d,b,w,c,e,m,zm⟩ := phase h
  have lo : 17≤d := by unfold Phase at w; omega
  have hi : d≤136 := by unfold Phase at w; omega
  have hi' := Nat.mul_le_mul_left (2^k) hi
  have pos : 5 < 2^k*d := lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k))
  have u : 3^M ∣ 2^k*z*(x+17+3) := dvd_mul_of_dvd_right t _
  have a : 3^M ∣ 2^r*(2^k*T^[r] x+5) := dvd_mul_of_dvd_right g _
  have eq : 2^k*z*(x+17+3) = 2^r*(2^k*T^[r] x+5)+(2^k*(3*z)+2^r*(2^k*d-5)) := by
    rw [h]
    have y : 2^k*z*(2^r*R+3)+2^r*5 = 2^r*(2^k*T^[r] x+5)+(2^k*(3*z)+2^r*(2^k*d)) := by
      calc
        _ = 2^k*2^r*(z*R)+2^k*3*z+2^r*5 := by ring
        _ = _ := by rw [←e]; ring
    have q := Nat.mul_le_mul_left (2^r) pos.le
    rw [Nat.mul_sub]
    omega
  rw [eq] at u
  have g' := (Nat.dvd_add_iff_right a).mpr u
  have sub (n : ℕ) (s : n ≤ M) (h : n ≤ m+1) : 3^n ∣ 2^k*d-5 := by
    have first : 3^n ∣ 2^k*(3*z) := by
      rw [zm,←pow_succ']
      exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 3 h) _
    apply (Nat.Coprime.pow n r (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left
    exact (Nat.dvd_add_iff_right first).mpr ((Nat.pow_dvd_pow 3 s).trans g')
  by_cases t : M ≤ m+1
  · have f := Nat.le_of_dvd (Nat.sub_pos_of_lt pos) (sub M le_rfl t)
    have o := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k+8 ≤ 2*k+12)
    rw [pow_add 2 k] at o
    have := Nat.two_pow_pos k
    omega
  have q := Nat.le_of_dvd (Nat.sub_pos_of_lt pos) (sub (m+1) (by omega) le_rfl)
  rw [pow_succ',←zm] at q
  have f := Nat.le_of_dvd (show 0 < 2^k*(3*z)+2^r*(2^k*d-5) from
      Nat.add_pos_right _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.sub_pos_of_lt pos))) g'
  have upper : 2^k*(3*z)+2^r*(2^k*d-5)≤2^k*(2^k*2720) := by
    have p := Nat.mul_le_mul_left (2^r) (Nat.sub_le (2^k*d) 5)
    rw [Nat.mul_left_comm (2^r) (2^k)] at p
    apply (Nat.add_le_add_left p (2^k*(3*z))).trans
    rw [←Nat.mul_add]
    exact Nat.mul_le_mul_left _ (by omega)
  rw [←Nat.mul_assoc (2^k) (2^k),←pow_add,←two_mul] at upper
  rw [pow_add] at l
  have := Nat.two_pow_pos (2*k)
  omega

private theorem lift {b : ℕ} (odd : b%2=1) (k c : ℕ) :
    ∃ x, x<2^k ∧ 2^k ∣ b*x+c := by
  induction k with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ k ih =>
    obtain ⟨x,h,r,e⟩ := ih
    by_cases o : 2 ∣ r
    · refine ⟨x,by rw [pow_succ]; omega,?_⟩
      rw [e,pow_succ]
      exact Nat.mul_dvd_mul (dvd_refl _) o
    refine ⟨x+2^k,by rw [pow_succ]; omega,?_⟩
    rw [Nat.mul_add,Nat.add_right_comm,e,Nat.mul_comm b,← Nat.mul_add,pow_succ]
    exact Nat.mul_dvd_mul (dvd_refl _) (by omega)

private theorem odd3 (k : ℕ) : 3^k%2=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

private theorem match1 (A M : ℕ) (hi : 2≤M) :
    ∃ u, 0<u ∧ u≤3^M ∧ 3^M ∣ 2^A*u+3 := by
  obtain ⟨z,l,t,e⟩ := lift (odd3 M) A 3
  have h : 3<3^M := by
    have := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) hi
    omega
  have d : t<3^M := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^A)
    have b := Nat.mul_le_mul_left (3^M) l
    rw [← e,Nat.mul_comm (2^A)]
    change 3^M*(z+1)≤3^M*2^A at b
    rw [Nat.mul_succ] at b
    omega
  refine ⟨3^M-t,by omega,by omega,2^A-z,?_⟩
  rw [Nat.mul_sub,Nat.mul_sub,←e,Nat.mul_comm (2^A)]
  have b := Nat.mul_le_mul_left (3^M) (show z+1≤2^A from l)
  rw [Nat.mul_succ] at b
  omega

private def M (a : ℕ) := 22*a+128

/-- Simultaneously impose the negative proxy and the late forward
    witness. The second lift preserves the proxy and controls the size. -/
private theorem match2 (a : ℕ) :
    ∃ u p, 0<u ∧ u≤3^(M a)*2^(a+67) ∧ 3^(M a) ∣ 2^(67+11*a)*u+3 ∧
      3^(43+7*a)*u+(5*2^(a+4)-25)=2^(a+4)*(2^63*p) := by
  obtain ⟨u,o,b,g⟩ := match1 (67+11*a) (M a) (by unfold M; omega)
  obtain ⟨x,l,p,e⟩ := lift (odd3 (43+7*a+M a)) (a+4+63) (3^(43+7*a)*u+(5*2^(a+4)-25))
  refine ⟨u+3^(M a)*x,p,by omega,?_,?_,?_⟩
  · rw [show a+4+63=a+67 by omega] at l
    have c := Nat.mul_le_mul_left (3^(M a)) (show x+1≤2^(a+67) from l)
    rw [Nat.mul_succ] at c
    omega
  · rw [Nat.mul_add,Nat.add_right_comm,Nat.mul_left_comm _ (3^(M a))]
    exact Nat.dvd_add g (Nat.dvd_mul_right _ _)
  rw [Nat.mul_add,←Nat.mul_assoc,←pow_add,Nat.add_comm _ (3^_*x),Nat.add_assoc]
  rw [pow_add 2 (a+4),Nat.mul_assoc _ (2^63)] at e
  exact e

private theorem short (r x : ℕ) : T^[r] x ≤ 2^r*x := by
  induction r with
  | zero => simp
  | succ r ih =>
    have c (z : ℕ) : T z≤2*z := by rw [shortcutStep]; split <;> omega
    rw [Function.iterate_succ_apply',pow_succ',Nat.mul_assoc]
    exact (c _).trans (Nat.mul_le_mul_left _ ih)

private theorem pow_le {i j : ℕ} (z : 2^i≤(2:ℕ)^j) : i≤j := by
  by_contra no
  have b := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show j+1 ≤ i by omega)
  rw [pow_succ] at b
  have := Nat.two_pow_pos j
  omega

private theorem bound {r k : ℕ} (aa : 10≤a) (b : u≤3^(M a)*2^(a+67))
    (price : k+r≤19+j)
    (div : 9^(21+6*j) ∣ 2^k*T^[r] (C (2^(11*a)*u))+5) :
    k+r ≤ 11*a := by
  let L := 67+11*a+2*M a+(a+67)
  have h : C (2^(11*a)*u) ≤ 2^L := by
    apply (Nat.sub_le _ _).trans
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ b)).trans
    have w := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) (M a)
    rw [←pow_mul] at w
    unfold L
    rw [pow_add _ (67+11*a+2*M a),pow_add _ (67+11*a),pow_add _ 67, Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ w))
  have t := Nat.mul_le_mul_left (2^k) ((short r _).trans (Nat.mul_le_mul_left (2^r) h))
  rw [← pow_add,← pow_add] at t
  have n := Nat.le_of_dvd (by omega : 0<2^k*T^[r] (C (2^(11*a)*u))+5) div
  have g := Nat.pow_le_pow_left (by decide : 2^3≤9) (21+6*j)
  rw [←pow_mul] at g
  have l : 2^(3*(21+6*j))≤2^(k+(r+L)+3) := by
    rw [pow_add _ _ 3]
    have := Nat.two_pow_pos (k+(r+L))
    omega
  have f := pow_le l
  unfold L M at f
  omega

private theorem priced {p : ℕ} (o : 0<u)
    (e : 3^(43+7*a)*u+(5*2^(a+4)-25)=2^(a+4)*(2^63*p)) :
    0<p ∧ p≤4*(2^(11*a)*u) ∧
      T^[a+4+(67+11*a)] (C (2^(11*a)*u)) = B p := by
  have f : 0 < 3^(43+7*a)*u := Nat.mul_pos (pow_pos (by decide) _) o
  have w : 0 < p := by
    by_contra h
    rw [show p=0 by omega,Nat.mul_zero,Nat.mul_zero] at e
    omega
  have k : 16 ≤ 2^(a+4) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (Nat.le_add_left 4 a)
  refine ⟨w,?_,?_⟩
  · have z : 3^(43+7*a)*u ≤ 2^(a+4)*(2^63*(4*(2^(11*a)*u))) := by
      have g := Nat.mul_le_mul (show 3^43 ≤ 2^69 by decide)
        (Nat.pow_le_pow_left (show 3^7 ≤ 2^12 by decide) a)
      rw [←pow_mul,←pow_mul,←pow_add,←pow_add] at g
      apply (Nat.mul_le_mul_right u g).trans_eq
      rw [show 69+12*a = a+4+(63+(2+11*a)) by omega,
        pow_add 2 (a+4),pow_add 2 63,pow_add 2 2,show 2^2=4 by decide]
      ring
    have y : 2^63*p ≤ 2^63*(4*(2^(11*a)*u))+5 := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos (a+4))
      rw [←e,Nat.mul_add,Nat.mul_comm _ 5]
      omega
    omega
  have half (k x : ℕ) : T^[k] (2^k*x)=x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ',Nat.mul_assoc,Function.iterate_succ_apply]
      have b (y : ℕ) : T (2*y)=y := by
        rw [shortcutStep,ite_eq_left (by rw [Nat.even_iff]; omega), Nat.mul_div_cancel_left _ (by decide)]
      rw [b,ih]
  have who : 3^(43+7*a)*u-25=2^(a+4)*(B p) := by
    unfold B
    rw [Nat.mul_sub,Nat.mul_comm _ 5]
    omega
  rw [Function.iterate_add_apply,Function.iterate_add_apply T 67 (11*a),pow_mul 2 11,
    show 2^11=2048 by decide,laps _ _ o,exit43 _ (Nat.mul_pos (pow_pos (by decide) _) o),
    ←Nat.mul_assoc,show (2187:ℕ)=3^7 by decide,←pow_mul,←pow_add,who,half]

private theorem trit (a : ℕ) (g : 3^(M a) ∣ 2^67*v+3) :
    3∣v ∧ ¬9∣v := by
  have h : 9 ∣ 2^67*v+3 := (Nat.pow_dvd_pow 3 (show 2≤M a by unfold M; omega)).trans g
  constructor
  · apply (Nat.Coprime.pow_right 67 (by decide : Nat.Coprime 3 2)).dvd_of_dvd_mul_left
    apply (Nat.dvd_add_iff_left (dvd_refl 3)).mpr
    exact (show 3 ∣ 9 by decide).trans h
  intro bad
  have d : 9 ∣ 2^67*v := dvd_mul_of_dvd_right bad _
  exact (show ¬9 ∣ 3 by decide) ((Nat.dvd_add_iff_right d).mpr h)

private theorem scale (j : ℕ) : 9^j ≤ 8^j*2^(j/2+1) := by
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases l : j<2
    · have : j=0 ∨ j=1 := by omega
      rcases this with rfl|rfl <;> decide
    obtain ⟨m,h⟩ := Nat.exists_eq_add_of_le (by omega : 2≤j)
    rw [Nat.add_comm] at h
    subst j
    have t := ih m (by omega)
    rw [pow_add 9 m,pow_add 8 m,show (m+2)/2+1=m/2+1+1 by omega,pow_succ 2 (m/2+1)]
    rw [show 8^m*8^2*(2^(m/2+1)*2)=128*(8^m*2^(m/2+1)) by ring]
    omega

private theorem short_k (o : 0<v) (f : factor v=257) (low : C v≤x)
    (e : 8^j*(2^k*x+5)<9^(21+j)*threshold v) :
    k ≤ 22+j/2 := by
  have h : 2^66*v≤x := by unfold C at low; omega
  have b : 9^21 * threshold v ≤ 2^21*x := by unfold threshold; rw [f]; omega
  have t := Nat.mul_le_mul (scale j) b
  rw [pow_add,Nat.mul_comm (9^21),Nat.mul_assoc] at e
  have z : 8^j*2^(j/2+1)*(2^21*x)=8^j*(2^(22+j/2)*x) := by
    rw [show 22+j/2=j/2+1+21 by omega,pow_add]
    ring
  rw [z] at t
  by_contra no
  have w := Nat.mul_le_mul_left (8^j) (Nat.mul_le_mul_right x
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 22+j/2≤k)))
  have s := e.trans_le t
  rw [Nat.mul_add (8^j)] at s
  omega

private theorem short_j (aa : 10≤a) (b : u≤3^(M a)*2^(a+67)) (f : factor (2^(11*a)*u)=257)
    (div : 9^(21+j) ∣ 2^k*x+5)
    (e : 8^j*(2^k*x+5)<9^(21+j)*threshold (2^(11*a)*u)) :
    j+40 ≤ M a := by
  have n := Nat.le_of_dvd (by omega : 0<2^k*x+5) div
  have h : 8^j < threshold (2^(11*a)*u) := by
    apply Nat.lt_of_mul_lt_mul_left (a:=9^(21+j))
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ n).trans_lt e
  unfold threshold at h
  rw [f] at h
  have c := Nat.pow_le_pow_left (by decide : 3 ≤ 2^2) (M a)
  rw [←pow_mul] at c
  have high := Nat.mul_le_mul (show 4608*257≤2^21 by decide)
    (Nat.mul_le_mul_left (2^(11*a)) (b.trans (Nat.mul_le_mul_right _ c)))
  have h₁ := (h.trans_le high).le
  rw [show (8:ℕ)=2^3 by decide,←pow_mul,←pow_add,←pow_add,←pow_add] at h₁
  have g := pow_le h₁
  unfold M at *
  omega

/-- A genuinely low-tariff family. None of the infinitely many signed
    tests of cover_J can find the contact, and the whole initial segment
    avoids both a smaller value and all direct B values. Yet ordinary J
    holds by a forward hit, at a price at most four times the index.
    Even with no prior constraint on j,k, the exact signed price cannot
    be paid through clock 11*a+4. -/
theorem delayed (a : ℕ) (aa : 10≤a) :
    ∃ v p, 2^(11*a)≤v ∧ 2^(11*a)∣v ∧ 3∣v ∧ ¬9∣v ∧ ¬2^(11*a+1)∣v ∧ factor v=257 ∧
      0<p ∧ p≤4*v ∧ T^[a+4+(67+11*a)] (C v) = B p ∧
      Hit (C v) (threshold v) ∧ Unseen (C v) 19 ∧
      ∀ r, r≤11*a+4 → C v ≤ T^[r] (C v) ∧ (∀ q, 0<q → T^[r] (C v) ≠ B q) ∧
        ∀ j k, 9^(21+j) ∣ 2^k*T^[r] (C v)+5 →
          9^(21+j)*threshold v ≤ 8^j*(2^k*T^[r] (C v)+5) := by
  obtain ⟨u,p,o,b,g,e⟩ := match2 a
  let v := 2^(11*a)*u
  have low : 2^(11*a)≤v := Nat.le_mul_of_pos_right _ o
  have pos : 0<v := (Nat.two_pow_pos _).trans_le low
  rw [pow_add,Nat.mul_assoc] at g
  change 3^(M a) ∣ 2^67*v+3 at g
  obtain ⟨tr,no⟩ := trit _ g
  have f : factor v=257 := by unfold factor; rw [ite_eq_left tr]
  obtain ⟨po,up,hit⟩ := priced o e
  have start : C v+17=2^67*v := by unfold C; omega
  refine ⟨v,p,low,Nat.dvd_mul_right _ _,tr,no,?_,f,po,up,hit,?_,?_,?_⟩
  · intro even
    rw [pow_succ] at even
    obtain ⟨k,eq⟩ := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos (11*a))
      (show 2^(11*a)*2∣2^(11*a)*u from even)
    rw [eq,Nat.mul_left_comm,pow_add 2 a 4,Nat.mul_right_comm _ (2^4)] at e
    have := Nat.two_pow_pos a
    omega
  · exact .inr ⟨p,po,by unfold threshold; rw [f]; change p≤4*v at up; omega,
      a+4+(67+11*a),0,hit⟩
  · intro j k r l z
    have w := bound aa b l z
    have h : C v+17=2^r*(2^(67+11*a-r)*u) := by
      rw [start,←Nat.mul_assoc (2^r),←pow_add, Nat.add_sub_of_le (by omega)]
      unfold v
      rw [←Nat.mul_assoc,←pow_add]
    have m : 3^(2*(k-19)+42) ∣ C v+17+3 := by
      rw [start]
      exact (Nat.pow_dvd_pow 3 (show 2*(k-19)+42≤M a by unfold M; omega)).trans g
    apply signed (k:=k) h m
    · have p := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 2*k+12≤2*(k-19)+50)
      apply p.trans
      rw [pow_add,pow_add]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by decide)
    rw [show (9:ℕ)=3^2 by decide,←pow_mul] at z
    exact (Nat.pow_dvd_pow 3 (show 2*(k-19)+42≤2*(21+6*j) by omega)).trans z
  intro r l
  have h : C v+17=2^r*(2^(67+11*a-r)*u) := by
    rw [start,←Nat.mul_assoc (2^r),←pow_add,Nat.add_sub_of_le (by omega)]
    unfold v
    rw [←Nat.mul_assoc,←pow_add]
  obtain ⟨fl,nb⟩ := obs h ((Nat.pow_dvd_pow 2 (show 63≤67+11*a-r by omega)).trans (Nat.dvd_mul_right _ _))
  refine ⟨fl,nb,?_⟩
  intro j k d
  by_contra! z
  have s := short_k pos f fl z
  have jh := short_j aa b f d z
  have m : 3^(j+40) ∣ C v+17+3 := by
    rw [start]
    exact (Nat.pow_dvd_pow 3 jh).trans g
  apply signed (k:=k) h m
  · apply (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 2*k+12≤j+56)).trans
    rw [pow_add,pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by decide)
  rw [show (9:ℕ)=3^2 by decide,←pow_mul] at d
  exact (Nat.pow_dvd_pow 3 (show j+40≤2*(21+j) by omega)).trans d

#print axioms delayed
end CollatzConjecture.PairedOrbitDelay

/-!
# The signed 17-cycle bounds terminal shortcut words

If T^k(x)+17 is divisible by the whole odd slope of the word, its
complement b in a certain dyadic block must come from a negative
preimage of −17. The estimate (slope * b)^11 ≤ 2187^k * 18^11
uses an integer potential, including the entire exceptional cycle.
-/
namespace CollatzConjecture.PairedSignedLift
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private def neg (b : ℕ) := if b%2=0 then b/2 else (3*b-1)/2
private def gain (b : ℕ) := if b%2=0 then 1 else 3
private def ok (b : ℕ) : Prop := 17≤b ∧ b≠19 ∧ b≠22 ∧ b≠28
private instance : DecidablePred ok := fun b => by unfold ok; infer_instance

private theorem back {b : ℕ} (h : ok (neg b)) : ok b := by
  unfold ok neg at *
  split at h <;> omega

/-- A potential equal to b^11 outside the 30 listed values. -/
private def W (b : ℕ) : ℕ :=
  if 164≤b then b^11 else
  if b=17 then 38919722282469 else
  if b=20 then 205891132094649 else
  if b=23 then 1050832501626663 else
  if b=25 then 3152497504879989 else
  if b=31 then 28372477543919901 else
  if b=32 then 36601529297117487 else
  if b=34 then 85117432631759703 else
  if b=37 then 255352297895279109 else
  if b=40 then 450283905890997363 else
  if b=41 then 766056893685837327 else
  if b=43 then 988241291022172149 else
  if b=46 then 2298170681057511981 else
  if b=49 then 4093910627611872177 else
  if b=52 then 7820481747216796875 else
  if b=55 then 20683536129517607829 else
  if b=58 then 25715542823120267559 else
  if b=61 then 62050608388552823487 else
  if b=64 then 80047544572795944069 else
  if b=67 then 124114542398876953125 else
  if b=68 then 186151825165658470461 else
  if b=70 then 200244896421804996543 else
  if b=73 then 331606760836561646337 else
  if b=76 then 491764252831869307131 else
  if b=79 then 750791910279147519357 else
  if b=82 then 1675366426490926234149 else
  if b=91 then 5026099279472778702447 else
  if b=100 then 10053277934309033203125 else
  if b=109 then 26860147627761493353297 else
  if b=136 then 407114041637295074898207 else
  if b=163 then 2175671957848680961617057 else
  b^11
private theorem small : ∀ b : Fin 164, b.val^11 ≤ W b.val ∧
    (ok (neg b.val) → (gain b.val)^11*W b.val ≤ 2187*W (neg b.val)) := by
  decide +kernel

private theorem low (b : ℕ) : b^11 ≤ W b := by
  by_cases h : 164≤b
  · rw [W,ite_eq_left h]
  exact (small ⟨b, by omega⟩).1

private theorem step {b : ℕ} (h : ok (neg b)) :
    (gain b)^11*W b ≤ 2187*W (neg b) := by
  by_cases p : 164≤b
  · apply le_trans _ (Nat.mul_le_mul_left 2187 (low (neg b)))
    rw [W,ite_eq_left p]
    unfold neg gain
    split
    · rw [one_pow,one_mul]
      conv => lhs; rw [show b=2*(b/2) by omega,mul_pow]
      omega
    have s : 85*b ≤ 57*((3*b-1)/2) := by omega
    have t := Nat.pow_le_pow_left s 11
    rw [mul_pow,mul_pow] at t
    omega
  exact (small ⟨b, by omega⟩).2 h

private theorem root :
    ok 17 ∧ W 17 ≤ 18^11 := by decide +kernel

private theorem rev {k x d : ℕ} (h : shortcutStep^[k] x+17=shortcutSlope k x*d) :
    ∃ b : ℕ, ok b ∧ x+b=2^k*d ∧ (shortcutSlope k x)^11*W b ≤ 2187^k*W 17 := by
  induction k generalizing x d with
  | zero =>
    rw [shortcutSlope,one_mul,Function.iterate_zero_apply] at h
    exact ⟨17,root.1,by simpa using h,by simp [shortcutSlope]⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply,shortcutSlope,Nat.mul_assoc,Nat.mul_left_comm] at h
    obtain ⟨b,o,z,y⟩ := ih h
    have r : ∃ v, x+v=2^(k+1)*d ∧ neg v=b ∧ gain v=(if Even x then 1 else 3) := by
      rw [pow_succ',Nat.mul_assoc]
      rw [Nat.mul_left_comm,shortcutStep] at z
      split at z
      · rename_i e
        refine ⟨2*b,?_,?_,?_⟩
        · rw [one_mul] at z
          rw [Nat.even_iff] at e
          omega
        · unfold neg
          split <;> omega
        · rw [ite_eq_left e]
          unfold gain
          split <;> omega
      rename_i e
      rw [ite_eq_right e]
      rw [Nat.even_iff] at e
      refine ⟨(2*b+1)/3,by omega,?_,?_⟩
      · unfold neg
        split <;> omega
      · unfold gain
        split <;> omega
    obtain ⟨v,xv,ev,gv⟩ := r
    have f : ok (neg v) := ev.symm ▸ o
    refine ⟨v,back f,xv,?_⟩
    rw [shortcutSlope,←gv,mul_pow,pow_succ' 2187,Nat.mul_assoc 2187]
    have u := step f
    rw [ev] at u
    rw [Nat.mul_comm ((gain v)^11),Nat.mul_assoc]
    apply (Nat.mul_le_mul_left _ u).trans
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ y

/-- Exact complement in the dyadic block, with a uniform estimate
    valid at arbitrary clock and arbitrary slope. -/
theorem project {k x d : ℕ} (h : shortcutStep^[k] x+17=shortcutSlope k x*d) :
    ∃ b : ℕ, 17≤b ∧ x+b=2^k*d ∧ (shortcutSlope k x*b)^11 ≤ 2187^k*18^11 := by
  obtain ⟨b,hb,p,u⟩ := rev h
  exact ⟨b,hb.1,p,by rw [mul_pow]; exact (Nat.mul_le_mul_left _ (low b)).trans (u.trans (Nat.mul_le_mul_left _ root.2))⟩
#print axioms project

/-- A terminal segment supplying the full slope of m turns of the 17
    cycle needs at least 11m steps. Its admissible complements grow
    by at most 2.012 per excess step (after the initial factor 18). -/
theorem extra {k m x d : ℕ}
    (h : shortcutStep^[k] x+17=2187^m*d) (s : shortcutSlope k x=2187^m) :
    ∃ l b : ℕ, k=11*m+l ∧ 17≤b ∧ x+b=2^k*d ∧ b*500^l≤18*1006^l := by
  rw [←s] at h
  obtain ⟨b,lo,g,u⟩ := project h
  rw [s,mul_pow,←pow_mul,Nat.mul_comm m 11] at u
  have len : 11*m≤k := by
    by_contra n
    have a := Nat.pow_le_pow_right (by decide : 0<2187) (show k+1≤11*m by omega)
    have a' := Nat.mul_le_mul a (Nat.pow_le_pow_left lo 11)
    have z := a'.trans u
    rw [pow_succ,Nat.mul_assoc] at z
    have := Nat.le_of_mul_le_mul_left z (pow_pos (by decide : 0<2187) k)
    omega
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le len
  refine ⟨l,b,rfl,lo,g,?_⟩
  rw [pow_add,Nat.mul_assoc] at u
  have v := Nat.le_of_mul_le_mul_left u (pow_pos (by decide : 0<2187) (11*m))
  have w := Nat.pow_le_pow_left (by decide : 2187*500^11≤1006^11) l
  rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm 11 l,pow_mul,pow_mul] at w
  suffices (b*500^l)^11≤(18*1006^l)^11 from
    le_of_not_gt fun c => (Nat.pow_lt_pow_left c (by decide : 11≠0)).not_ge this
  rw [mul_pow,mul_pow]
  apply (Nat.mul_le_mul_right _ v).trans
  rw [Nat.mul_comm (2187^l),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ w
#print axioms extra

private theorem trit {v w r : ℕ} (h : v*w=3^r) (g : v≠3^r) : 3 ∣ w := by
  induction r generalizing v with
  | zero =>
    rw [pow_zero] at h g
    exact (g (Nat.eq_one_of_mul_eq_one_right h)).elim
  | succ r ih =>
    rw [pow_succ'] at h g
    have dv : 3 ∣ v*w := h ▸ Nat.dvd_mul_right _ _
    have f : 3∣v ∨ 3∣w := by
      have a := Nat.mod_eq_zero_of_dvd dv
      rw [Nat.mul_mod] at a
      rcases (show v%3=0 ∨ v%3=1 ∨ v%3=2 by omega) with u|u|u <;> rw [u] at a <;> omega
    rcases f with ⟨s,rfl⟩|e
    · rw [Nat.mul_assoc] at h
      exact ih (Nat.eq_of_mul_eq_mul_left (by decide : 0<3) h) (fun a => g (by rw [a]))
    exact e

private theorem divides {k m x z : ℕ} (o : k≤11*m)
    (g : shortcutStep^[k] x+17=2187^m*z) : shortcutSlope k x ∣ 2187^m := by
  induction k generalizing x with
  | zero => rw [shortcutSlope]; exact one_dvd _
  | succ k ih =>
    rw [Function.iterate_succ_apply] at g
    have e : shortcutSlope k (shortcutStep x) ≠ 2187^m := by
      intro s
      obtain ⟨l,b,h,_⟩ := extra g s
      omega
    obtain ⟨w,f⟩ := ih (by omega) g
    rw [shortcutSlope]
    split
    · rw [one_mul]
      exact ⟨w,f⟩
    have a : 2187^m=3^(7*m) := by rw [pow_mul]; rfl
    obtain ⟨r,rfl⟩ := trit (f.symm.trans a) (by rw [←a]; exact e)
    exact ⟨r,by rw [Nat.mul_assoc,Nat.mul_left_comm]; exact f⟩

private theorem weights {b k m p : ℕ} (lo : 17≤b) (o : k≤11*m)
    (w : p^11*W b ≤ 2187^k*W 17) :
    p*2^(11*m-k)≤2187^m ∧ p*2^(11*m-k)*b < 2187^m*18 := by
  have j : (p*2^(11*m-k))^11*W b ≤ (2187^m)^11*W 17 := by
    have t : 2187^k * (2^(11*m-k))^11 ≤ (2187^m)^11 := by
      rw [←pow_mul,Nat.mul_comm (11*m-k),pow_mul,←pow_mul 2187,Nat.mul_comm m 11]
      apply (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide : 2^11 ≤ 2187) _)).trans
      rw [←pow_add,Nat.add_sub_of_le o]
    rw [mul_pow,Nat.mul_right_comm]
    apply (Nat.mul_le_mul_right _ w).trans
    rw [Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ t
  constructor
  · have c : W 17 ≤ W b := by
      by_cases q : b=17
      · rw [q]
      exact root.2.trans ((Nat.pow_le_pow_left (by omega : 18≤b) _).trans (low b))
    have u := (Nat.mul_le_mul_left _ c).trans j
    have v := Nat.le_of_mul_le_mul_right u (by decide +kernel : 0<W 17)
    exact le_of_not_gt fun l => (Nat.pow_lt_pow_left l (by decide : 11≠0)).not_ge v
  have e : (p*2^(11*m-k)*b)^11 < (2187^m*18)^11 := by
    rw [mul_pow,mul_pow (2187^m)]
    apply lt_of_le_of_lt ((Nat.mul_le_mul_left _ (low b)).trans j)
    exact Nat.mul_lt_mul_of_pos_left (by decide +kernel) (pow_pos (pow_pos (by decide) _) _)
  exact lt_of_not_ge fun l => e.not_ge (Nat.pow_le_pow_left l 11)

private theorem floor_aux {A B b x n : ℕ}
    (h : A*(x+b)=B*n) (u : A≤B) (v : A*b<B*18) : n≤x+17 := by
  have z := Nat.mul_le_mul_right x u
  by_contra bad
  have g := Nat.mul_le_mul_left B (show x+18≤n by omega)
  rw [Nat.mul_add] at g h
  omega

/-- No start strictly smaller than 2^(11m) z − 17 can meet its
    m-turn endpoint by clock 11m. There is no condition on z. -/
theorem first {k m x z : ℕ} (o : k≤11*m) (g : shortcutStep^[k] x+17=2187^m*z) :
    2^(11*m)*z≤x+17 := by
  obtain ⟨q,s⟩ := divides o g
  rw [s,Nat.mul_assoc] at g
  obtain ⟨b,h,e,w⟩ := rev g
  obtain ⟨u,v⟩ := weights h.1 o w
  apply floor_aux _ u v
  rw [e,s]
  conv => rhs; rw [←Nat.sub_add_cancel o,pow_add]
  ring
#print axioms first

private theorem conflict {A B b x n : ℕ}
    (h : A*(x+b)=B*n) (v : A*b<B*18)
    (r : 2^63≤b) (c : x≤2^57*n) (o : 36≤n) : False := by
  have a := Nat.mul_le_mul_left A r
  have u : 2*(A*2^57)≤B := by omega
  have t := Nat.mul_le_mul_right n u
  have g := Nat.mul_le_mul_left A c
  rw [←Nat.mul_assoc] at g
  rw [Nat.mul_assoc] at t
  have w := Nat.mul_le_mul_left B o
  rw [Nat.mul_add] at h
  omega

open PairedOrbitCover (B C)

/-- Even the much larger B budget 2^57 times the physical input
    (in the value, not the index) misses at these clocks. -/
theorem no_B {k m z p : ℕ} (o : k≤11*m)
    (r : 2^63∣z) (g : 36≤2^(11*m)*z)
    (p₀ : 0<p) (c : B p≤2^57*(2^(11*m)*z)) :
    shortcutStep^[k] (B p)+17 ≠ 2187^m*z := by
  intro e
  obtain ⟨q,s⟩ := divides o e
  rw [s,Nat.mul_assoc] at e
  obtain ⟨b,h,f,w⟩ := rev e
  have big : 2^63≤b := by
    have a : 2^63 ∣ B p+b := by
      rw [f]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right r q) _
    have := h.1
    unfold B at a
    omega
  obtain ⟨u,v⟩ := weights h.1 o w
  apply conflict _ v big c g
  rw [f,s]
  conv => rhs; rw [←Nat.sub_add_cancel o,pow_add]
  ring

private theorem cycle (z : ℕ) (o : 0<z) :
    shortcutStep^[11] (2^11*z-17) = 2187*z-17 := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero o.ne'
  rw [show 2^11*(w+1)-17 = 2031+2^11*w by omega,
    shortcutIterate_add_pow,show shortcutStep^[11] 2031=2170 by decide +kernel,
    show shortcutSlope 11 2031=2187 by decide +kernel]
  omega

theorem laps (m z : ℕ) (o : 0<z) :
    shortcutStep^[11*m] (2^(11*m)*z-17) = 2187^m*z-17 := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,Function.iterate_add_apply,pow_add,Nat.mul_comm _ (2^11),
      Nat.mul_assoc,cycle _ (Nat.mul_pos (Nat.two_pow_pos _) o),
      Nat.mul_left_comm 2187,ih _ (by omega),pow_succ,Nat.mul_assoc]

/-- A C input with m extra complete turns rejects all smaller starts
    and all B indices up to 2^61 v, simultaneously at every clock pair
    j ≤ i ≤ 11m. This includes all three tests of the J cover. -/
theorem horizon {i j m z x v : ℕ} (e : v=2^(11*m)*z) (p : 0<z)
    (f : i≤11*m) (l : j ≤ i)
    (u : x<C v ∨ ∃ q, 0<q ∧ q≤2^61*v ∧ x=B q) :
    shortcutStep^[i] (C v) ≠ shortcutStep^[j] x := by
  intro meet
  have vn : 2^(11*m)*(2^67*z)=2^67*v := by rw [e,Nat.mul_left_comm]
  have vo : 0<v := by rw [e]; exact Nat.mul_pos (Nat.two_pow_pos _) p
  have h : shortcutStep^[11*m-i+j] x+17=2187^m*(2^67*z) := by
    have a := laps m (2^67*z) (by omega)
    rw [vn] at a
    rw [Function.iterate_add_apply,←meet,←Function.iterate_add_apply,
      Nat.sub_add_cancel f,C,a,Nat.sub_add_cancel]
    exact (show 17≤2^67*z by omega).trans (Nat.le_mul_of_pos_left _
      (pow_pos (by decide) _))
  have k : 11*m-i+j ≤ 11*m := by omega
  rcases u with t|⟨q,qo,small,rfl⟩
  · have r := first k h
    rw [vn] at r
    unfold C at t
    omega
  apply no_B k (by exact ⟨16*z,by ring⟩) (by rw [vn]; omega) qo _ h
  rw [vn]
  unfold B
  omega
#print axioms no_B
#print axioms laps
#print axioms horizon
end CollatzConjecture.PairedSignedLift

namespace CollatzConjecture.PairedSignedLift
open PairedOrbitCover
open PairedGapTransfer (factor threshold)
open PairedOrbitTurns (Unseen)

/-- The SAME low-tariff J instances evade every unbounded cover_J test,
    every exact priced signed purchase in the initial segment, and every
    ordinary meeting against a smaller start or a large B window with
    j ≤ i ≤ 11a. The late contact is a direct forward one at p ≤ 4v. -/
theorem combined (a : ℕ) (aa : 10≤a) :
    ∃ v p, 2^(11*a)≤v ∧ 2^(11*a)∣v ∧ 3∣v ∧ ¬9∣v ∧ ¬2^(11*a+1)∣v ∧ factor v=257 ∧
      0<p ∧ p≤4*v ∧ shortcutStep^[12*a+71] (C v) = B p ∧
      Hit (C v) (threshold v) ∧ Unseen (C v) 19 ∧
      (∀ i j x : ℕ, j ≤ i → i≤11*a →
        (x<C v ∨ ∃ q, 0<q ∧ q≤2^61*v ∧ x=B q) →
        shortcutStep^[i] (C v) ≠ shortcutStep^[j] x) ∧
      ∀ r, r≤11*a+4 → C v ≤ shortcutStep^[r] (C v) ∧
        (∀ q, 0<q → shortcutStep^[r] (C v) ≠ B q) ∧
        ∀ j k, 9^(21+j) ∣ 2^k*shortcutStep^[r] (C v)+5 →
          9^(21+j)*threshold v ≤ 8^j*(2^k*shortcutStep^[r] (C v)+5) := by
  obtain ⟨v,p,low,d,t,t',o,f,b,b',e,h,u,r⟩ := PairedOrbitDelay.delayed a aa
  rw [show a+4+(67+11*a)=12*a+71 by omega] at e
  refine ⟨v,p,low,d,t,t',o,f,b,b',e,h,u,?_,r⟩
  obtain ⟨z,eq⟩ := d
  have pos : 0<z := Nat.pos_of_mul_pos_left (eq ▸ ((Nat.two_pow_pos _).trans_le low))
  intro i j x l w g
  exact horizon eq pos w l g

#print axioms combined
end CollatzConjecture.PairedSignedLift


/-!
# A simultaneous weighted order for the two ordinary orbit covers

For the C request at v any rank between K(t(v)−1) and Kt(v), inclusive,
can be chosen independently. At rank n process J first (least v first),
then H at n. Thus H may use earlier J and J may use earlier H.
Here K = 2^40 and the strict right price t is the original threshold.
-/
namespace CollatzConjecture.PairedJointOrder
open Function
open PairedOrbitCover
open PairedGapTransfer (factor threshold)
open PairedOrbitTurns (Floor HardH HardJ Unseen)
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

variable {R : ℕ → ℕ} {n v u x y z q m : ℕ}

def Schedule (R : ℕ → ℕ) := ∀ v, 0<v →
  2^40*(threshold v-1) ≤ R v ∧ R v ≤ 2^40*threshold v

/-- Failure of every exact-price signed purchase, with no bounds
    on the forward walk, dyadic exponent or extra turn count. -/
def NoPurchase (x q : ℕ) := ∀ j k r : ℕ,
    9^(21+j) ∣ 2^k*shortcutStep^[r] x+5 →
    9^(21+j)*q ≤ 8^j*(2^k*shortcutStep^[r] x+5)

structure Left (R : ℕ → ℕ) (n : ℕ) : Prop where
  hard : HardH n
  fee : ∀ v, 0<v → Same n (C v) → n<R v
  miss : NoPurchase n (n/2^40+1)

structure RightCase (R : ℕ → ℕ) (v : ℕ) : Prop where
  pos : 0<v
  low : 3∣v ∨ 32∣v
  reduced : ¬2187∣v
  least : ∀ u, 0<u → Same (C v) (C u) → threshold v ≤ threshold u
  fee : ∀ u, 0<u → Same (C v) (C u) → R v ≤ R u
  ties : ∀ u, 0<u → Same (C v) (C u) → R u=R v → v≤u
  floor : Floor (C v) (R v)
  unseen : Unseen (C v) 19
  miss : NoPurchase (C v) (threshold v)

private theorem transfer (e : Same x y) (h : Hit y m) (l : m≤q) : Hit x q := by
  obtain ⟨i,j,a⟩ := e
  have trans {z} (f : Same y z) : Same x z := by
    obtain ⟨k,t,b⟩ := f
    exact ⟨k+i,j+t,by rw [iterate_add_apply,a,←iterate_add_apply,Nat.add_comm k j,
      iterate_add_apply,b,iterate_add_apply]⟩
  rcases h with a|⟨p,b,d,a⟩
  · exact .inl (trans a)
  exact .inr ⟨p,b,d.trans_le l,trans a⟩

private theorem miss (h : ¬Hit x q) : NoPurchase x q := by
  intro j k r d
  exact le_of_not_gt fun p => h (PairedOrbitTurns.capture q d p)

/-- Thresholds are separated by at least 4608, so no schedule can
    exchange two unequal right prices. -/
theorem ordered (r : Schedule R) (a : 0<u) (b : 0<v)
    (e : threshold u < threshold v) : R u < R v := by
  have g := (r u a).2
  have f := (r v b).1
  unfold threshold at *
  simp only [Nat.mul_assoc] at e g f
  omega

private theorem contract (p : 0<v) : Same (C (2187*v)) (C (2048*v)) := by
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  refine ⟨0,11,?_⟩
  have g := shortcutIterate_add_mul_of_dvd (k:=11)
    (show 2^11 ∣ 2^67*2048 by decide) (2^67*2048-17) w
  have b : shortcutStep^[11] (2^67*2048-17)=2^67*2187-17 := by decide +kernel
  have c : shortcutSlope 11 (2^67*2048-17)=2187 := by decide +kernel
  unfold C
  rw [b,c] at g
  rw [iterate_zero_apply,
    show 2^67*(2048*w.succ)-17=2^67*2048-17+2^67*2048*w by omega,g]
  omega

private theorem cheaper (p : 0<v) : threshold (2048*v)<threshold (2187*v) := by
  have a : factor (2048*v)=257 := by unfold factor; split_ifs <;> omega
  have b : factor (2187*v)=257 := by unfold factor; split_ifs <;> omega
  rw [threshold,threshold,a,b]
  omega

private def Stage (R : ℕ → ℕ) (c : ℕ) :=
  (∀ v, 0<v → R v=c → Hit (C v) (threshold v)) ∧
  (0<c → Hit c (c/2^40+1))

private theorem right {c : ℕ} (r : Schedule R)
    (finish : ∀ v, RightCase R v → Hit (C v) (threshold v))
    (old : ∀ w, w<c → Stage R w) :
    ∀ v, 0<v → R v=c → Hit (C v) (threshold v) := by
  intro v
  induction v using Nat.strongRecOn with
  | ind v ih =>
    intro p e
    by_contra bad
    have fees : ∀ u, 0<u → Same (C v) (C u) → R v ≤ R u := by
      intro u a b
      by_contra! l
      have d : threshold u ≤ threshold v :=
        le_of_not_gt fun z => (ordered r p a z).not_ge l.le
      exact bad (transfer b ((old _ (l.trans_eq e)).1 u a rfl) d)
    have least : ∀ u, 0<u → Same (C v) (C u) → threshold v ≤ threshold u :=
      fun u a b => le_of_not_gt fun t => (ordered r a p t).not_ge (fees u a b)
    have big : Floor (C v) (R v) := by
      intro y a b
      by_contra! l
      have w := (r v p).2
      exact bad (transfer b ((old y (l.trans_eq e)).2 a) (by omega))
    apply bad
    apply finish
    refine ⟨p,?_,?_,least,fees,?_,big,?_,miss bad⟩
    · by_contra no
      have k : 32769 ≤ factor v := by unfold factor; split_ifs <;> omega
      have a := Nat.mul_le_mul_right v k
      have b := (r v p).1.trans (big _ (by unfold C; omega) ⟨0,0,rfl⟩)
      unfold C threshold at b
      rw [Nat.mul_assoc 4608] at b
      omega
    · rintro ⟨w,rfl⟩
      have u : 0<w := by omega
      exact (cheaper u).not_ge (least _ (by omega) (contract u))
    · intro u a b f
      by_contra! l
      have d : threshold u ≤ threshold v :=
        le_of_not_gt fun z => (ordered r p a z).not_ge f.le
      exact bad (transfer b (ih u l a (f.trans e)) d)
    intro j k t d a
    exact bad (PairedOrbitTurns.cover_J p d a)

private theorem stage (r : Schedule R)
    (leftH : ∀ n, Left R n → Hit n (n/2^40+1))
    (rightJ : ∀ v, RightCase R v → Hit (C v) (threshold v)) (n : ℕ) : Stage R n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have current := right r rightJ ih
    refine ⟨current,?_⟩
    intro pos
    by_contra bad
    have hi : 1<n := by
      by_contra no
      exact bad (.inl ⟨0,0,by simp [show n=1 by omega]⟩)
    apply bad
    apply leftH
    refine ⟨⟨hi,?_,?_⟩,?_,miss bad⟩
    · intro y a b
      exact le_of_not_gt fun l => bad (transfer b ((ih y l).2 a) (by omega))
    · intro j k t d a
      exact bad (PairedOrbitTurns.cover_H pos d a)
    intro v a b
    by_contra! l
    have w := (r v a).1
    have paid : Hit (C v) (threshold v) := by
      rcases l.eq_or_lt with g|g
      · exact current v a g
      exact (ih _ g).1 v a rfl
    exact bad (transfer b paid (by omega))

/-- Each schedule yields a complete pair of residual goals. In
    particular, the same proof can use J to establish H and H to
    establish J without assuming either global cover in advance. -/
theorem joint (r : Schedule R) : Covers threshold ↔
    (∀ n, Left R n → Hit n (n/2^40+1)) ∧
    (∀ v, RightCase R v → Hit (C v) (threshold v)) := by
  constructor
  · intro h
    exact ⟨fun n g => h.1 n (by have := g.hard.high; omega),fun v g => h.2 v g.pos⟩
  rintro ⟨l,p⟩
  exact ⟨fun n => (stage r l p n).2,fun v a => (stage r l p _).1 v a rfl⟩

def full (v : ℕ) := 2^40*threshold v
def early (v : ℕ) := 2^40*(threshold v-1)

theorem full_schedule : Schedule full := fun _ _ => by unfold full; omega

theorem early_schedule : Schedule early := fun _ _ => by unfold early; omega

theorem early_excludes_ties (h : Left early n) (p : 0<v) (e : Same n (C v)) :
    n/2^40+1 < threshold v := by
  have u := h.fee v p e
  unfold early at u
  omega

/-- At the physical schedule the entire previous HardJ floor survives.
    The H side simultaneously excludes all cheaper C representatives. -/
theorem physical : Covers threshold ↔
    (∀ n, HardH n → (∀ v, 0<v → Same n (C v) → n<2^40*threshold v) →
      NoPurchase n (n/2^40+1) → Hit n (n/2^40+1)) ∧
    (∀ v, HardJ v →
      (∀ u, 0<u → Same (C v) (C u) → threshold u=threshold v → v≤u) →
      NoPurchase (C v) (threshold v) → Hit (C v) (threshold v)) := by
  constructor
  · intro h
    exact ⟨fun n g _ _ => h.1 n (by have := g.high; omega),fun v g _ _ => h.2 v g.pos⟩
  rintro ⟨l,p⟩
  apply (joint full_schedule).mpr
  exact ⟨fun n h => l n h.hard h.fee h.miss,fun v h =>
    p v ⟨h.pos,h.low,h.reduced,h.least,h.floor,h.unseen⟩
      (fun u a b e => h.ties u a b (by unfold full; rw [e])) h.miss⟩

#print axioms ordered
#print axioms joint
#print axioms full_schedule
#print axioms early_schedule
#print axioms early_excludes_ties
#print axioms physical
end CollatzConjecture.PairedJointOrder


/-!
# Signed C contacts as strictly earlier joint requests

The 17-cycle runs for m complete turns. Project to a C index whose
factor is 257, and compare the exact right price to the current request.
All conclusions use ordinary shortcut meetings.
-/
namespace CollatzConjecture.PairedCheapC
open PairedOrbitCover
open PairedGapTransfer (factor threshold band)
open PairedJointOrder (Schedule Left RightCase)
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
variable {x v k r h m : ℕ}

private theorem halves (k x : ℕ) : shortcutStep^[k] (2^k*x)=x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc,Function.iterate_succ_apply]
    have e (y : ℕ) : shortcutStep (2*y)=y := by
      unfold shortcutStep
      rw [ite_eq_left (by rw [Nat.even_iff]; omega),Nat.mul_div_cancel_left _ (by decide)]
    rw [e,ih]

/-- A single signed divisibility gives the earlier C candidate and its
    exact tariff, even when the 17-cycle depth varies with the input. -/
theorem contact (lo : 8 ≤ m) (d : 2187^m ∣ 2^k*shortcutStep^[r] x+17) :
    ∃ w, 0<w ∧ Same x (C w) ∧ factor w=257 ∧
      2187^m*threshold w=1184256*2^(11*m-67)*(2^k*shortcutStep^[r] x+17) := by
  obtain ⟨z,e⟩ := d
  have p : 0<z := Nat.pos_of_mul_pos_left (by omega : 0<2187^m*z)
  let w := 2^(11*m-67)*z
  have o : 0<w := Nat.mul_pos (Nat.two_pow_pos _) p
  have a : 2048∣w := (Nat.pow_dvd_pow 2 (by omega : 11≤11*m-67)).trans (Nat.dvd_mul_right _ _)
  have f : factor w=257 := by unfold factor; split_ifs <;> omega
  refine ⟨w,o,?_,f,?_⟩
  · have y : C w=2^(11*m)*z-17 := by
      unfold C w
      rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le (by omega)]
    exact ⟨r,k+(11*m),by rw [y,Function.iterate_add_apply,
      PairedSignedLift.laps _ _ p,←e,Nat.add_sub_cancel,halves]⟩
  rw [threshold,f,e]
  unfold w
  ring

private theorem steps (r x : ℕ) : shortcutStep^[r] x≤2^r*x := by
  induction r with
  | zero => simp
  | succ r ih =>
    have t (u : ℕ) : shortcutStep u≤2*u := by unfold shortcutStep; split <;> omega
    rw [Function.iterate_succ_apply',pow_succ',Nat.mul_assoc]
    exact (t _).trans (Nat.mul_le_mul_left _ ih)

private theorem scale {b A : ℕ} (o : 8≤b)
    (base : 2^(11*b-67)*A<2187^b) (h : ℕ) :
    2^(11*(b+11*h)-67)*(2^h*A)<2187^(b+11*h) := by
  have g := Nat.pow_le_pow_left (by decide : 2^121*2≤2187^11) h
  rw [mul_pow,←pow_mul 2,←pow_mul 2187] at g
  rw [show 11*(b+11*h)-67=11*b-67+121*h by omega,
    pow_add 2 (11*b-67),pow_add 2187]
  have y := Nat.mul_lt_mul_of_pos_right base (Nat.mul_pos (Nat.two_pow_pos (121*h)) (Nat.two_pow_pos h))
  exact lt_of_eq_of_lt (by ring) (y.trans_le (Nat.mul_le_mul_left _ g))

/-- At the ordinary request H, eight turns buy seven free exponents.
    Each additional eleven turns pays for one more unit of clock. -/
theorem earlier_H (p : 0<x) (f : k+r≤7+h)
    (d : 2187^(8+11*h) ∣ 2^k*shortcutStep^[r] x+17) :
    ∃ w, 0<w ∧ Same x (C w) ∧ 2^40*threshold w<x := by
  obtain ⟨w,o,a,_,t⟩ := contact (by omega) d
  refine ⟨w,o,a,?_⟩
  have g := Nat.mul_le_mul_left (2^k) (steps r x)
  rw [←Nat.mul_assoc,←pow_add] at g
  have y := Nat.pow_le_pow_right (by decide : 0<2) f
  rw [pow_add 2 7,Nat.mul_comm] at y
  have z := Nat.mul_le_mul_right x y
  rw [Nat.mul_assoc] at z
  have v : 2^k*shortcutStep^[r] x+17 ≤ 2^h*((2^7+17)*x) := by
    have i := Nat.mul_le_mul_left (2^h) (by omega : 2^7*x+17≤(2^7+17)*x)
    rw [Nat.mul_add] at i
    have := Nat.two_pow_pos h
    omega
  have b := scale (b:=8) (A:=2^40*1184256*(2^7+17)) (by decide) (by decide) h
  apply Nat.lt_of_mul_lt_mul_left (a:=2187^(8+11*h))
  rw [Nat.mul_left_comm,t]
  apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ v)).trans_lt
  exact lt_of_eq_of_lt (by ring) (Nat.mul_lt_mul_of_pos_right b p)

/-- At the right request J, eleven turns suffice for a strict
    improvement even for the smallest possible tariff. -/
theorem earlier_J (p : 0<v) (f : k+r≤1+h)
    (d : 2187^(11+11*h) ∣ 2^k*shortcutStep^[r] (C v)+17) :
    ∃ w, 0<w ∧ Same (C v) (C w) ∧ threshold w<threshold v := by
  obtain ⟨w,o,a,_,t⟩ := contact (by omega) d
  refine ⟨w,o,a,?_⟩
  have g := Nat.mul_le_mul_left (2^k) (steps r (C v))
  rw [←Nat.mul_assoc,←pow_add] at g
  have y := Nat.pow_le_pow_right (by decide : 0<2) f
  have z := Nat.mul_le_mul_right (2^67*v) y
  have i : C v+17=2^67*v := by unfold C; omega
  rw [←i,Nat.mul_add,pow_add 2 1] at z
  have u : 2^k*shortcutStep^[r] (C v)+17 ≤ 2^h*(2^68*v) := by
    have := Nat.two_pow_pos (k+r)
    rw [show 2^h*(2^68*v)=2^1*2^h*(2^67*v) by ring,←i]
    omega
  have b := scale (b:=11) (A:=2^68) (by decide) (by decide) h
  have min : 1184256*v≤threshold v := by
    have := Nat.mul_le_mul_right v (band v).1
    unfold threshold
    rw [Nat.mul_assoc]
    omega
  apply Nat.lt_of_mul_lt_mul_left (a:=2187^(11+11*h))
  rw [t]
  apply (Nat.mul_le_mul_left _ u).trans_lt
  apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ min)
  rw [Nat.mul_left_comm _ 1184256 v]
  exact lt_of_eq_of_lt (by ring)
    (Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right b p) (by decide : 0<1184256))

theorem left_avoids {R : ℕ → ℕ} (s : Schedule R) (u : Left R x)
    (f : k+r≤7+h) : ¬2187^(8+11*h) ∣ 2^k*shortcutStep^[r] x+17 := by
  intro d
  obtain ⟨w,p,a,b⟩ := earlier_H (by have := u.hard.high; omega) f d
  exact (u.fee _ p a).not_ge ((s w p).2.trans b.le)

theorem right_avoids {R : ℕ → ℕ} (u : RightCase R v)
    (f : k+r≤1+h) : ¬2187^(11+11*h) ∣ 2^k*shortcutStep^[r] (C v)+17 := by
  intro d
  obtain ⟨w,p,a,b⟩ := earlier_J u.pos f d
  exact b.not_ge (u.least _ p a)

#print axioms contact
#print axioms earlier_H
#print axioms earlier_J
#print axioms left_avoids
#print axioms right_avoids
end CollatzConjecture.PairedCheapC
