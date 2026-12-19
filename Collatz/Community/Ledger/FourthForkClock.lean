import Collatz.Community.Ledger.OddForkIncoming

/- The optimal incoming clock for a fourth odd departure. We classify
   the short negative inverses by their doubling gaps modulo three. -/
namespace CollatzConjecture.FourthForkClock
open Function NegativePrefix OddForkIncoming FirstForkClock OddForkFour
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem pure {w e u} (p : Path w e u) (hw : w.length=e) : u=2^e := by
  induction p with
  | root => rfl
  | dbl p h ih =>
    rw [List.length_cons] at hw
    rw [h,ih (by omega),pow_succ,mul_comm]
  | odd p h h' ih =>
    have lo : ∀ {z f v}, Path z f v → f≤z.length := by
      intro z f v r
      induction r with
      | root => simp
      | dbl => simp only [List.length_cons]; omega
      | odd => simp only [List.length_cons]; omega
    have := lo p
    rw [List.length_cons] at hw
    omega

private theorem gap {w e u} (p : Path w e u) {h : ℕ} (hw : w.length=h+1+e) :
    ∃ w' f x a y, Path w' f x ∧ w'.length=h+f ∧ e=f+a ∧
      1<x ∧ 3*y=2*x+1 ∧ u=2^a*y := by
  induction p with
  | root => simp at hw
  | dbl p h' ih =>
    rw [List.length_cons] at hw
    obtain ⟨w',f,x,a,y,hp,hl,he,hx,hy,hu⟩ := ih (by omega)
    exact ⟨w',f,x,a+1,y,hp,hl,by omega,hx,hy,by rw [h',hu,pow_succ',mul_assoc]⟩
  | @odd w e u v p hu hv ih =>
    rw [List.length_cons] at hw
    exact ⟨w,e,u,0,v,p,by omega,rfl,hu,hv,by simp⟩

/-- The next inverse odd step prescribes the parity of the doubling gap. -/
private theorem parity {a x y : ℕ} (hy : 3*y=2*(2^a*x)+1) :
    x%3≠0 ∧ (x%3=1 ↔ a%2=0) := by
  have hp : 2^a%3=if a%2=0 then 1 else 2 := by
    clear hy
    induction a with
    | zero => decide
    | succ a ih => rw [pow_succ,Nat.mul_mod,ih]; split_ifs <;> omega
  have he : 2^a*x%3=1 := by omega
  rw [Nat.mul_mod,hp] at he
  split_ifs at he <;> omega

theorem short {e u : ℕ} {w : List Bool} (p : Path w e u) (hw : w.length=4+e)
    (he : e≤8) : e=8 ∧ u=53 := by
  obtain ⟨w3,e3,x3,d,v4,p3,l3,he3,_,h4,hend⟩ := gap (h:=3) p hw
  obtain ⟨w2,e2,x2,c,v3,p2,l2,he2,_,h3,hx3⟩ := gap (h:=2) p3 l3
  obtain ⟨w1,e1,x1,b,v2,p1,l1,he1,_,h2,hx2⟩ := gap (h:=1) p2 l2
  obtain ⟨w0,a,x0,g,v1,p0,l0,he0,hx,h1,hx1⟩ := gap (h:=0) p1 l1
  have ht := pure p0 (by omega)
  rw [ht] at h1 hx
  rw [hx1] at h2
  rw [hx2] at h3
  rw [hx3] at h4
  have ha : a%2=0 := (parity (x:=1) (a:=a) (y:=v1) (by simpa using h1)).2.mp rfl
  have hg := parity h2
  have hb := parity h3
  have hc := parity h4
  have hmin : 4≤a := by
    by_contra! hh
    rcases (show a=0 ∨ a=2 by omega) with rfl|rfl <;> omega
  rcases (show a=4 ∨ a=6 ∨ a=8 by omega) with rfl|rfl|rfl
  · have h11 : v1=11 := by omega
    have hgap : g=3 := by
      by_contra! hn
      have h : g=1 := by omega
      rw [h,h11] at h2
      omega
    rw [hgap,h11] at h2
    have h59 : v2=59 := by omega
    have hstep : b=1 := by omega
    rw [hstep,h59] at h3
    rw [show c=0 by omega] at h4
    rw [show d=0 by omega] at hend
    simp only [pow_zero,one_mul] at h4 hend
    omega
  · have h43 : v1=43 := by omega
    rcases (show g=0 ∨ g=2 by omega) with rfl|rfl
    · rw [h43] at h2
      have h29 : v2=29 := by omega
      rw [show b=1 by omega,h29] at h3
      omega
    · rw [h43] at h2
      rw [show b=0 by omega] at h3
      simp only [pow_zero,one_mul] at h3
      omega
  · omega

def source (t : ℕ) := 63635455 + 67108864*t

private theorem residue {n m : ℕ} (hd : 2^4 ∣ n+1)
    (hp : 2^22*n+2^14*204=3^14*(m+1)) :
    ∃ t, n=base t ∧ m=source t := by
  have h3 : 2^22*n+2^14*204 ≡ 2^22*72566607+2^14*204 [MOD 3^14] := by
    rw [hp]
    unfold Nat.ModEq
    rw [Nat.mul_mod_right]
    decide
  have ht : n ≡ 72566607 [MOD 3^14] :=
    Nat.ModEq.cancel_left_of_coprime (by decide) (Nat.ModEq.add_right_cancel' _ h3)
  have hb : n ≡ 72566607 [MOD 2^4] := by
    apply Nat.ModEq.add_right_cancel' 1
    unfold Nat.ModEq
    rw [Nat.mod_eq_zero_of_dvd hd]
    decide
  have hc : n ≡ 72566607 [MOD 76527504] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (2^4) (3^14))).mp ⟨hb,ht⟩
  refine ⟨n/76527504,?_⟩
  have hz := Nat.mod_add_div n 76527504
  rw [show n%76527504=72566607 from hc] at hz
  refine ⟨hz.symm,?_⟩
  unfold source
  linarith only [hp,hz]

/-- For any smaller starting value and ANY incoming word through the
    even edge, an arrival by step 26 must use exactly 26 shortcut steps.
    Both starts are then forced, with a common parameter. -/
theorem classify {n m j : ℕ} (hd : 2^4 ∣ n+1) (hm : m<n)
    (he : shortcutStep^[j] m=2*shortcutStep^[4] n) (hj : j+1≤26) :
    j=25 ∧ ∃ t, n=base t ∧ m=source t := by
  obtain ⟨r,w,e,u,p,hw,_,ht,_,hz⟩ := (arrival_iff (by decide) hd hm).mp he
  have h8 : 8≤e := by
    by_contra! hh
    have := short p hw hh.le
    omega
  have hlow : 2^8*n ≤ shortcutStep^[r] m := by
    have := (bounds p).2
    have hs := Nat.mul_le_mul_right n (Nat.pow_le_pow_right (show 0<2 by decide) h8)
    rw [mul_add,mul_one] at hz
    omega
  have h14 : 14 ≤ shortcutOddCount r m := by
    by_contra! h
    have := ceiling (u:=13) (show shortcutOddCount r m ≤ 13 by omega)
    linarith only [this,hlow,hm]
  have hr := shortcutOddCount_le r m
  obtain ⟨he8,hu⟩ := short p hw (by omega)
  have hf := full (show shortcutOddCount r m = r by omega)
  rw [he8,hu] at hz
  rw [show r=14 by omega] at hf hz
  exact ⟨by omega,residue hd (m:=m) (by linarith only [hf,hz])⟩

theorem optimal (t : ℕ) : 0<source t ∧ source t < base t ∧
    shortcutStep^[25] (source t)=2*shortcutStep^[4] (base t) ∧
    shortcutStep^[26] (source t)=shortcutStep^[4] (base t) := by
  obtain ⟨m,hm,hl,he,hs⟩ := (broad t).1
  have hd : 2^4 ∣ base t+1 := by unfold base; norm_num; omega
  obtain ⟨_,u,hu,hmu⟩ := classify (j:=25) hd hl he (by decide)
  have hut : u=t := by unfold base at hu; linarith only [hu]
  rw [hut] at hmu
  rw [← hmu]
  exact ⟨hm,hl,he,hs⟩

/-- Characterization of the entire fourth-step optimal family.
    No upper bound on the positive starting values is required. -/
theorem exactly {n m : ℕ} (hd : 2^4 ∣ n+1) :
    (m<n ∧ ∃ j, j+1≤26 ∧ shortcutStep^[j] m=2*shortcutStep^[4] n) ↔
    ∃ t, n=base t ∧ m=source t := by
  constructor
  · rintro ⟨hm,j,hj,he⟩
    exact (classify hd hm he hj).2
  · rintro ⟨t,rfl,rfl⟩
    exact ⟨(optimal t).2.1,25,by decide,(optimal t).2.2.1⟩

/-- Restricting to 45 initial odd departures below the cap leaves
    exactly these fourteen pairs. A different route or clock is allowed
    to solve further starts. -/
theorem fourteen {n m : ℕ} (hd : 2^45 ∣ n+1) (hu : n<2^71) :
    (m<n ∧ ∃ j, j+1≤26 ∧ shortcutStep^[j] m=2*shortcutStep^[4] n) ↔
    ∃ t<14, n=long t ∧ m=visitor t := by
  rw [exactly ((pow_dvd_pow 2 (show 4≤45 by decide)).trans hd)]
  constructor
  · rintro ⟨a,rfl,rfl⟩
    have h3 : base a ≡ 71440108307768934399 [MOD 3^14] := by
      unfold base Nat.ModEq
      rw [Nat.add_mod,Nat.mul_mod,show 76527504%3^14=0 by decide,zero_mul,Nat.zero_mod,add_zero]
      decide
    have h2 : base a ≡ 71440108307768934399 [MOD 2^45] := by
      apply Nat.ModEq.add_right_cancel' 1
      unfold Nat.ModEq
      rw [Nat.mod_eq_zero_of_dvd hd]
      decide
    have hc : base a ≡ 71440108307768934399 [MOD 168285760985348702208] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (2^45) (3^14))).mp ⟨h2,h3⟩
    let t := base a/168285760985348702208
    have hn : base a=long t := by
      have hz := Nat.mod_add_div (base a) 168285760985348702208
      rw [show base a%168285760985348702208=71440108307768934399 from hc] at hz
      exact hz.symm
    refine ⟨t,(illustration t).1.mp (hn ▸ hu),hn,?_⟩
    unfold base long at hn
    unfold source visitor
    linarith only [hn]
  · rintro ⟨t,_,rfl,rfl⟩
    exact ⟨933521996323 + 2199023255552*t,by unfold long base; ring,by unfold visitor source; ring⟩

#print axioms fourteen
#print axioms classify
#print axioms exactly
end CollatzConjecture.FourthForkClock
