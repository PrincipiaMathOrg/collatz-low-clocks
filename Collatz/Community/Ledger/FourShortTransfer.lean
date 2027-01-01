import Collatz.Community.Ledger.PairedRunTransfer

/-!
# Four short runs after each longer run

The helper at a ready boundary satisfies 59049*(y+5)=28871*(x+5).
Every sequence starts with five shorts or has a first long tile before
that point. In either case the entry construction supplies both the
initial divisibility and a strictly smaller positive helper start.
-/
namespace CollatzConjecture.FourShortTransfer

/-- The head acts first. A true bit denotes O and a false bit denotes E. -/
def coeff : List Bool → ℕ
  | [] => 1
  | false :: w => coeff w
  | true :: w => 3 * coeff w

/-- Constant term of the numerator over the common denominator 2 ^ w.length. -/
def bias : List Bool → ℕ
  | [] => 0
  | false :: w => 2 * bias w
  | true :: w => coeff w + 2 * bias w

private theorem coeff_mod (w : List Bool) : coeff w % 2 = 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp only [coeff] <;> omega

/-- Integrality forces the first letter's parity, then the same holds for the tail. -/
theorem word_sound (w : List Bool) {x y : ℕ}
    (eq : coeff w * x + bias w = 2 ^ w.length * y) : shortcutStep^[w.length] x = y := by
  induction w generalizing x with
  | nil => simpa [coeff, bias] using eq
  | cons b w ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    apply ih
    let t := if b then 3 * x + 1 else x
    have h : coeff w * t + 2 * bias w = 2 * (2 ^ w.length * y) := by
      rw [List.length_cons, pow_succ', Nat.mul_assoc] at eq
      rw [← eq]
      cases b <;> simp [t, coeff, bias]
      ring
    have parity : t % 2 = 0 := by
      have m := congrArg (· % 2) h
      simp only [Nat.add_mul_mod_self_left, Nat.mul_mod (coeff w), coeff_mod, one_mul,
        Nat.mod_mod, Nat.mul_mod_right] at m
      exact m
    have first : t = 2 * shortcutStep x := by
      cases b <;> simp [t, shortcutStep, Nat.even_iff] at parity ⊢ <;> split <;> omega
    rw [first, mul_left_comm (coeff w), ← mul_add] at h
    exact Nat.eq_of_mul_eq_mul_left (by decide) h

end CollatzConjecture.FourShortTransfer

namespace CollatzConjecture.FourShortTransfer
open Function
open PairedRunTransfer (Run)
local notation "T" => shortcutStep
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

def Shorts : ℕ → ℕ → ℕ → Prop
  | 0, x, z => x = z
  | i+1, x, z => ∃ y, Run 0 x y ∧ Shorts i y z

def Long (j x z : ℕ) : Prop := ∃ y, Run j x y ∧ Shorts 4 y z

def Tile (x z : ℕ) : Prop := Run 0 x z ∨ Long 1 x z ∨ Long 2 x z

def TilePattern (m : ℕ) : Prop :=
  ∃ x : ℕ → ℕ, x 0 = m ∧ ∀ i, Tile (x i) (x (i+1))

variable {x y z m t j : ℕ}

theorem short_eq (r : Run 0 x z) : 8*(z+5) = 9*(x+5) := by
  have e := r.eq
  norm_num at e
  omega

theorem Shorts.eq (s : Shorts t x z) : 8^t*(z+5) = 9^t*(x+5) := by
  induction t generalizing x with
  | zero =>
    change x=z at s
    rw [s]
    simp
  | succ t ih =>
    obtain ⟨v,a,b⟩ := s
    rw [pow_succ',mul_assoc,ih b,mul_left_comm,short_eq a,pow_succ,mul_assoc]

theorem Long.eq (l : Long j x z) :
    32768 * 2^j * (z+5) = 59049 * (3^j*(x+1) + 4*2^j) := by
  obtain ⟨v,r,s⟩ := l
  have e := r.eq
  have b := s.eq
  norm_num at b
  nlinarith only [e,congrArg (fun u : ℕ => 8*2^j*u) b]

theorem Tile.initial (h : Tile x z) : 4 ∣ x+5 := by
  rcases h with a|⟨_,a,_⟩|⟨_,a,_⟩ <;> exact a.initial

theorem Tile.grows (h : Tile x z) : x < z := by
  rcases h with a | a | a
  · have := short_eq a
    omega
  · have := a.eq
    norm_num at this
    omega
  · have := a.eq
    norm_num at this
    omega

private theorem small (n : Fin 27) :
    (9*(n.val+1))%32 ≠ 28 ∧ (27*(n.val+1))%64 ≠ 56 ∧
    (81*(n.val+1))%128 ≠ 112 := by
  exact (by decide +kernel :
    ∀ i : Fin 27, (9*(i.val+1))%32 ≠ 28 ∧ (27*(i.val+1))%64 ≠ 56 ∧
      (81*(i.val+1))%128 ≠ 112) n

theorem TilePattern.bound (h : TilePattern m) : 27 ≤ m := by
  obtain ⟨x,rfl,step⟩ := h
  by_contra! lt
  obtain ⟨p,q,u⟩ := small ⟨_,lt⟩
  dsimp only at p q u
  rcases step 0 with a | ⟨v,r,b⟩ | ⟨v,r,b⟩
  · have e := a.eq
    have d := (step 1).initial
    norm_num at e
    omega
  · obtain ⟨_,a,_⟩ := b
    have d := a.initial
    have e := r.eq
    norm_num at e
    omega
  · obtain ⟨_,a,_⟩ := b
    have d := a.initial
    have e := r.eq
    norm_num at e
    omega

def Link (x y : ℕ) : Prop := 59049*(y+5)=28871*(x+5)

def Ready (x : ℕ) : Prop := 59049 ∣ x+5

theorem Ready.link (r : Ready z) : ∃ y, Link z y := by
  obtain ⟨u,e⟩ := r
  have p : 0 < u := by omega
  exact ⟨28871*u-5, by unfold Link; omega⟩

theorem Long.ready (l : Long j x z) : Ready z := by
  have co : Nat.Coprime 59049 (32768*2^j) := by
    rw [show 32768 = (2:ℕ)^15 by decide, ← pow_add]
    exact (by decide : Nat.Coprime 59049 2).pow_right _
  exact co.dvd_of_dvd_mul_left ⟨_,l.eq⟩

theorem Tile.ready (l : Tile x z) (p : Ready x) : Ready z := by
  rcases l with r|r|r
  · have e := short_eq r
    apply (by decide : Nat.Coprime 59049 8).dvd_of_dvd_mul_left
    rw [e]
    exact dvd_mul_of_dvd_right p _
  · exact r.ready
  · exact r.ready

theorem Link.ready (l : Link x y) : Ready x :=
  (by decide : Nat.Coprime 59049 28871).dvd_of_dvd_mul_left ⟨y+5,l.symm⟩

def Entrance (m y : ℕ) : Prop := ∃ a i : ℕ, 0 < a ∧ a < m ∧ T^[i] a = y

/-- The reduced numerator is U*m+V-B. Its denominator R is coprime to
    the inverse word's odd coefficient, so integrality needs no guard. -/
theorem enter_via (w : List Bool) (U V B R : ℕ)
    (hm : 27 ≤ m) (pr : 0 < R) (slope : U < R)
    (lo : R+B ≤ U*27+V) (hi : U*27+V < R*27+B)
    (co : Nat.Coprime R (coeff w))
    (eq : R*(2^w.length*y)+coeff w*B = coeff w*(U*m+V)+R*bias w) : Entrance m y := by
  let L := U*m+V-B
  have low : R ≤ L := by
    have h := Nat.mul_le_mul_left U hm
    unfold L
    omega
  have up : L < R*m := by
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le hm
    have h := Nat.mul_le_mul_right k slope.le
    unfold L
    rw [e,mul_add,mul_add R]
    omega
  have defn : U*m+V=L+B := by unfold L at *; omega
  rw [defn,mul_add] at eq
  have dv : R ∣ coeff w*L := by
    exact ⟨2^w.length*y-bias w,by rw [Nat.mul_sub R];omega⟩
  obtain ⟨a,ea⟩ := co.dvd_of_dvd_mul_left dv
  rw [ea] at low up eq
  have pos : 0 < a := by
    by_contra! hn
    rw [show a=0 by omega,mul_zero] at low
    omega
  refine ⟨a,w.length,pos,Nat.lt_of_mul_lt_mul_left up,word_sound w ?_⟩
  apply Nat.eq_of_mul_eq_mul_left pr
  rw [mul_add,mul_left_comm R (coeff w)]
  omega

private theorem entrance_five (hm : 27 ≤ m)
    (s : Shorts 5 m z) (k : Link z y) : Entrance m y := by
  have e := s.eq
  norm_num at e
  unfold Link at k
  -- No inverse steps after five initial shorts.
  apply enter_via [] 28871 0 19485 32768
    hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  change 32768*(1*y)+1*19485 = 1*(28871*m+0)+32768*0
  linarith only [e,k]

private theorem entrance_01 (hm : 27 ≤ m)
    (s : Shorts 0 m x) (l : Long 1 x z) (k : Link z y) : Entrance m y := by
  have e := s.eq
  have f := l.eq
  norm_num at e f
  unfold Link at k
  -- Read the inverse word O in reverse for the forward orbit.
  apply enter_via [true] 28871 0 14289 32768
    hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  change 32768*(2*y)+3*14289 = 3*(28871*m+0)+32768*1
  linarith only [e,f,k]

private theorem entrance_02 (hm : 27 ≤ m)
    (s : Shorts 0 m x) (l : Long 2 x z) (k : Link z y) : Entrance m y := by
  have e := s.eq
  have f := l.eq
  norm_num at e f
  unfold Link at k
  -- Read the inverse word OO in reverse for the forward orbit.
  apply enter_via [true,true] 28871 0 10825 32768
    hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  change 32768*(4*y)+9*10825 = 9*(28871*m+0)+32768*5
  linarith only [e,f,k]

private theorem entrance_11 (hm : 27 ≤ m)
    (s : Shorts 1 m x) (l : Long 1 x z) (k : Link z y) : Entrance m y := by
  have e := s.eq
  have f := l.eq
  norm_num at e f
  unfold Link at k
  -- Read the inverse word O in reverse for the forward orbit.
  apply enter_via [true] 259839 30043 0 262144
    hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  change 262144*(2*y)+3*0 = 3*(259839*m+30043)+262144*1
  linarith only [e,f,k]

private theorem entrance_12 (hm : 27 ≤ m)
    (s : Shorts 1 m x) (l : Long 2 x z) (k : Link z y) : Entrance m y := by
  have e := s.eq
  have f := l.eq
  norm_num at e f
  unfold Link at k
  -- Read the inverse word OO in reverse for the forward orbit.
  apply enter_via [true,true] 259839 57755 0 262144
    hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  change 262144*(4*y)+9*0 = 9*(259839*m+57755)+262144*5
  linarith only [e,f,k]

private theorem entrance_21 (hm : 27 ≤ m)
    (s : Shorts 2 m x) (l : Long 1 x z) (k : Link z y) : Entrance m y := by
  have e := s.eq
  have f := l.eq
  norm_num at e f
  unfold Link at k
  -- Read the inverse word OEOEOOO in reverse for the forward orbit.
  apply enter_via [true,true,true,false,true,false,true] 28871 0 10525 32768
    hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  change 32768*(128*y)+243*10525 = 243*(28871*m+0)+32768*283
  linarith only [e,f,k]

private theorem entrance_22 (hm : 27 ≤ m)
    (s : Shorts 2 m x) (l : Long 2 x z) (k : Link z y) : Entrance m y := by
  have e := s.eq
  have f := l.eq
  norm_num at e f
  unfold Link at k
  -- Read the inverse word OOO in reverse for the forward orbit.
  apply enter_via [true,true,true] 779517 237553 0 1048576
    hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  change 1048576*(8*y)+27*0 = 27*(779517*m+237553)+1048576*19
  linarith only [e,f,k]

private theorem entrance_31 (hm : 27 ≤ m)
    (s : Shorts 3 m x) (l : Long 1 x z) (k : Link z y) : Entrance m y := by
  have e := s.eq
  have f := l.eq
  norm_num at e f
  unfold Link at k
  -- Read the inverse word OEOEOOO in reverse for the forward orbit.
  apply enter_via [true,true,true,false,true,false,true] 259839 60155 0 262144
    hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  change 262144*(128*y)+243*0 = 243*(259839*m+60155)+262144*283
  linarith only [e,f,k]

private theorem entrance_32 (hm : 27 ≤ m)
    (s : Shorts 3 m x) (l : Long 2 x z) (k : Link z y) : Entrance m y := by
  have e := s.eq
  have f := l.eq
  norm_num at e f
  unfold Link at k
  -- Read the inverse word OOO in reverse for the forward orbit.
  apply enter_via [true,true,true] 7015653 5798009 0 8388608
    hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  change 8388608*(8*y)+27*0 = 27*(7015653*m+5798009)+8388608*19
  linarith only [e,f,k]

private theorem entrance_41 (hm : 27 ≤ m)
    (s : Shorts 4 m x) (l : Long 1 x z) (k : Link z y) : Entrance m y := by
  have e := s.eq
  have f := l.eq
  norm_num at e f
  unfold Link at k
  -- Read the inverse word OEOEOOOO in reverse for the forward orbit.
  apply enter_via [true,true,true,true,false,true,false,true] 779517 243953 0 1048576
    hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  change 1048576*(256*y)+729*0 = 729*(779517*m+243953)+1048576*809
  linarith only [e,f,k]

private theorem entrance_42 (hm : 27 ≤ m)
    (s : Shorts 4 m x) (l : Long 2 x z) (k : Link z y) : Entrance m y := by
  have e := s.eq
  have f := l.eq
  norm_num at e f
  unfold Link at k
  -- Read the inverse word OOO in reverse for the forward orbit.
  apply enter_via [true,true,true] 63140877 81462337 0 67108864
    hm (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  change 67108864*(8*y)+27*0 = 27*(63140877*m+81462337)+67108864*19
  linarith only [e,f,k]

theorem transfer {w : ℕ} (l : Tile x z) (a : Link x y) (b : Link z w) :
    ∃ i : ℕ, T^[i] y = w := by
  unfold Link at a b
  rcases l with r|r|r
  · -- OOE
    have e := short_eq r
    refine ⟨3,word_sound [true,true,false] ?_⟩
    change 9*y+5 = 8*w
    linarith only [a,b,e]
  · -- OOOOEEEOOOOOEOEO
    have e := r.eq
    norm_num at e
    refine ⟨16,word_sound [true,true,true,true,false,false,false,true,true,true,true,true,false,true,false,true] ?_⟩
    change 177147*y+442571 = 65536*w
    linarith only [a,b,e]
  · -- OOOEOEOOEOEOOEOOO
    have e := r.eq
    norm_num at e
    refine ⟨17,word_sound [true,true,true,false,true,false,true,true,false,true,false,true,true,false,true,true,true] ?_⟩
    change 531441*y+1424425 = 131072*w
    linarith only [a,b,e]

theorem Shorts.append (s : Shorts t m x) (r : Run 0 x z) : Shorts (t+1) m z := by
  induction t generalizing m with
  | zero =>
    change m=x at s
    subst m
    exact ⟨z,r,rfl⟩
  | succ i ih =>
    obtain ⟨v,a,b⟩ := s
    exact ⟨v,a,ih b⟩

theorem prefix_cases (x : ℕ → ℕ) (step : ∀ i, Tile (x i) (x (i+1))) (n : ℕ) :
    Shorts n (x 0) (x n) ∨
    ∃ i, i < n ∧ Shorts i (x 0) (x i) ∧ (Long 1 (x i) (x (i+1)) ∨ Long 2 (x i) (x (i+1))) := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rcases ih with s|⟨i,p,h,a⟩
    · rcases step n with r|r
      · exact Or.inl (s.append r)
      · exact Or.inr ⟨n,by omega,s,r⟩
    · exact Or.inr ⟨i,by omega,h,a⟩

theorem enter_long (hm : 27 ≤ m) (ht : t < 5)
    (s : Shorts t m x) (l : Long 1 x z ∨ Long 2 x z) (k : Link z y) : Entrance m y := by
  have : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl
  · exact l.elim (fun a => entrance_01 hm s a k) (fun a => entrance_02 hm s a k)
  · exact l.elim (fun a => entrance_11 hm s a k) (fun a => entrance_12 hm s a k)
  · exact l.elim (fun a => entrance_21 hm s a k) (fun a => entrance_22 hm s a k)
  · exact l.elim (fun a => entrance_31 hm s a k) (fun a => entrance_32 hm s a k)
  · exact l.elim (fun a => entrance_41 hm s a k) (fun a => entrance_42 hm s a k)

theorem enter (x : ℕ → ℕ) (step : ∀ i, Tile (x i) (x (i+1))) (hm : 27 ≤ x 0) :
    ∃ i y, Link (x i) y ∧ Entrance (x 0) y := by
  rcases prefix_cases x step 5 with s|⟨i,p,s,l⟩
  · have ready : Ready (x 5) := by
      apply (by decide : Nat.Coprime 59049 32768).dvd_of_dvd_mul_left
      exact ⟨x 0+5,s.eq⟩
    obtain ⟨y,k⟩ := ready.link
    exact ⟨5,y,k,entrance_five hm s k⟩
  · have ready : Ready (x (i+1)) := l.elim Long.ready Long.ready
    obtain ⟨y,k⟩ := ready.link
    exact ⟨i+1,y,k,enter_long hm p s l k⟩

/-- No arithmetic guard is required at the initial start. -/
theorem fourShort {m : ℕ} (h : TilePattern m) :
    ∃ a, 0 < a ∧ a < m ∧ HasUnboundedOrbit a := by
  have hm := h.bound
  obtain ⟨x,rfl,step⟩ := h
  obtain ⟨i,y,k,a,t,pa,lt,e⟩ := enter x step hm
  refine ⟨a,pa,lt,?_⟩
  have walk (j : ℕ) : ∃ u v : ℕ, T^[u] a = v ∧ Link (x (i+j)) v := by
    induction j with
    | zero => exact ⟨t,y,e,k⟩
    | succ j ih =>
      obtain ⟨u,v,p,d⟩ := ih
      obtain ⟨w,hw⟩ := ((step (i+j)).ready d.ready).link
      obtain ⟨b,hb⟩ := transfer (step (i+j)) d hw
      exact ⟨b+u,w,by rw [iterate_add_apply,p,hb],hw⟩
  have grow (j : ℕ) : j ≤ x j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have := (step j).grows
      omega
  intro B
  obtain ⟨u,v,hv,link⟩ := walk (59049*(B+5))
  obtain ⟨n,hn⟩ := exists_collatzIterate_eq_shortcutIterate u a
  refine ⟨n,?_⟩
  rw [hn,hv]
  have := grow (i+59049*(B+5))
  unfold Link at link
  omega

#print axioms word_sound
#print axioms TilePattern.bound
#print axioms transfer
#print axioms enter
#print axioms fourShort

end CollatzConjecture.FourShortTransfer
