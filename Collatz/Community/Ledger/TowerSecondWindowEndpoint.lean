import Collatz.Community.Ledger.TriplingProfile214ThickOriginalS
import Mathlib.Data.Nat.ModEq

/-!
# The exact paper survival test past the first odd tower

For the source `2^r*w-1`, the post-tower start is `z=3^r*w-1` and the
remaining horizon is `Nat.size (w-1)`. If `81*(z+1)-1` is divisible
by `2^h`, the first `h` post-tower parities are prescribed. From clock 11
they alternate through the `1, 2` orbit of the rational center `-80/81`.
This computes the minimum of the actual nonnegative iterates through that
horizon. The lower bound on every prefix also applies when only an initial
part of the remaining horizon is prescribed.
-/

namespace CollatzConjecture.TowerSecondWindowEndpoint

open Function TriplingProfile214ThickOriginalS

private abbrev base : ℕ := 3188326136196712624
private abbrev res (h : ℕ) := base%2^h
private def shortClock (h : ℕ) := if h ≤ 8 then min h 4 else min h 10
private def coef (h : ℕ) := if h ≤ 8 then 1 else 27
private def offset (h : ℕ) := if h ≤ 8 then 0 else 368

private theorem short_le (h : ℕ) : shortClock h ≤ h := by
  unfold shortClock; split <;> exact min_le_left _ _

private theorem residue {h y : ℕ} (hh : h ≤ 64)
    (hy : 81*(y+1) ≡ 1 [MOD 2^h]) : ∃ u, y=res h+2^h*u := by
  have hb : 81*(base+1) ≡ 1 [MOD 2^64] := by decide +kernel
  have e : y+1 ≡ base+1 [MOD 2^h] := Nat.ModEq.cancel_left_of_coprime
    ((show Nat.Coprime 2 81 by decide).pow_left h) (hy.trans ((hb.of_dvd (pow_dvd_pow 2 hh)).symm))
  have q := Nat.ModEq.add_right_cancel' 1 e
  exact ⟨y/2^h,by change y%2^h=base%2^h at q; unfold res; rw [←q];exact (Nat.mod_add_div _ _).symm⟩

private theorem affine {h j : ℕ} (hj : j ≤ h) (a u : ℕ) :
    shortcutStep^[j] (a+2^h*u) = shortcutStep^[j] a +
      (2^(h-j)*shortcutSlope j a)*u := by
  have f : 2^h*u=2^j*(2^(h-j)*u) := by rw [←Nat.mul_assoc,←pow_add];congr 2;omega
  rw [f,shortcutIterate_add_pow];ring

private theorem table : ∀ h j : Fin 15, j.val ≤ h.val →
    shortcutStep^[shortClock h.val] (res h.val) ≤ shortcutStep^[j.val] (res h.val) ∧
    2^(h.val-shortClock h.val)*shortcutSlope (shortClock h.val) (res h.val) ≤ 
      2^(h.val-j.val)*shortcutSlope j.val (res h.val) := by decide +kernel

private theorem values : ∀ h : Fin 15,
    2^(shortClock h.val)*shortcutStep^[shortClock h.val] (res h.val) =
      coef h.val*res h.val+offset h.val ∧
    2^(shortClock h.val)*(2^(h.val-shortClock h.val)*shortcutSlope (shortClock h.val) (res h.val)) =
      coef h.val*2^h.val := by decide +kernel

private theorem small_min {h y : ℕ} (hh : h ≤ 14) (eq : 81*(y+1)≡1 [MOD 2^h]) :
    (∀ j ≤ h, shortcutStep^[shortClock h] y ≤ shortcutStep^[j] y) ∧
    shortcutStep^[shortClock h] y = (coef h*y+offset h)/2^(shortClock h) := by
  obtain ⟨u,rfl⟩ := residue (by omega) eq
  let H:Fin 15:=⟨h,by omega⟩
  constructor
  · intro j hj
    let J:Fin 15:=⟨j,by omega⟩
    obtain ⟨a,b⟩ := table H J hj
    rw [affine (short_le h),affine hj]
    exact Nat.add_le_add a (Nat.mul_le_mul_right u b)
  · obtain ⟨a,b⟩ := values H
    change 2^(shortClock h)*shortcutStep^[shortClock h] (res h)=coef h*res h+offset h at a
    change 2^(shortClock h)*(2^(h-shortClock h)*shortcutSlope (shortClock h) (res h))=coef h*2^h at b
    have f : 2^(shortClock h)*shortcutStep^[shortClock h] (res h+2^h*u)=
        coef h*(res h+2^h*u)+offset h := by
      rw [affine (short_le h),Nat.mul_add,a,←Nat.mul_assoc,b];ring
    rw [←f,Nat.mul_div_cancel_left _ (by positivity)]

private theorem lap (m q e : ℕ) (he : e ≤ 1) :
    shortcutStep^[2*m] (2^(2*m+e)*q+1) = 3^m*2^e*q+1 ∧
    ∀ j ≤ 2*m+e, 3^m*2^e*q+1 ≤ shortcutStep^[j] (2^(2*m+e)*q+1) := by
  induction m generalizing q with
  | zero =>
    simp only [Nat.mul_zero,zero_add,iterate_zero,id_eq,pow_zero,one_mul]
    refine ⟨trivial,?_⟩
    intro j hj
    rcases Nat.eq_zero_or_pos j with rfl|hj0
    · rfl
    · have ej : e=1 := by omega
      have jj : j=1 := by omega
      subst e;subst j
      simp only [iterate_one,pow_one]; rw [show shortcutStep (2*q+1)=3*q+2 from odd_step q];omega
  | succ m ih =>
    let a:=2^(2*m+e)*q
    have start : 2^(2*(m+1)+e)*q+1=4*a+1 := by
      rw [show 2*(m+1)+e=(2*m+e)+2 by omega,pow_add];dsimp [a];ring
    have go1 : shortcutStep (4*a+1)=6*a+2 := by
      change T (4*a+1)=6*a+2
      rw [show 4*a=2*(2*a) by ring,odd_step];ring
    have go2 : shortcutStep^[2] (4*a+1)= 2^(2*m+e)*(3*q)+1 := by
      change shortcutStep (shortcutStep (4*a+1))=_;rw [go1]
      have t : 6*a+2=2*(3*a+1) := by ring
      rw [t,show shortcutStep (2*(3*a+1))=3*a+1 from even_step _];dsimp [a];ring
    have z := ih (3*q)
    have price : 3^(m+1)*2^e*q+1 = 3^m*2^e*(3*q)+1 := by rw [pow_succ];ring
    rw [start,price]
    constructor
    · rw [show 2*(m+1)=2*m+2 by omega,iterate_add_apply,go2];exact z.1
    · intro j hj
      by_cases early : j<2
      · have low : 3^m*2^e*(3*q)+1 ≤ 4*a+1 := by
          have p : (3:ℕ)^m ≤ 4^m := Nat.pow_le_pow_left (by decide) _
          have ap : a=4^m*2^e*q := by dsimp [a];rw [pow_add,pow_mul];rfl
          rw [ap]
          calc _ = 3*(3^m*(2^e*q))+1 := by ring
               _ ≤ 4*(4^m*(2^e*q))+1 := Nat.add_le_add_right
                 (Nat.mul_le_mul (by decide) (Nat.mul_le_mul_right _ p)) _
               _ = _ := by ring
        interval_cases j
        · exact low
        · simpa only [iterate_one,go1] using (show 3^m*2^e*(3*q)+1 ≤ 6*a+2 by omega)
      · have j' : j=(j-2)+2 := by omega
        rw [j',iterate_add_apply,go2];exact z.2 _ (by omega)

private theorem prefix11 {y b : ℕ} (eq : 81*(y+1)=1+2^11*b) :
    shortcutStep^[11] y=b+1 ∧ 3*shortcutStep^[10] y=2*b+1 ∧
      ∀ i ≤ 11, shortcutStep^[10] y ≤ shortcutStep^[i] y := by
  have mod : 81*(y+1) ≡ 1 [MOD 2^11] := by
    rw [eq]; change (1+2^11*b)%2^11 = 1%2^11;omega
  obtain ⟨u,hu⟩ := residue (by decide : 11 ≤ 64) mod
  have h0 : res 11=176 := by decide
  have b10 : shortcutStep^[10] (res 11)=5 := by decide
  have s10 : 2^(11-10)*shortcutSlope 10 (res 11)=54 := by decide
  have b11 : shortcutStep^[11] (res 11)=8 := by decide
  have s11 : 2^(11-11)*shortcutSlope 11 (res 11)=81 := by decide
  have cond := (small_min (by decide : 11 ≤ 14) mod).1
  rw [show shortClock 11=10 by decide] at cond
  refine ⟨?_,?_,cond⟩
  · rw [hu,affine (by decide : 11 ≤ 11),b11,s11];rw [h0] at hu;omega
  · rw [hu,affine (by decide : 10 ≤ 11),b10,s10];rw [h0] at hu;omega

private theorem switch_point (m : ℕ) (hm : 2 ≤ m) :
    3*3^m+2 ≤ 2*2^(2*m) := by
  obtain ⟨p,rfl⟩ : ∃ p,m=p+2 := ⟨m-2,by omega⟩
  have pos : 0<(4:ℕ)^p := by positivity
  have cmp : (3:ℕ)^p ≤ 4^p := Nat.pow_le_pow_left (by decide) _
  rw [pow_add,show 2*(p+2)=2*p+4 by omega,pow_add,pow_mul]
  change 3*(3^p*9)+2 ≤ 2*(4^p*16);omega

private theorem long_min {m e y q : ℕ} (hm : 2 ≤ m) (he : e ≤ 1)
    (eq : 81*(y+1)=1+2^(11+2*m+e)*q) :
    shortcutStep^[11+2*m] y=3^m*2^e*q+1 ∧
      ∀ j ≤ 11+2*m+e, 3^m*2^e*q+1 ≤ shortcutStep^[j] y := by
  have pos : 0<q := by
    by_contra! h
    have zero : q=0 := by omega
    rw [zero,Nat.mul_zero] at eq
    omega
  have e0 : 81*(y+1)=1+2^11*(2^(2*m+e)*q) := by
    rw [eq,show 11+2*m+e=11+(2*m+e) by omega,pow_add];ring
  obtain ⟨start,tenth,min11⟩ := prefix11 e0
  obtain ⟨last,lower⟩ := lap m q e he
  have first : 3^m*2^e*q+1 ≤ shortcutStep^[10] y := by
    have pay := Nat.mul_le_mul_right (2^e*q) (switch_point m hm)
    have pos' : 0<2^e*q := by positivity
    rw [pow_add] at tenth
    nlinarith only [pay,pos',tenth]
  constructor
  · rw [Nat.add_comm,iterate_add_apply,start];exact last
  · intro j hj
    by_cases h : j ≤ 11
    · exact first.trans (min11 j h)
    · rw [show j=(j-11)+11 by omega,iterate_add_apply,start];exact lower _ (by omega)

/-- When at least fifteen post-tower steps are fixed, the final clock of the
same parity as 11 is the minimum. The endpoint formula covers both parities. -/
theorem post_window_minimum {n z q : ℕ} (hn : 15 ≤ n) (eq : 81*(z+1)=1+2^n*q) :
    shortcutStep^[11+2*((n-11)/2)] z=3^((n-11)/2)*2^((n-11)%2)*q+1 ∧
    ∀ i ≤ n, 3^((n-11)/2)*2^((n-11)%2)*q+1 ≤ shortcutStep^[i] z := by
  let m:=(n-11)/2
  let e:=(n-11)%2
  have hh : n=11+2*m+e := by dsimp [m,e];omega
  have hm : 2 ≤ m := by dsimp [m];omega
  have he : e ≤ 1 := by dsimp [e];omega
  have h := long_min hm he (hh ▸ eq : 81*(z+1)=1+2^(11+2*m+e)*q)
  exact ⟨h.1,fun i hi => h.2 i (hh ▸ hi)⟩

/-- A simpler lower bound valid at every clock through the fixed window. -/
theorem post_window_lower {n z q : ℕ} (hn : 15 ≤ n) (eq : 81*(z+1)=1+2^n*q) :
    ∀ i ≤ n, 3^((n-11)/2)*q ≤ shortcutStep^[i] z := by
  intro i hi
  have h := (post_window_minimum hn eq).2 i hi
  have z' : 3^((n-11)/2) ≤ 3^((n-11)/2)*2^((n-11)%2) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  exact (Nat.mul_le_mul_right q z').trans ((Nat.le_succ _).trans h)

/-- The exact minimum of the post-tower portion of the full binary-length test.
For a short window `q` drops out of the expression. -/
def windowMinimum (h y q : ℕ) : ℕ :=
  if h ≤ 8 then y/2^(min h 4)
  else if h ≤ 14 then (27*y+368)/2^(min h 10)
  else 3^((h-11)/2)*2^((h-11)%2)*q+1

/-- The stated minimum is attained at one of the allowed clocks and bounds
every iterate in the prescribed window. -/
theorem minimum_spec {h y q : ℕ} (eq : 81*(y+1)=1+2^h*q) :
    (∃ i ≤ h, shortcutStep^[i] y=windowMinimum h y q) ∧
    ∀ i ≤ h, windowMinimum h y q ≤ shortcutStep^[i] y := by
  by_cases short : h ≤ 14
  · have mod : 81*(y+1)≡1 [MOD 2^h] := by
      rw [eq,add_comm];exact Nat.ModEq.modulus_mul_add
    obtain ⟨minimal,value⟩ := small_min short mod
    have price : shortcutStep^[shortClock h] y=windowMinimum h y q := by
      by_cases low : h ≤ 8 <;> simpa [windowMinimum,coef,offset,shortClock,low,short] using value
    exact ⟨⟨_,short_le h,price⟩,fun i hi => price ▸ minimal i hi⟩
  · have hlong : 15 ≤ h := by omega
    obtain ⟨value,lower⟩ := post_window_minimum hlong eq
    have p : windowMinimum h y q = 3^((h-11)/2)*2^((h-11)%2)*q+1 := by
      simp [windowMinimum,short,show ¬h ≤ 8 by omega]
    rw [p];exact ⟨⟨_,by omega,value⟩,lower⟩

private def endCoef (n : ℕ) :=
  if n ≤ 4 then 1 else if n=5 then 3 else if n ≤ 7 then 9 else 27

private def endOffset (n : ℕ) :=
  if n ≤ 4 then 0 else if n=5 then 16 else if n ≤ 7 then 80 else 368

/-- The actual last iterate of a prescribed window, including an odd final
step following the last minimum. All clocks have a closed arithmetic value. -/
def windowEnd (n z q : ℕ) : ℕ :=
  if n ≤ 10 then (endCoef n*z+endOffset n)/2^n
  else if (n-11)%2=0 then 1+3^((n-11)/2)*q
  else 2+3^((n-11)/2+1)*q

private theorem endTable : ∀ n : Fin 11,
    2^n.val*shortcutStep^[n.val] (res n.val)=endCoef n.val*res n.val+endOffset n.val ∧
    shortcutSlope n.val (res n.val)=endCoef n.val := by decide +kernel

private theorem end_lap {m e z q : ℕ} (he : e ≤ 1)
    (eq : 81*(z+1)=1+2^(11+2*m+e)*q) :
    shortcutStep^[11+2*m+e] z=if e=0 then 1+3^m*q else 2+3^(m+1)*q := by
  have e0 : 81*(z+1)=1+2^11*(2^(2*m+e)*q) := by
    rw [eq,show 11+2*m+e=11+(2*m+e) by omega,pow_add];ring
  have start := (prefix11 e0).1
  have last : shortcutStep^[11+2*m] z=3^m*2^e*q+1 := by
    rw [Nat.add_comm,iterate_add_apply,start];exact (lap m q e he).1
  interval_cases e
  · simpa [Nat.add_comm] using last
  · simp only [one_ne_zero,ite_false,iterate_succ_apply',last,pow_one]
    have ident : 3^m*2*q+1=2*(3^m*q)+1 := by ring
    rw [ident,show shortcutStep (2*(3^m*q)+1)=3*(3^m*q)+2 from odd_step _,pow_succ];ring

/-- The arithmetic endpoint determines even the last high step when the
minimum in the window occurs one clock earlier. -/
theorem end_spec {n z q : ℕ} (eq : 81*(z+1)=1+2^n*q) :
    shortcutStep^[n] z=windowEnd n z q := by
  by_cases small : n ≤ 10
  · have mod : 81*(z+1) ≡ 1 [MOD 2^n] := by
      rw [eq,add_comm];exact Nat.ModEq.modulus_mul_add
    obtain ⟨u,hu⟩ := residue (by omega) mod
    let N:Fin 11:=⟨n,by omega⟩
    obtain ⟨baseVal,slope⟩ := endTable N
    change 2^n*shortcutStep^[n] (res n)=endCoef n*res n+endOffset n at baseVal
    change shortcutSlope n (res n)=endCoef n at slope
    have price : 2^n*shortcutStep^[n] z=endCoef n*z+endOffset n := by
      rw [hu,shortcutIterate_add_pow,slope,Nat.mul_add,baseVal];ring
    rw [windowEnd,ite_eq_left small,←price,Nat.mul_div_cancel_left _ (show 0<(2:ℕ)^n by positivity)]
  · let m:=(n-11)/2
    let e:=(n-11)%2
    have hh : n=11+2*m+e := by dsimp [m,e];omega
    have he : e ≤ 1 := by dsimp [e];omega
    have t := end_lap he (hh ▸ eq : 81*(z+1)=1+2^(11+2*m+e)*q)
    rw [←hh] at t
    simpa only [windowEnd,ite_eq_right small] using t

/-- The inclusive original paper survival test on this single source is exactly
one explicit endpoint inequality. Here `h` is the number of post-tower clocks
actually inspected by `Nat.size`. Additional dyadic precision is unnecessary. -/
theorem source_survives_iff {r w h q : ℕ} (hw : 0<w)
    (size : Nat.size (2^r*w-1)=r+h)
    (window : 3^(r+4)*w=1+2^h*q) :
    PaperE (2^r*w-1) ↔ 2^r*w-1 ≤ windowMinimum h (3^r*w-1) q := by
  let x:=2^r*w-1
  let y:=3^r*w-1
  have yp : 0<3^r*w := by positivity
  have e : 81*(y+1)=1+2^h*q := by
    have y' : y+1=3^r*w := by dsimp [y];omega
    rw [y',←window,pow_add];ring
  obtain ⟨⟨i,hi,hmin⟩,lower⟩ := minimum_spec e
  have first : shortcutStep^[r] x=y := odd_run_endpoint r w hw
  constructor
  · intro live
    have hi' := live (i+r) (by rw [size];omega)
    change x ≤ shortcutStep^[i+r] x at hi'
    rw [iterate_add_apply,first,hmin] at hi';exact hi'
  · intro bound j hj
    rw [size] at hj
    by_cases initial : j ≤ r
    · exact odd_run_survives r w hw j initial
    · change x ≤ shortcutStep^[j] x
      rw [show j=(j-r)+r by omega,iterate_add_apply,first]
      exact bound.trans (lower _ (by omega))

/-- The number of clocks remaining after the odd tower is the bit length of
`w-1`, also when `w` is a power of two. -/
theorem source_size (r w : ℕ) (hw : 0<w) :
    Nat.size (2^r*w-1)=r+Nat.size (w-1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have pos : 0<2^r*w := by positivity
    have step : 2^(r+1)*w-1=Nat.bit true (2^r*w-1) := by
      rw [pow_succ,Nat.bit_val,Bool.toNat_true]
      have transform : 2^r*2*w=2*(2^r*w) := by ring
      rw [transform];omega
    have nz : Nat.bit true (2^r*w-1)≠0 := by rw [Nat.bit_val,Bool.toNat_true];omega
    rw [step,Nat.size_bit nz,ih];omega

/-- A criterion using only the tower cofactor to specify the remaining clock. -/
theorem cofactor_survives_iff {r w q : ℕ} (hw : 0<w)
    (window : 3^(r+4)*w=1+2^(Nat.size (w-1))*q) :
    PaperE (2^r*w-1) ↔
      2^r*w-1 ≤ windowMinimum (Nat.size (w-1)) (3^r*w-1) q :=
  source_survives_iff hw (source_size r w hw) window

#print axioms post_window_minimum
#print axioms post_window_lower
#print axioms minimum_spec
#print axioms end_spec
#print axioms source_survives_iff
#print axioms source_size
#print axioms cofactor_survives_iff

end CollatzConjecture.TowerSecondWindowEndpoint
