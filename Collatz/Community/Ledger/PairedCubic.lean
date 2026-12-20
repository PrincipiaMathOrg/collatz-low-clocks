import Collatz.Community.Ledger.PairedOrbitCover

/-!
# A uniform B contact via three odd preimages

Put e = 3^11 and P = 2·3^10. Use one power 2^r to send a ternary
unit y to 35 modulo e², then vary the exponents by multiples of P.
The four varying powers have weights (35, -18, -24, -128). Their
exponents in W = 2^P follow
  e·(c,7,14,18) + t·(0,-4,3,0) + d·(16,-8,-8,7).
For the associated weighted scalar product, both directions have
zero mean and are orthogonal. The last direction has zero norm.
These cancellations give the successive linear, quadratic and cubic
lifts in choose_code. All numerical polynomial identities below
are checked by ring, including the modular quartic recurrence.

The output remains a large finite price. It makes no claim about
the full H or J covers.
-/
namespace CollatzConjecture.PairedCubic
open PairedOrbitCover
set_option maxHeartbeats 6000000
set_option maxRecDepth 35000

private theorem small (a b : ℤ) (u : ¬3 ∣ b) : ∃ k : ℕ, k<3 ∧ (3:ℤ) ∣ a+b*k := by
  by_cases z : 3 ∣ a
  · exact ⟨0,by decide,by simpa⟩
  by_cases l : 3 ∣ a+b
  · exact ⟨1,by decide,by simpa⟩
  have A : a%3=1 ∨ a%3=2 := by omega
  have B : b%3=1 ∨ b%3=2 := by omega
  exact ⟨2,by decide,by norm_num; rcases A with A|A <;> rcases B with B|B <;> omega⟩

private theorem hensel (A B C D : ℤ) (h : ¬3∣B) (c : 3∣C) (b : ¬3∣B+D) (n : ℕ) :
    ∃ k : ℕ, k<3^n ∧ (3:ℤ)^n ∣ A+B*k+C*k^2+D*k^3 := by
  induction n with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    by_cases l : n=0
    · subst n
      obtain ⟨k,o,f⟩ := small A (B+D) b
      refine ⟨k,o,?_⟩
      have : k=0 ∨ k=1 ∨ k=2 := by omega
      rcases this with rfl|rfl|rfl <;> norm_num at * <;> omega
    obtain ⟨x,o,q,f⟩ := ih
    obtain ⟨k,u,w,g⟩ := small q B h
    refine ⟨x+3^n*k,?_,?_⟩
    · rw [pow_succ]
      have m := Nat.mul_le_mul_left (3^n) (by omega : k≤2)
      omega
    obtain ⟨r,hr⟩ := c
    obtain ⟨z,hz⟩ := (pow_dvd_pow (3:ℤ) (by omega : 1≤n))
    rw [pow_one] at hz
    rw [pow_succ,Int.natCast_add,Int.natCast_mul,Int.natCast_pow]
    norm_num
    refine ⟨w+2*r*x*k+r*3^n*k^2+D*((x:ℤ)^2*k+x*3^n*k^2+3^n*z*k^3),?_⟩
    rw [hz] at f ⊢
    rw [hr] at f ⊢
    have hA : A = 3*z*q-B*x-3*r*x^2-D*x^3 := by omega
    rw [hA]
    have hq : q=3*w-B*k := by omega
    rw [hq]
    ring

/-- The reduced signed expression after multiplying by 24 and dividing by 3^23. -/
private def code (A c t d : ℤ) : ℤ :=
  -31381059609*A*c + 31381059609*A*d^2 - 26010494010*A*d + 8*A -
  31381059609*c^2 - 31381059609*c*d^2 + 45887981733*c*d + 44977988554*c +
  26704910250*d^3 + 2670491025*d*t^2 - 1966863141*d - 11656626894*t^3 +
  1941529698*t^2 - 31884865677*t + 1376173398

private def low (A c t : ℤ) := 8*A + 10960*c - 1422*t^2 - 81645

private theorem lift_low (A : ℤ) : ∃ c t : ℕ, 18≤c ∧ c≤44 ∧ t<19683 ∧
    ¬(3:ℤ)∣(t:ℤ) ∧ (177147:ℤ) ∣ low A c t := by
  obtain ⟨k,o,f,z⟩ := hensel (8*A+10960*18-1422-81645) 10960 0 0
    (by decide) (by decide) (by decide) 3
  norm_num at z o
  obtain ⟨j,b,x,h⟩ := hensel f (-316) (-474) 0 (by decide) (by decide) (by decide) 8
  norm_num at h b
  refine ⟨18+k,1+3*j,by omega,by omega,by omega,by omega,x,?_⟩
  unfold low
  push_cast
  have y : 8*A=27*f-10960*k-10960*18+1422+81645 := by omega
  rw [y]
  linear_combination 27*h

private theorem lift_middle (A : ℤ) : ∃ c t : ℕ, 18≤c ∧ c≤44 ∧ t<177147 ∧
    (177147:ℤ) ∣ low A c t ∧ (1594323:ℤ) ∣ code A c t 0 := by
  obtain ⟨c,t,a,b,l,o,u,h⟩ := lift_low A
  have eq : (177147:ℤ) ∣ code A c t 0 := by
    refine ⟨u + (-177147*A*c - 177147*(c:ℤ)^2 + 253902*c -
      65802*(t:ℤ)^3 + 10960*(t:ℤ)^2 - 179991*t + 7769),?_⟩
    unfold code
    unfold low at h
    linear_combination h
  obtain ⟨q,e⟩ := eq
  obtain ⟨j,m,x,f⟩ := hensel q (-(t:ℤ)) 0 0 (by omega) (by decide) (by omega) 2
  norm_num at m f
  refine ⟨c,t+19683*j,a,b,by omega,?_,?_⟩
  · refine ⟨u-316*(t:ℤ)*j-3109914*(j:ℤ)^2,?_⟩
    unfold low at *
    push_cast
    linear_combination h
  refine ⟨x + (-55753285078568286*(j:ℤ)^3 - 8497681005726*(j:ℤ)^2*t +
    471791716614*(j:ℤ)^2 - 431726922*j*(t:ℤ)^2 + 47939005*j*t - 393640317*j),?_⟩
  unfold code at *
  push_cast
  linear_combination e + 177147*f

private theorem choose_code (A : ℤ) : ∃ c t s : ℕ, 18≤c ∧ c≤44 ∧ t<177147 ∧ s<59049 ∧
    (94143178827:ℤ) ∣ code A c t s := by
  obtain ⟨c,t,a,b,l,⟨u,h⟩,x,m⟩ := lift_middle A
  let z := 13*6561*u + (-5442*A + 4317*c + 1243*(t:ℤ)^2 + 38899)
  have r : -146830*A+259039*c+15075*(t:ℤ)^2-11103=9+27*z := by
    unfold low at h
    unfold z
    linear_combination 13*h
  obtain ⟨s,o,k,f⟩ := hensel x (1+3*z) (19683*(A-c)) 16750
    (by omega) (by omega) (by omega) 10
  norm_num at o f
  refine ⟨c,t,s,a,b,l,o,k,?_⟩
  unfold code at *
  linear_combination m + 1594323*f + 177147*s*r

/-- Reduction of 24 W^t modulo 3^46. -/
private def quad (t : ℤ) : ℤ :=
  -1969541804367222465762*t^4 + 2987305731013340727648*t^3 - 2427119528352384715362*t^2 +
    4061873139136190416044*t + 24

private theorem recurrence (n : ℕ) :
    (3:ℤ)^46 ∣ 24*6019146977161247562394^n-quad n := by
  induction n with
  | zero => exact ⟨0,by unfold quad; norm_num⟩
  | succ n ih =>
    obtain ⟨k,h⟩ := ih
    let t := (n:ℤ)
    refine ⟨6019146977161247562394*k + (-1337588217146943902754*t^4 + 2028789101078641260328*t^3 - 1648346064822134604822*t^2 +
    2758567316726641796280*t + 16),?_⟩
    unfold quad at *
    unfold t
    push_cast
    rw [pow_succ _ n]
    linear_combination 6019146977161247562394*h

private theorem poly (n : ℕ) :
    (3:ℤ)^46 ∣ 24*(2^118098)^n-quad n := by
  have base : (6019146977161247562394:ℤ) ≡ 2^118098 [ZMOD 3^46] := by
    change (6019146977161247562394:ℤ) % (3^46) = 2^118098 % (3^46)
    decide +kernel
  obtain ⟨k,h⟩ := (base.pow n).dvd
  obtain ⟨l,e⟩ := recurrence n
  refine ⟨24*k+l,?_⟩
  generalize ((2:ℤ)^118098)^n = V at h ⊢
  linear_combination 24*h+e

private theorem combine (A c t d : ℤ) :
    (3:ℤ)^46 ∣ (35 + 3^22*A)*quad (177147*c+16*d)
    - 18*quad (7*177147-4*t-8*d) - 24*quad (14*177147+3*t-8*d)
    - 128*quad (18*177147+7*d) + 24*135 - 94143178827*code A c t d := by
  refine ⟨-6867367640585024969315698178562*A*c^4 - 2481055445463042546789980544*A*c^3*d +
    58799138703535585542295584*A*c^3 - 336135134612005967490048*A*c^2*d^2 +
    15932297232071150547456*A*c^2*d - 269679947594709412818*A*c^2 - 20239921849432375296*A*c*d^3 +
    1439012547280723968*A*c*d^2 - 48715238322019008*A*c*d + 2547710306591695*A*c - 457019805007872*A*d^4
    + 43324095725568*A*d^3 - 2199991569579*A*d^2 + 230110388014*A*d - 7659329239205865144630*c^4 -
    2767176815352082560*c^3*d + 65579998899512160*c^3 - 374899058795520*c^2*d^2 + 17769648637440*c^2*d -
    300780097403*c^2 - 22574039040*c*d^3 + 1604962987*c*d^2 - 54333199*c*d + 2841518*c - 403200*d^4 +
    87192266562*d^3 + 43008*d^2*t^2 + 15237476352*d^2*t + 99985553461853696*d^2 + 3584*d*t^3 -
    19046841363*d*t^2 - 7085590766768640*d*t + 22973647562649373645455*d + 1456*t^4 + 158723882*t^3 +
    2361863167620234*t^2 + 854227147052877538535*t + 3151731478197826898722964334,?_⟩
  unfold quad code
  ring

private def W (n : ℕ) : ℤ := ((2:ℤ)^118098)^n

private theorem compressed (A : ℕ) :
    ∃ n₀ n₁ n₂ n₃ : ℕ, n₁≤n₂ ∧ n₂≤n₃ ∧ n₃≤n₀ ∧ n₀≤44*177147+16*59048 ∧
      (3:ℤ)^45 ∣ (35+3^22*(A:ℤ))*W n₀ - 18*W n₁ - 24*W n₂ - 128*W n₃ + 135 := by
  obtain ⟨c,t,d,lo,hi,z,v,j,e⟩ := choose_code A
  let n₀ := 177147*c+16*d
  let n₁ := 7*177147-4*t-8*d
  let n₂ := 14*177147+3*t-8*d
  let n₃ := 18*177147+7*d
  refine ⟨n₀,n₁,n₂,n₃,by unfold n₁ n₂; omega,by unfold n₂ n₃; omega,
    by unfold n₀ n₃; omega,by unfold n₀; omega,?_⟩
  obtain ⟨k,g⟩ := combine A c t d
  rw [show (177147:ℤ)*c+16*d=(n₀:ℤ) by unfold n₀; omega,
    show (7:ℤ)*177147-4*t-8*d=(n₁:ℤ) by unfold n₁; omega,
    show (14:ℤ)*177147+3*t-8*d=(n₂:ℤ) by unfold n₂; omega,
    show (18:ℤ)*177147+7*d=(n₃:ℤ) by unfold n₃; omega] at g
  have wc (i : ℕ) : (3:ℤ)^46 ∣ 24* W i - quad i := poly i
  obtain ⟨k₀,g₀⟩ := wc n₀
  obtain ⟨k₁,g₁⟩ := wc n₁
  obtain ⟨k₂,g₂⟩ := wc n₂
  obtain ⟨k₃,g₃⟩ := wc n₃
  let X := (35+3^22*(A:ℤ))*W n₀ - 18*W n₁ - 24*W n₂ - 128*W n₃ + 135
  have h : (3:ℤ)^46 ∣ 24*X := by
    refine ⟨j+k+(35+3^22*(A:ℤ))*k₀-18*k₁-24*k₂-128*k₃,?_⟩
    unfold X
    linear_combination g + 94143178827*e + (35+3^22*(A:ℤ))*g₀ - 18*g₁ - 24*g₂ - 128*g₃
  obtain ⟨r,q⟩ := h
  change (3:ℤ)^45 ∣ X
  refine ⟨3*X - 1107867264956562636991*r,?_⟩
  have s : 8*X = (3:ℤ)^45*r := by
    apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
    linear_combination q
  linear_combination -1107867264956562636991*s

private theorem period (a : ℕ) :
    ∃ z : ℕ, 2^(2*3^a) = 1+3^(a+1)*z ∧ z%3=1 := by
  induction a with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ a ih =>
    obtain ⟨z,h,o⟩ := ih
    refine ⟨z + 3*(3^a*z*z + 3^a*3^a*z*z*z),?_,by omega⟩
    rw [pow_succ,←mul_assoc,pow_mul,h,pow_succ,pow_succ]
    ring

private theorem advance {k a x u : ℕ} (eq : 2^k*x = 35+3^(a+1)*u) :
    ∃ v, 2^(k+2*3^a)*x = 35+3^(a+1)*v ∧ v%3=(u+2)%3 := by
  obtain ⟨z,g,o⟩ := period a
  refine ⟨u+2^k*x*z,?_,?_⟩
  · rw [pow_add,g,Nat.mul_add (3^(a+1)),←Nat.add_assoc,←eq]
    ring
  have h : (2^k*x)%3=2 := by rw [pow_succ',Nat.mul_assoc] at eq; omega
  rw [Nat.add_mod,Nat.mul_mod,h,o,mul_one]
  omega

private theorem initial (y : ℕ) (h : y%3≠0) (a : ℕ) :
    ∃ k u, 8 ≤ k ∧ k ≤ 7+2*3^a ∧ 2^k*y = 35+3^(a+1)*u := by
  induction a with
  | zero =>
    by_cases l : y%3=2
    · exact ⟨8,(256*y-35)/3,by decide,by decide,by omega⟩
    exact ⟨9,(512*y-35)/3,by decide,by decide,by omega⟩
  | succ a ih =>
    obtain ⟨k,u,p,l,h⟩ := ih
    have done {k u : ℕ} (g : 2^k*y=35+3^(a+1)*u) (b : u%3=0)
        (o : 8≤k) (n : k ≤ 7+2*3^(a+1)) :
        ∃ k u, 8≤k ∧ k≤7+2*3^(a+1) ∧ 2^k*y = 35+3^(a+1+1)*u := by
      obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero b
      exact ⟨k,m,o,n,by rw [pow_succ 3 (a+1),Nat.mul_assoc]; exact g⟩
    by_cases z : u%3=0
    · exact done h z p (by rw [pow_succ]; omega)
    obtain ⟨v,g,b⟩ := advance h
    by_cases z' : v%3=0
    · exact done g z' (by omega) (by rw [pow_succ]; omega)
    obtain ⟨w,j,c⟩ := advance g
    exact done j (by omega) (by omega) (by rw [pow_succ]; omega)

private theorem pull {x a : ℕ} (o : 0<x) (p : 0<a) (b : ℕ)
    (g : (3:ℤ)∣ 2^b*(2^a*(x:ℤ)-1)) :
    ∃ t : ℕ, 0<t ∧ (2:ℤ)^a*x-1=3*t := by
  have lift3 {u : ℤ} {k : ℕ} (f : (3:ℤ)∣2^k*u) : 3∣u := by
    induction k with
    | zero => simpa using f
    | succ k ih =>
      rw [pow_succ',mul_assoc] at f
      exact ih (by omega)
  obtain ⟨t,e⟩ := lift3 g
  have pos : 2 ≤ 2^a*x :=
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 1≤a from p)).trans
      (Nat.le_mul_of_pos_right _ o)
  have pp : (2:ℤ) ≤ 2^a*x := by exact_mod_cast pos
  exact ⟨t.toNat,by omega,by omega⟩

private theorem one {x a m k : ℕ} {t : ℤ} (o : 0<x) (p : 0<a)
    (g : (3:ℤ)^(m+1) ∣ 2^k*(2^a*(x:ℤ)-1)+3*t) :
    ∃ w : ℕ, 0<w ∧ 2^a*x=3*w+1 ∧ (3:ℤ)^m ∣ 2^k*(w:ℤ)+t := by
  have h := (pow_dvd_pow (3:ℤ) (show 1 ≤ m+1 by omega)).trans g
  rw [pow_one] at h
  obtain ⟨w,b,e⟩ := pull o p k ((dvd_add_left (dvd_mul_right (3:ℤ) t)).mp h)
  refine ⟨w,b,?_,?_⟩
  · have z : (2:ℤ)^a*x=3*w+1 := by omega
    exact_mod_cast z
  obtain ⟨q,u⟩ := g
  refine ⟨q,?_⟩
  rw [e,pow_succ' 3] at u
  apply mul_left_cancel₀ (by decide : (3:ℤ)≠0)
  linear_combination u

private theorem combined {y : ℕ} (t : y%3≠0) :
    ∃ a b c d : ℕ, 0<a ∧ 0<b ∧ 0<c ∧ a+b+c+d≤1053006999541 ∧
      (3:ℤ)^45 ∣ 2^(b+c+d)*(2^a*(y:ℤ)-1) + 3*(45-2^(c+d)-3*2^d) := by
  obtain ⟨r,A,l,h,e⟩ := initial y t 21
  obtain ⟨n₀,n₁,n₂,n₃,s,u,z,w,v⟩ := compressed A
  let N := 118098
  let a := r+N*n₀-(7+N*n₃)
  let b := 7+N*n₃-(3+N*n₂)
  let c := 3+N*n₂-(1+N*n₁)
  let d := 1+N*n₁
  have p : 0<a ∧ 0<b ∧ 0<c := by unfold a b c N; omega
  have eq : b+c+d+a=r+N*n₀ ∧ b+c+d=7+N*n₃ ∧ c+d=3+N*n₂ := by unfold a b c d N; omega
  refine ⟨a,b,c,d,p.1,p.2.1,p.2.2,by unfold N at *; omega,?_⟩
  have start : (2:ℤ)^r*y=35+3^22*(A:ℤ) := by exact_mod_cast e
  have f (m n : ℕ) : (2:ℤ)^(m+N*n)=2^m*W n := by
    unfold W N
    rw [pow_add,pow_mul]
  rw [mul_sub,mul_one,←mul_assoc,←pow_add,eq.1,eq.2.1,eq.2.2,
      f r,f 7,f 3,show (2:ℤ)^d=2^1*W n₁ from f _ _,mul_right_comm _ _ (y:ℤ),start]
  convert v using 1
  ring

private theorem halves (m n : ℕ) : shortcutStep^[m] (2^m*n)=n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',Nat.mul_assoc,Function.iterate_succ_apply,shortcutStep,
      ite_eq_left (by rw [Nat.even_iff]; omega),Nat.mul_div_cancel_left _ (by decide),ih]

private theorem back {x a y : ℕ} (o : 0<a) (e : 2^a*x=3*y+1) :
    shortcutStep^[a] y=x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero o.ne'
  rw [pow_succ',Nat.mul_assoc] at e
  rw [Function.iterate_succ_apply,shortcutStep,ite_eq_right (by rw [Nat.even_iff]; omega),
      ←e,Nat.mul_div_cancel_left _ (by decide),halves]

private theorem fromB {p : ℕ} (o : 0<p) :
    shortcutStep^[63] (B p)+5=3^42*p := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero o.ne'
  have g := shortcutIterate_add_mul_of_dvd (k:=63)
    (show 2^63 ∣ 2^63 by decide) (2^63-5) s
  have b : shortcutStep^[63] (2^63-5)=3^42-5 := by decide +kernel
  have c : shortcutSlope 63 (2^63-5)=3^42 := by decide +kernel
  rw [b,c] at g
  unfold B
  rw [show 2^63*s.succ-5 = 2^63-5+2^63*s by omega,g]
  omega

/-- A forward meeting of the negative-five ray with any ternary unit. -/
theorem cubic {y : ℕ} (f : y%3≠0) :
    ∃ p k : ℕ, 0<p ∧ k≤1053006999541 ∧ shortcutStep^[k+63] (B p)=y ∧
      3^45*p ≤ 2^k*y+135 := by
  obtain ⟨a,b,c,d,h,i,j,k,u⟩ := combined f
  obtain ⟨x,px,x₁,v⟩ := one (m:=44) (by omega) h u
  rw [show (2:ℤ)^(b+c+d)*x+(45-2^(c+d)-3*2^d) =
    2^(c+d)*(2^b*(x:ℤ)-1)+3*(15-2^d) by rw [add_assoc b,pow_add 2 b]; ring] at v
  obtain ⟨w,pw,x₂,z⟩ := one (m:=43) px i v
  rw [show (2:ℤ)^(c+d)*w+(15-2^d)=2^d*(2^c*(w:ℤ)-1)+3*5 by rw [pow_add]; ring] at z
  obtain ⟨m,pm,x₃,g⟩ := one (m:=42) pw j z
  have div : 3^42∣2^d*m+5 := by exact_mod_cast g
  obtain ⟨p,r⟩ := div
  have o : 0 < p := by omega
  have ep : shortcutStep^[63] (B p)=2^d*m := by have := fromB o;omega
  refine ⟨p,a+b+c+d,o,k,?_,?_⟩
  · rw [Function.iterate_add_apply,ep,Function.iterate_add_apply,halves,
      Function.iterate_add_apply,back j x₃,Function.iterate_add_apply,back i x₂,back h x₁]
  have b₁ := Nat.mul_le_mul_left (2^b) (by omega : 3*x≤2^a*y)
  rw [Nat.mul_left_comm _ 3,x₂,←Nat.mul_assoc,←pow_add,add_comm b] at b₁
  have b₂ := Nat.mul_le_mul_left (2^c) (by omega : 9*w≤2^(a+b)*y)
  rw [Nat.mul_left_comm _ 9,x₃,←Nat.mul_assoc,←pow_add,add_comm c] at b₂
  have b₃ := Nat.mul_le_mul_left (2^d) (by omega : 27*m≤2^(a+b+c)*y)
  rw [Nat.mul_left_comm _ 27,←Nat.mul_assoc (2^d),←pow_add,add_comm d] at b₃
  omega
#print axioms cubic

private theorem split2 (h : ℕ) (p : 0<h) :
    ∃ b u : ℕ, h = 2^b*u ∧ u%2=1 := by
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases o : h%2=0
    · obtain ⟨a,v,e,f⟩ := ih (h/2) (by omega) (by omega)
      exact ⟨a+1,v,by rw [pow_succ', Nat.mul_assoc,← e]; omega,f⟩
    exact ⟨0,h,by simp,by omega⟩

/-- The class-wide finite price with an explicit clock on the B arm. -/
theorem uniform {n F : ℕ} (pn : 0<n) (big : 1053006999541 ≤ F) :
    ∃ p, 0 < p ∧ Same n (B p) ∧ 3^45*p ≤ 2^F*(2*n)+135 := by
  obtain ⟨b,x,e,o⟩ := split2 n pn
  let y := (3*x+1)/2
  have ys : y%3=2 := by unfold y; omega
  have yn : y ≤ 2*n := by
    have m : 1 ≤ 2^b := Nat.two_pow_pos _
    have l := Nat.mul_le_mul_right x m
    unfold y
    omega
  obtain ⟨p,k,po,c,hit,price⟩ := cubic (show y%3≠0 by omega)
  refine ⟨p,po,⟨b+1,k+63,?_⟩,price.trans ?_⟩
  · rw [e,Function.iterate_succ_apply',halves,shortcutStep,
      ite_eq_right (by rw [Nat.even_iff]; omega), hit]
  exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.pow_le_pow_right
    (by decide : 0<2) (c.trans big)) yn) 135

/-- Backwards-compatible with the earlier 3^43 price, at the new exponent. -/
theorem buy {n x q F : ℕ} (meet : Same n x) (pos : 0<x)
    (large : 1053006999541 ≤ F) (cheap : 2^F*(2*x)+15 < 3^43*q) :
    Hit n q := by
  obtain ⟨p,o,⟨i,j,h⟩,l⟩ := uniform pos large
  obtain ⟨a,b,e⟩ := meet
  refine .inr ⟨p,o,by omega, i+a,b+j,?_⟩
  rw [Function.iterate_add_apply,e,←Function.iterate_add_apply,Nat.add_comm i b,
    Function.iterate_add_apply,h,Function.iterate_add_apply]

#print axioms uniform
#print axioms buy
end CollatzConjecture.PairedCubic
