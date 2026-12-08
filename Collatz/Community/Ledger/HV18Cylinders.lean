import Collatz.Community.Ledger.RestrictedMinimaPaths

/-! Positive legal paths with prescribed finite past and future, long returns, and cofinal forward tests in their own shells. -/

namespace CollatzConjecture.HV18TwistPaths

open RestrictedMinima RestrictedMinima.Letter

theorem path_append {V W : List Letter} {x y z : ℕ}
    (hV : Path V x y) (hW : Path W y z) : Path (V ++ W) x z := by
  induction hV with
  | nil => simpa using hW
  | cons hs _ ih => exact Path.cons hs (ih hW)

theorem path_A (h v : ℕ) : Path (List.replicate h A) (2 ^ h * v) (3 ^ h * v) := by
  induction h generalizing v with
  | zero => simpa using Path.nil v
  | succ h ih =>
    have hs : StepOK A (2 * (2 ^ h * v)) (3 * (2 ^ h * v)) := by
      simp only [StepOK]
      ring
    have ht := Path.cons hs (by simpa only [mul_left_comm] using ih (3 * v))
    simpa only [List.replicate_succ, pow_succ, mul_assoc, mul_left_comm] using ht

theorem path_B (h v : ℕ) (hv : 0 < v) :
    Path (List.replicate h B) (8 ^ h * v - 1) (9 ^ h * v - 1) := by
  induction h generalizing v with
  | zero => simpa using Path.nil (v - 1)
  | succ h ih =>
    have hp : 0 < 8 ^ h * v := mul_pos (by positivity) hv
    have hs : StepOK B (8 * (8 ^ h * v) - 1) (9 * (8 ^ h * v) - 1) := by
      simp only [StepOK]
      omega
    have ht := Path.cons hs (by simpa only [mul_left_comm] using ih (9 * v) (by omega))
    simpa only [List.replicate_succ, pow_succ, mul_assoc, mul_left_comm] using ht

theorem binaryCost_append (V W : List Letter) :
    binaryCost (V ++ W) = binaryCost V + binaryCost W := by
  induction V with
  | nil => simp [binaryCost]
  | cons l V ih => simp [binaryCost, ih, Nat.add_assoc]

theorem ternaryCost_append (V W : List Letter) :
    ternaryCost (V ++ W) = ternaryCost V + ternaryCost W := by
  induction V with
  | nil => simp [ternaryCost]
  | cons l V ih => simp [ternaryCost, ih, Nat.add_assoc]

theorem binaryCost_replicate (l : Letter) (n : ℕ) :
    binaryCost (List.replicate n l) = n * bcost l := by
  induction n with
  | zero => simp [binaryCost]
  | succ n ih => simp [List.replicate_succ, binaryCost, ih, Nat.succ_mul, Nat.add_comm]

theorem ternaryCost_replicate (l : Letter) (n : ℕ) :
    ternaryCost (List.replicate n l) = n * tcost l := by
  induction n with
  | zero => simp [ternaryCost]
  | succ n ih => simp [List.replicate_succ, ternaryCost, ih, Nat.succ_mul, Nat.add_comm]

end CollatzConjecture.HV18TwistPaths

namespace CollatzConjecture.HV18Lift

open RestrictedMinima RestrictedMinima.Letter

/-- A word of cost (D,t) transports increments of 2^D into increments of 3^t. -/
theorem path_translate {W : List Letter} {x y : ℕ}
    (p : Path W x y) (j : ℕ) :
    Path W (x + 2 ^ binaryCost W * j) (y + 3 ^ ternaryCost W * j) := by
  induction p generalizing j with
  | nil x => simpa [binaryCost,ternaryCost] using Path.nil (x+j)
  | @cons l W x v y hs _ ih =>
    have he : StepOK l (x + 2 ^ binaryCost (l::W) * j)
        (v + 2 ^ binaryCost W * (3^tcost l*j)) := by
      cases l with
      | A =>
        change 2*v=3*x at hs
        simp only [StepOK,binaryCost,bcost,tcost,pow_add]
        nlinarith only [hs]
      | B =>
        change 8*v=9*x+1 at hs
        simp only [StepOK,binaryCost,bcost,tcost,pow_add]
        nlinarith only [hs]
    refine Path.cons he ?_
    simpa only [ternaryCost, pow_add, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using
      ih (3 ^ tcost l * j)

theorem split_path (V : List Letter) {W : List Letter} {x y : ℕ}
    (p : Path (V++W) x y) : ∃ z, Path V x z ∧ Path W z y := by
  induction V generalizing x with
  | nil => exact ⟨x,Path.nil _,p⟩
  | cons l V ih =>
    cases p with
    | cons h st =>
      obtain ⟨z,p,q⟩ := ih st
      exact ⟨z,Path.cons h p,q⟩


/-- The positive endpoint of a finite word is at most three times its state per step. -/
theorem path_upper {W : List Letter} {x y : ℕ} (p : Path W x y) :
    y ≤ 3^W.length * x := by
  induction p with
  | nil => simp
  | @cons l W x v y hs _ ih =>
    have h : v ≤ 3*x := by
      cases l with
      | A => change 2*v=3*x at hs; omega
      | B => change 8*v=9*x+1 at hs; omega
    exact ih.trans (by simpa only [List.length_cons, pow_succ, Nat.mul_assoc] using
      Nat.mul_le_mul_left (3^W.length) h)

#print axioms path_upper
#print axioms path_translate
#print axioms split_path

end CollatzConjecture.HV18Lift

namespace CollatzConjecture.HV18SmallRep

private theorem ternary_period (i : ℕ) :
    ∃ z : ℕ, (64 : ℕ)^(3^i) = 1 + (9 * 3^i)*(1+3*z) := by
  induction i with
  | zero => exact ⟨2, by decide⟩
  | succ i ih =>
    obtain ⟨z,h⟩ := ih
    refine ⟨z + 3*3^i*(1+3*z)^2 + 9*(3^i)^2*(1+3*z)^3, ?_⟩
    rw [pow_succ (3:ℕ), pow_mul, h]
    ring

private theorem expansion (k q c : ℕ) (hk : 3 ∣ k) :
    ∃ e : ℕ, (1+k*(1+3*q))^c = 1+k*(c+3*e) := by
  obtain ⟨s,rfl⟩ := hk
  induction c with
  | zero => exact ⟨0,by simp⟩
  | succ c ih =>
    obtain ⟨e,he⟩ := ih
    refine ⟨e+q+s*(c+3*e)*(1+3*q),?_⟩
    rw [pow_succ,he]
    ring

private theorem digit (D Z : ℤ) (hz : ¬3∣Z) :
    ∃ c : ℕ, (3 : ℤ) ∣ D-(c:ℤ)*Z := by
  have hD : D%3=0 ∨ D%3=1 ∨ D%3=2 := by omega
  have hZ : Z%3=1 ∨ Z%3=2 := by omega
  rcases hD with h|h|h <;> rcases hZ with h'|h' <;>
    first | exact ⟨0,by push_cast; omega⟩ | exact ⟨1,by push_cast;omega⟩ |
      exact ⟨2,by push_cast;omega⟩

private theorem lift {g q v a P k z : ℕ} (hk : 3 ∣ k)
    (hper : g^P = 1+k*(1+3*z)) (hunit : ¬3∣q)
    (ha : g^a*v ≡ q [MOD k]) :
    ∃ a' : ℕ, a ≤ a' ∧ g^a'*v ≡ q [MOD k*3] := by
  obtain ⟨D,hD⟩ := (Nat.modEq_iff_dvd.mp ha)
  let Z : ℤ := (g:ℤ)^a*(v:ℤ)
  have hDZ : (q : ℤ)-Z = (k:ℤ)*D := by simpa [Z] using hD
  have hZ : ¬(3:ℤ) ∣ Z := by
    intro h
    have hkI : (3:ℤ) ∣ (k:ℤ) := by exact_mod_cast hk
    have hdiff : (3:ℤ) ∣ (q:ℤ)-Z := hDZ ▸ hkI.mul_right D
    have hq : (3:ℤ) ∣ (q:ℤ) := by simpa using dvd_add hdiff h
    exact hunit (by exact_mod_cast hq)
  obtain ⟨c,d,hd⟩ := digit D Z hZ
  obtain ⟨e,he⟩ := expansion k z c hk
  refine ⟨a+P*c,by omega, Nat.modEq_iff_dvd.mpr ?_⟩
  rw [pow_add,pow_mul,hper,he]
  push_cast
  refine ⟨d-(e:ℤ)*Z,?_⟩
  calc
    _ = ((q:ℤ)-Z) - (k:ℤ)*(((c:ℤ)+3*(e:ℤ))*Z) := by dsimp [Z]; ring
    _ = (k:ℤ)*((D-(c:ℤ)*Z)-3*(e:ℤ)*Z) := by rw [hDZ]; ring
    _ = _ := by rw [hd]; ring

theorem exists_even_change (v q N H : ℕ) (hv : v ≡ q [MOD 9]) (hq : ¬3∣q) :
    ∃ a : ℕ, H≤a ∧ 64^a*v ≡ q [MOD 9*3^N] := by
  induction N with
  | zero =>
    have ho : (64:ℕ)^H ≡ 1 [MOD 9] := by
      simpa using (show (64:ℕ) ≡ 1 [MOD 9] by decide).pow H
    exact ⟨H,le_rfl,by simpa using ((ho.mul_right v).trans (by simpa using hv))⟩
  | succ N ih =>
    obtain ⟨a,ha,hv'⟩ := ih
    obtain ⟨z,hz⟩ := ternary_period N
    obtain ⟨a',ha',he⟩ := lift (k:=9*3^N) (by exact ⟨3*3^N,by ring⟩) hz hq hv'
    exact ⟨a',ha.trans ha', by simpa only [pow_succ,Nat.mul_assoc] using he⟩

theorem exists_small_rep (q N H : ℕ) (hq : ¬3∣q) :
    ∃ m : ℕ, H ≤ m ∧ 8^m*(q%9) ≡ q [MOD 3^N] := by
  obtain ⟨a,ha,he⟩ := exists_even_change (q%9) q N H (by simp [Nat.ModEq]) hq
  refine ⟨2*a,by omega,?_⟩
  rw [pow_mul]
  exact he.of_dvd (dvd_mul_left _ _)

#print axioms exists_even_change
#print axioms exists_small_rep

end CollatzConjecture.HV18SmallRep

namespace CollatzConjecture.RestrictedMinima

/-- A genuine positive history ending at the center followed by the specified future. -/
def Bilateral (S U : List Letter) (n : ℕ) : Prop :=
  (∃ a, 0 < a ∧ Path S a n) ∧ ∃ b, Path U n b

end CollatzConjecture.RestrictedMinima

namespace CollatzConjecture.HV18Sandwich

open RestrictedMinima RestrictedMinima.Letter HV18Lift HV18TwistPaths

private theorem choose_lift (D t a b : ℕ) :
    ∃ v : ℕ, a < v ∧ b < v ∧
      v ≡ a+1 [MOD 2^D] ∧ v ≡ b+1 [MOD 3^t] := by
  have co : (2^D).Coprime (3^t) := ((show Nat.Coprime 2 3 by decide).pow_left D).pow_right t
  let z := Nat.chineseRemainder co (a+1) (b+1)
  let v := z.val+(a+b+1)*(2^D*3^t)
  have hr : a+b+1 ≤ (a+b+1)*(2^D*3^t) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨v, by dsimp [v];omega, by dsimp [v];omega, ?_, ?_⟩
  · have he : v = z.val+((a+b+1)*3^t)*2^D := by dsimp [v];ring
    rw [he,Nat.add_mul_modulus_modEq_iff]
    exact z.property.1
  · have he : v = z.val+((a+b+1)*2^D)*3^t := by dsimp [v];ring
    rw [he,Nat.add_mul_modulus_modEq_iff]
    exact z.property.2

private theorem periods (D t N : ℕ) :
    ∃ m : ℕ, N ≤ m ∧ 8^m ≡ 1 [MOD 3^t] ∧ 9^m ≡ 1 [MOD 2^D] := by
  let e := Nat.totient (3^t)
  let f := Nat.totient (2^D)
  have he : 0 < e := Nat.totient_pos.mpr (by positivity)
  have hf : 0 < f := Nat.totient_pos.mpr (by positivity)
  have h3 := Nat.ModEq.pow_totient ((show Nat.Coprime 8 3 by decide).pow_right t)
  have h2 := Nat.ModEq.pow_totient ((show Nat.Coprime 9 2 by decide).pow_right D)
  refine ⟨N*(e*f),Nat.le_mul_of_pos_right _ (Nat.mul_pos he hf), ?_, ?_⟩
  · rw [show N*(e*f) = e*(N*f) by ring,pow_mul]
    simpa only [one_pow] using h3.pow (N*f)
  · rw [show N*(e*f) = f*(N*e) by ring,pow_mul]
    simpa only [one_pow] using h2.pow (N*e)

private theorem lift_index {r q a v m : ℕ} (hr : 0 < r)
    (h : r^m ≡ 1 [MOD q]) (ha : a < v) (hv : v ≡ a+1 [MOD q]) :
    ∃ j, r^m*v-1 = a+q*j := by
  have hle : v ≤ r^m*v := Nat.le_mul_of_pos_left _ (pow_pos hr m)
  have hc : r^m*v ≡ a+1 [MOD q] := (by simpa using h.mul_right v : r^m*v ≡ v [MOD q]).trans hv
  have hsub : r^m*v-1 ≡ a [MOD q] := by
    apply Nat.ModEq.add_right_cancel' 1
    simpa only [Nat.sub_add_cancel (show 1 ≤ r^m*v by omega)] using hc
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (show a ≤ r^m*v-1 by omega)).mp hsub.symm
  exact ⟨j, by omega⟩

/-- Every realizable pair of history/future words contains both endpoints of
arbitrarily long actual B runs with bounded buffers U and S. -/
theorem exists_sandwich (S U : List Letter) {a b : ℕ} (ha : 0 < a)
    (p : Path (S++U) a b) :
    ∃ v C : ℕ, 0 < v ∧ 0 < C ∧ ∀ N : ℕ, ∃ m z y : ℕ,
      N ≤ m ∧ 0 < z ∧ 0 < y ∧ Bilateral S U z ∧ Bilateral S U y ∧
      Path (U ++ List.replicate m B ++ S) z y ∧
      8^m*v-1 ≤ 3^U.length*z ∧ z ≤ 8^m*v-1 ∧
      9^m*v-1 ≤ y ∧ y ≤ C*9^m := by
  let D := binaryCost (S++U)
  let t := ternaryCost (S++U)
  obtain ⟨v,ha',hb',hv2,hv3⟩ := choose_lift D t a b
  have hv : 0 < v := by omega
  refine ⟨v,3^S.length*v,hv,mul_pos (by positivity) hv,?_⟩
  intro N
  obtain ⟨m,hm,hm8,hm9⟩ := periods D t N
  obtain ⟨j,hj⟩ := lift_index (by decide : 0<8) hm8 hb' hv3
  obtain ⟨k,hk⟩ := lift_index (by decide : 0<9) hm9 ha' hv2
  have left := path_translate p j
  have right := path_translate p k
  change Path (S++U) (a+2^D*j) (b+3^t*j) at left
  change Path (S++U) (a+2^D*k) (b+3^t*k) at right
  rw [←hj] at left
  rw [←hk] at right
  obtain ⟨z,lS,lU⟩ := split_path S left
  obtain ⟨y,rS,rU⟩ := split_path S right
  have hlpos : 0 < a+2^D*j := by positivity
  have hz : 0 < z := hlpos.trans_le (path_le lS)
  have hrpos : 0 < 9^m*v-1 := by rw [hk]; positivity
  have hy : 0 < y := hrpos.trans_le (path_le rS)
  refine ⟨m,z,y,hm,hz,hy,⟨⟨_,hlpos,lS⟩,⟨_,lU⟩⟩,⟨⟨_,hrpos,rS⟩,⟨_,rU⟩⟩,
    path_append (path_append lU (path_B m v hv)) rS,path_upper lU,
    path_le lU,path_le rS,?_⟩
  calc
    y ≤ 3^S.length*(9^m*v-1) := path_upper rS
    _ ≤ 3^S.length*(9^m*v) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = _ := by ring

#print axioms exists_sandwich

end CollatzConjecture.HV18Sandwich

namespace CollatzConjecture.HV18Forward
open RestrictedMinima RestrictedMinima.Letter
open HV18Lift HV18TwistPaths

private theorem translate_mod9 (D x c : ℕ) :
    ∃ j, x + 2^D*j ≡ c [MOD 9] ∧ 10 ≤ x + 2^D*j := by
  let n : ℕ := 2^D
  have hc : Nat.Coprime n 9 := (by decide : Nat.Coprime 2 9).pow_left D
  obtain ⟨z, h1, h2⟩ := Nat.chineseRemainder hc x c
  let z' := z + n * (9 * (x + 10))
  have hn : 1 ≤ n := by change 0 < (2:ℕ)^D; positivity
  have hbig : x+10 ≤ z' := by dsimp [z']; nlinarith only [hn, Nat.mul_le_mul_right (9*(x+10)) hn]
  have h1' : z' ≡ x [MOD n] := Nat.add_modulus_mul_modEq_iff.mpr h1
  have h2' : z' ≡ c [MOD 9] := by
    dsimp [z']; rw [show n*(9*(x+10)) = 9*(n*(x+10)) by ring]
    exact Nat.add_modulus_mul_modEq_iff.mpr h2
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_exists_eq_add (by omega : x ≤ z')).mp h1'.symm
  exact ⟨j,by simpa only [n] using hj ▸ h2', by simpa only [n] using hj ▸ (show 10 ≤ z' by omega)⟩

/-- Every finite word has a realization with positive start. -/
theorem exists_positive_path (W : List Letter) : ∃ x y : ℕ, 0 < x ∧ Path W x y := by
  induction W with
  | nil => exact ⟨1, 1, by decide, Path.nil 1⟩
  | cons l W ih =>
    obtain ⟨x,y,_,p⟩ := ih
    cases l with
    | A =>
      obtain ⟨j,hj,hbig⟩ := translate_mod9 (binaryCost W) x 0
      let v := x + 2 ^ binaryCost W * j
      change v % 9 = 0 at hj
      change 10 ≤ v at hbig
      refine ⟨2*(v/3), _,by omega, Path.cons (l:=A) ?_ (path_translate p j)⟩
      change 2*v = 3*(2*(v/3))
      omega
    | B =>
      obtain ⟨j,hj,hbig⟩ := translate_mod9 (binaryCost W) x 8
      let v := x + 2 ^ binaryCost W * j
      change v % 9 = 8 at hj
      change 10 ≤ v at hbig
      refine ⟨8*(v/9)+7, _,by omega, Path.cons (l:=B) ?_ (path_translate p j)⟩
      change 8*v = 9*(8*(v/9)+7)+1
      omega

/-- Each prescribed finite past and finite forward word occurs at unbounded
positive centers with enough true forward precision for their dyadic shell. -/
theorem forward_qualified_every_cylinder (S U : List Letter) (H : ℕ) :
    ∃ x z m y : ℕ, 0 < x ∧ H ≤ z ∧ Path S x z ∧
      Path ((U++[B]) ++ List.replicate m A) z y ∧
      z < 2^(binaryCost ((U++[B]) ++ List.replicate m A)+1) := by
  let V := U++[B]
  let W := S++V
  let T := ternaryCost W
  obtain ⟨a,b,ha,p⟩ := exists_positive_path W
  have pb : Path ((S++U)++[B]) a b := by simpa [W,V,List.append_assoc] using p
  obtain ⟨w,_,hw⟩ := split_path (S++U) pb
  have hmod : b%9=8 := by
    cases hw with
    | cons hs hs' =>
      cases hs' with
      | nil =>
        change 8*b=9*w+1 at hs
        omega
  obtain ⟨i,hi,he⟩ := HV18SmallRep.exists_even_change 8 b T (b+3^V.length*H)
    (by simpa [Nat.ModEq] using hmod.symm) (by omega)
  let m := 6*i+3
  have hp : (2:ℕ)^m = 64^i*8 := by dsimp [m]; rw [pow_add,pow_mul]; norm_num
  have hbound : b + 3^V.length*H ≤ 2^m := by
    have hb := Nat.lt_two_pow_self (n := m)
    dsimp [m] at hb ⊢
    omega
  have he' : b ≡ 2^m [MOD 3^T] := by
    rw [hp]
    exact (he.of_dvd (dvd_mul_left _ _)).symm
  obtain ⟨j, hj⟩ := (Nat.modEq_iff_exists_eq_add (by omega : b ≤ 2^m)).mp he'
  have p' : Path W (a+2^(binaryCost W)*j) (2^m) := hj ▸ (path_translate p j)
  obtain ⟨z,pp,pf⟩ := split_path S p'
  have hz : H ≤ z := by
    by_contra! hn
    have hh := Nat.mul_lt_mul_of_pos_left hn (by positivity : 0 < 3^V.length)
    have hh' := path_upper pf
    omega
  refine ⟨_,z,m,3^m,by omega,hz,pp, path_append pf ?_,?_⟩
  · simpa using path_A m 1
  · have hl := path_le pf
    apply hl.trans_lt
    apply Nat.pow_lt_pow_right (by decide)
    rw [binaryCost_append, binaryCost_replicate]; simp [bcost]

/-- On arbitrarily high dyadic shells the full forward test can succeed for
actual centers of every nonempty finite past/future word cylinder. -/
theorem forward_shell_every_cylinder (S U : List Letter) (K₀ : ℕ) :
    ∃ K x z y : ℕ, ∃ R : List Letter, K₀ ≤ K ∧ 0 < x ∧
      2^K ≤ z ∧ z < 2^(K+1) ∧ Path S x z ∧ Path (U++R) z y ∧
      K ≤ binaryCost (U++R) := by
  obtain ⟨x,z,m,y,hx,hbig,pp,pf,he⟩ := forward_qualified_every_cylinder S U (2^K₀)
  have hz : z ≠ 0 := ne_of_gt (lt_of_lt_of_le (by positivity : 0 < 2^K₀) hbig)
  have hk := Nat.log_lt_of_lt_pow hz he
  exact ⟨Nat.log 2 z,x,z,y,[B] ++ List.replicate m A,Nat.le_log_of_pow_le (by decide) hbig,hx,
    Nat.pow_log_le_self 2 hz, Nat.lt_pow_succ_log_self (by decide) z, pp,
    by simpa only [List.append_assoc] using pf,
    by simpa only [List.append_assoc] using (show Nat.log 2 z ≤
      binaryCost ((U++[B])++List.replicate m A) by omega)⟩

#print axioms forward_shell_every_cylinder
#print axioms exists_positive_path
#print axioms forward_qualified_every_cylinder
end CollatzConjecture.HV18Forward

namespace CollatzConjecture.HV18Rectangle

open RestrictedMinima RestrictedMinima.Letter

/-- The affine constant depends on the word alone and cancels between
two actual paths. -/
theorem path_balance {W : List Letter} {x x' y y' : ℕ}
    (p : Path W x y) (p' : Path W x' y') :
    2^binaryCost W*y + 3^ternaryCost W*x' =
    2^binaryCost W*y' + 3^ternaryCost W*x := by
  induction p generalizing x' y' with
  | nil x => cases p'; simp [binaryCost,ternaryCost,Nat.add_comm]
  | @cons l W x z y hs p ih =>
    cases p' with
    | @cons _ _ _ z' _ hs' p' =>
      have h := ih p'
      cases l with
      | A =>
        change 2*z=3*x at hs
        change 2*z'=3*x' at hs'
        simp only [binaryCost,ternaryCost,bcost,tcost,pow_add]
        nlinarith only [congrArg (2*·) h, congrArg (3^ternaryCost W*·) hs,
          congrArg (3^ternaryCost W*·) hs']
      | B =>
        change 8*z=9*x+1 at hs
        change 8*z'=9*x'+1 at hs'
        simp only [binaryCost,ternaryCost,bcost,tcost,pow_add]
        nlinarith only [congrArg (8*·) h, congrArg (3^ternaryCost W*·) hs,
          congrArg (3^ternaryCost W*·) hs']

/-- All realizations of a fixed word share one binary input cylinder
and one ternary output cylinder. -/
theorem path_modEq {W : List Letter} {x x' y y' : ℕ}
    (p : Path W x y) (q : Path W x' y') :
    x ≡ x' [MOD 2^binaryCost W] ∧ y ≡ y' [MOD 3^ternaryCost W] := by
  let D := 2^binaryCost W
  let T := 3^ternaryCost W
  have co : Nat.Coprime D T :=
    ((by decide : Nat.Coprime 2 3).pow_left _).pow_right _
  have h : D*y+T*x'=D*y'+T*x := path_balance p q
  constructor
  · apply Nat.ModEq.cancel_left_of_coprime co
    have e := congrArg (fun n => n%D) h.symm
    simpa only [Nat.ModEq,Nat.add_mod,Nat.mul_mod_right,Nat.zero_add,Nat.mod_mod] using e
  · apply Nat.ModEq.cancel_left_of_coprime co.symm
    have e := congrArg (fun n => n%T) h
    simpa only [Nat.ModEq,Nat.add_mod,Nat.mul_mod_right,Nat.add_zero,Nat.mod_mod] using e

/-- An arbitrary admissible pair of anchor paths (even with unrelated
centers) traps the whole bilateral cylinder in its residue rectangle. -/
theorem bilateral_rectangle {S U : List Letter} {a b r s n i j : ℕ}
    (hs : Path S a s) (hu : Path U r b)
    (hi : i ≤ binaryCost U) (hj : j ≤ ternaryCost S) (hn : Bilateral S U n) :
    n ≡ r [MOD 2^i] ∧ n ≡ s [MOD 3^j] := by
  obtain ⟨⟨_,_,ps⟩,_,pu⟩ := hn
  exact ⟨(path_modEq pu hu).1.of_dvd (pow_dvd_pow _ hi),
    (path_modEq ps hs).2.of_dvd (pow_dvd_pow _ hj)⟩

/-- Above any positive witness the bilateral cylinder is exactly its pair
of full-precision congruence classes, in both directions. -/
theorem bilateral_iff_modEq {S U : List Letter} {r n : ℕ}
    (hr : Bilateral S U r) (hge : r ≤ n) :
    Bilateral S U n ↔ n ≡ r [MOD 2^binaryCost U] ∧ n ≡ r [MOD 3^ternaryCost S] := by
  obtain ⟨⟨a,ha,hs⟩,b,hu⟩ := hr
  constructor
  · exact bilateral_rectangle hs hu le_rfl le_rfl
  · rintro ⟨h2,h3⟩
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add hge).mp h2.symm
    obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add hge).mp h3.symm
    exact ⟨⟨_,by positivity,hj ▸ HV18Lift.path_translate hs j⟩,
      ⟨_,hk ▸ HV18Lift.path_translate hu k⟩⟩

#print axioms bilateral_iff_modEq
#print axioms bilateral_rectangle
end CollatzConjecture.HV18Rectangle
