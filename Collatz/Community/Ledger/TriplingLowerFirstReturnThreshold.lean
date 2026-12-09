import Mathlib.Tactic
import Mathlib.NumberTheory.Multiplicity

namespace CollatzConjecture.LowerFirstVariableReturn

private theorem reverse_run_order {s r : ℕ} (hs : 0<s) (hd : 3^s ∣ 2^r+1) :
    Odd r ∧ 3^(s-1) ∣ r := by
  have div3 : 3 ∣ 2^r+1 := (show 3^1 ∣ 3^s from Nat.pow_dvd_pow 3 hs).trans hd
  have rem := Nat.mod_eq_zero_of_dvd div3
  have odd : Odd r := by
    rcases Nat.even_or_odd r with ⟨k,hk⟩|h
    · exfalso
      have eq : r=2*k := by omega
      have mod4 : (4^k : ℕ)%3=1 := by rw [Nat.pow_mod]; simp
      rw [eq,pow_mul] at rem
      change (4^k+1)%3=0 at rem
      omega
    · exact h
  have mult3 : multiplicity (3 : ℕ) 3=1 :=
    multiplicity_eq_of_emultiplicity_eq_some (Nat.Prime.emultiplicity_self (by decide : Nat.Prime 3))
  have lift := Nat.multiplicity_pow_add_pow (p:=3) (x:=2) (y:=1) (by decide) (by decide) (by decide) odd
  simp only [one_pow,show (2:ℕ)+1=3 by decide,mult3] at lift
  have fin : FiniteMultiplicity 3 (2^r+1 : ℕ) := Nat.finiteMultiplicity_iff.mpr ⟨by decide,by positivity⟩
  have lower := fin.le_multiplicity_of_pow_dvd hd
  exact ⟨odd,pow_dvd_of_le_multiplicity (by omega)⟩

private theorem reverse_run_fee_gap {l m : ℕ} (fee : 26*2^m*2^l ≤ 3^m) : l+9≤ m := by
  have squares (n : ℕ) : 4^n=2^n*2^n := by rw [show (4:ℕ)=2*2 by decide,mul_pow]
  have lm : l≤ m := by
    by_contra! h
    have lower := Nat.pow_le_pow_right (by decide : 0<2) h.le
    have upper := Nat.pow_le_pow_left (by decide : 3≤4) m
    rw [squares] at upper
    have pos : 0 < (2^m : ℕ) := by positivity
    nlinarith [Nat.mul_le_mul_left (2^m) lower]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le lm
  have cancel : 3^l*(26*2^j) ≤ 3^l*3^j := calc
    _ ≤ 4^l*(26*2^j) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 3≤4) l)
    _ = 26*2^m*2^l := by rw [hj,pow_add,squares];ring
    _ ≤ 3^m := fee
    _ = _ := by rw [hj,pow_add]
  have short := Nat.le_of_mul_le_mul_left cancel (by positivity)
  have nine : 9≤j := by
    by_contra! h
    interval_cases j <;> norm_num at short
  omega

private theorem reverse_run_growth (n : ℕ) : n+7<3^(n+3) := by
  induction n with
  | zero => decide
  | succ n ih => rw [show n+1+3=n+3+1 by omega,pow_succ];omega

private theorem reverse_run_compare {A D l m c : ℕ} (hA : 1<A) (hD : 4≤D)
    (shape : A ≡ 17 [MOD 3^D]) (legal : 3^m ∣ 2^l*(A-1)+1)
    (hc : 26≤c) (fee : c*2^m*2^l≤3^m) :
    Odd (l+4) ∧ 3^(D-1) ∣ l+4 ∧ D< m ∧ l+9≤ m ∧
    c*2^m≤A ∧ c*2^(3^(D-1)+5)≤A := by
  have gap := reverse_run_fee_gap ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)).trans fee)
  let s := min m D
  have small : 3^s ∣ 2^l*(A-1)+1 := (Nat.pow_dvd_pow 3 (min_le_left m D)).trans legal
  have at_s := shape.of_dvd (Nat.pow_dvd_pow 3 (min_le_right m D))
  have shifted := ((Nat.ModEq.sub_right (show 1≤A by omega) (show 1≤17 by decide) at_s).mul_left (2^l)).add_right 1
  have at17 := Nat.modEq_zero_iff_dvd.mp (shifted.symm.trans (Nat.modEq_zero_iff_dvd.mpr small))
  have replaced : 3^s ∣ 2^(l+4)+1 := by simpa only [pow_add,show (2:ℕ)^4=16 by decide] using at17
  have ss : 0<s := lt_min (by omega) (by omega)
  have ⟨odd,order⟩ := reverse_run_order ss replaced
  have ord_le := Nat.le_of_dvd (show 0<l+4 by omega) order
  have Dlt : D< m := by
    by_contra! hm
    have sm : s=m := min_eq_left hm
    obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le (show 4≤ m by omega)
    have gr := reverse_run_growth n
    rw [sm,show m-1=n+3 by omega] at ord_le
    omega
  have sD : s=D := min_eq_right Dlt.le
  rw [sD] at ord_le order
  have lower := Nat.le_of_dvd (show 0<2^l*(A-1)+1 by positivity) legal
  have upper : 2^l*(A-1)+1 ≤ 2^l*A := calc
    _ ≤ 2^l*(A-1)+2^l := Nat.add_le_add_left (Nat.succ_le_of_lt (by positivity : 0<(2^l:ℕ))) _
    _ = 2^l*A := by rw [← Nat.mul_succ,show (A-1).succ=A by omega]
  have cap : c*2^m ≤ A := Nat.le_of_mul_le_mul_left
    (show 2^l*(c*2^m) ≤ 2^l*A by rw [Nat.mul_comm (2^l)];exact fee.trans (lower.trans upper)) (by positivity)
  exact ⟨odd,order,Dlt,gap,cap,(Nat.mul_le_mul_left c
    (Nat.pow_le_pow_right (by decide : 0<2) (show 3^(D-1)+5≤ m by omega))).trans cap⟩

/-- A single reverse odd run giving the interval price must use this ternary order. -/
theorem reverse_run_necessary {A D l m : ℕ} (hA : 1<A) (hD : 4≤D)
    (shape : A ≡ 17 [MOD 3^D]) (legal : 3^m ∣ 2^l*(A-1)+1)
    (fee : 38*2^m*2^l≤3^m) :
    Odd (l+4) ∧ 3^(D-1) ∣ l+4 ∧ D< m ∧ l+9≤ m ∧
    38*2^m≤A ∧ 38*2^(3^(D-1)+5)≤A := reverse_run_compare hA hD shape legal (by decide) fee

private theorem reverse_run_dilate {A c l m u : ℕ}
    (eqn : 3^m*u=2^l*(A-1)+1) (hu : 0<u)
    (budget : 1026*(2^m*u)≤32*A+995) (coef : c*(32*A+995)≤1026*(A-1)) :
    c*2^m*2^l≤3^m ∧ c*2^m≤A := by
  have own : c*(2^m*u) ≤ A-1 := Nat.le_of_mul_le_mul_left (c:=1026) (by
    calc
      1026*(c*(2^m*u)) = c*(1026*(2^m*u)) := by ring
      _ ≤ c*(32*A+995) := Nat.mul_le_mul_left c budget
      _ ≤ _ := coef) (by decide)
  have stride : u*(c*2^m*2^l) ≤ u*3^m := calc
    _ = 2^l*(c*(2^m*u)) := by ring
    _ ≤ 2^l*(A-1) := Nat.mul_le_mul_left _ own
    _ ≤ 3^m*u := by omega
    _ = _ := Nat.mul_comm _ _
  refine ⟨Nat.le_of_mul_le_mul_left stride hu, ?_⟩
  calc
    c*2^m ≤ c*2^m*u := Nat.le_mul_of_pos_right _ hu
    _ = c*(2^m*u) := by ring
    _ ≤ A-1 := own
    _ ≤ A := Nat.sub_le _ _

/-- The order obstruction also follows from the actual price at the physical row. -/
theorem reverse_run_pointwise {A B D l m u : ℕ} (hD : 4≤D)
    (shape : A ≡ 17 [MOD 3^D]) (physical : 27*B+31=32*A)
    (run : 2^l*(A-1)+1=3^m*u) (paid : 38*(2^m*u-1)<B) :
    Odd (l+4) ∧ 3^(D-1) ∣ l+4 ∧ D < m ∧ l+9 ≤ m ∧
    32*2^m≤A ∧ 32*2^(3^(D-1)+5)≤A := by
  have hpow := Nat.pow_le_pow_right (by decide : 0<3) hD
  have minA := Nat.mod_le A (3^D)
  rw [show A%3^D=17%3^D from shape,Nat.mod_eq_of_lt (show 17<3^D by omega)] at minA
  have hu : 0<u := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,mul_zero] at run
    omega
  have budget : 1026*(2^m*u)≤32*A+995 := by omega
  have ⟨fee8,cap8⟩ := reverse_run_dilate run.symm hu budget (c:=8) (by omega)
  have m6 : 6 ≤ m := by
    by_contra! h
    have o : 0<(2^l:ℕ) := by positivity
    interval_cases m <;> norm_num at fee8 <;> omega
  have low : 512≤A := (show 8*2^6≤8*2^m from Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide : 0<2) m6)).trans cap8
  have ⟨fee26,_⟩ := reverse_run_dilate run.symm hu budget (c:=26) (by omega)
  have legal : 3^m ∣ 2^l*(A-1)+1 := ⟨u,run⟩
  have ⟨odd,div,Dm,gap,_,big⟩ := reverse_run_compare (by omega : 1<A) hD shape legal (le_refl 26) fee26
  have p9 : 2^9 ≤ 2^m := Nat.pow_le_pow_right (by decide) (show 9 ≤ m by omega)
  have more : 2^m ≤ 2^m*u := Nat.le_mul_of_pos_right _ hu
  have cap : 32*2^m ≤ A := by omega
  have length := Nat.le_of_dvd (show 0<l+4 by omega) div
  exact ⟨odd,div,Dm,gap,cap,(Nat.mul_le_mul_left 32
    (Nat.pow_le_pow_right (by decide : 0<2) (show 3^(D-1)+5 ≤ m by omega))).trans cap⟩

private theorem normalized_slope {a b c d e A t v y x : ℕ}
    (hb : 0<b) (hc : d≤c) (hd : 0<d) (he : 0<e)
    (phys : A=d*v) (crest : c*v=y+1) (run : e*t=b*y+1) (src : x+1=a*t)
    (small : 17*(x+1)<A-1) :
    17*(a*b*c)<d*e := by
  have defA : 0<A := by omega
  have slack : d*(b-1)≤b*c :=
    (Nat.mul_le_mul_left d (Nat.sub_le b 1)).trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left b hc)
  have num : a*b*c*A+(a*d) = d*e*(x+1)+a*d*b := by
    rw [phys,src]
    calc
      _ = a*d*(b*(c*v)+1) := by ring
      _ = a*d*((b*y+1)+b) := by rw [crest];ring
      _ = _ := by rw [←run];ring
  have upper : (a*b*c)*(A-1)≤(d*e)*(x+1) := by
    have eq1 := congrArg (fun n:ℕ => a*b*c*n) (Nat.sub_add_cancel defA)
    have eq2 := congrArg (fun n:ℕ => a*d*n) (Nat.sub_add_cancel hb)
    have mul := Nat.mul_le_mul_left a slack
    nlinarith only [eq1,eq2,num,mul]
  by_contra! nope
  have cmp₁ := Nat.mul_le_mul_right (A-1) nope
  have cmp₂ := Nat.mul_lt_mul_of_pos_left small (Nat.mul_pos hd he)
  have cmp₃ := Nat.mul_le_mul_left 17 upper
  nlinarith only [cmp₁,cmp₂,cmp₃]

private theorem clock_gt {j m l : ℕ}
    (small : 17*(2^m*2^l*3^j)<2^j*3^m) : j < m := by
  by_contra! lo
  obtain ⟨k,hk⟩:=Nat.exists_eq_add_of_le lo
  rw [hk,pow_add 2 m k,pow_add 3 m k] at small
  have h : 2^k≤3^k := Nat.pow_le_pow_left (by decide) _
  have p : 0<(2:ℕ)^l := by positivity
  have bound : 2^m*2^k*3^m≤2^m*2^l*(3^m*3^k) := by
    calc
      _ ≤ 2^m*3^k*3^m := by gcongr
      _ = 2^m*1*(3^m*3^k) := by ring
      _ ≤ _ := by gcongr; exact p
  omega

private theorem mod_bound {D j m l A v y t : ℕ}
    (hA : 17≤A) (phys : A=2^j*v) (crest : 3^j*v=y+1) (run : 3^m*t=2^l*y+1)
    (agree : 3^D ∣ A-17) (small : 17*(2^m*2^l*3^j)<2^j*3^m) :
    3^D ≤ 17*2^l := by
  let E := (17*3^j-2^j)*2^l + 2^j
  have hj : 2^j≤3^j := Nat.pow_le_pow_left (by decide) j
  have temp : 2^j≤17*3^j := by omega
  have base := Nat.sub_add_cancel temp
  have Epos : 0<E := by dsimp [E];positivity
  have Eb : E ≤ 17*3^j*2^l := by
    have hp : 1≤(2:ℕ)^l := (show 0<(2:ℕ)^l by positivity)
    dsimp [E]; nlinarith only [congrArg (fun n:ℕ => n*2^l) base, Nat.mul_le_mul_left (2^j) hp]
  let F := 2^j*(3^m*t)
  have split : E + 2^l*3^j*(A-17)=F := by
    have hi := Nat.sub_add_cancel hA
    have aff : 3^j*A = 2^j*(y+1) := by rw [phys,←crest];ring
    dsimp [E,F];rw [run]
    nlinarith only [congrArg (fun n:ℕ => n*2^l) base,
      congrArg (fun n:ℕ => n*2^l*3^j) hi,congrArg (fun n:ℕ => n*2^l) aff]
  have fd : 3^m ∣ F := ⟨2^j*t,by dsimp [F];ring⟩
  obtain ⟨u,hu⟩:=agree
  have subd : 3^(D+j) ∣ 2^l*3^j*(A-17) := by
    refine ⟨2^l*u,?_⟩; rw [hu,pow_add];ring
  have cut (r : ℕ) (h₁ : r ≤ m) (h₂ : r≤D+j) : 3^r ∣ E := by
    have both := (Nat.pow_dvd_pow 3 h₁).trans fd
    rw [←split] at both
    exact (Nat.dvd_add_iff_left ((Nat.pow_dvd_pow 3 h₂).trans subd)).mpr both
  have jm := clock_gt small
  have pe : 17*3^j*2^l < 3^m := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^j)
    calc
      _ ≤ 2^m*(17*3^j*2^l) := by gcongr
      _ = 17*(2^m*2^l*3^j) := by ring
      _ < _ := small
  have depth : D+j < m := by
    by_contra! low
    have z := Nat.le_of_dvd Epos (cut m le_rfl low)
    omega
  have val := (Nat.le_of_dvd Epos (cut (D+j) depth.le le_rfl)).trans Eb
  rw [pow_add] at val
  apply Nat.le_of_mul_le_mul_right (c:=3^j)
  · simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using val
  · positivity

private theorem cube_bound {j l m A x t : ℕ} (tpos : 0<t) (src : x+1=2^m*t)
    (small : 17*(2^m*2^l*3^j)<2^j*3^m) (paid : x+1<A) :
    (2^l)^3 < A^2 := by
  have hc : 2^j≤3^j := Nat.pow_le_pow_left (by decide) j
  have slope : 2^m*2^l < 3^m := by
    apply Nat.lt_of_mul_lt_mul_right (a:=3^j)
    calc
      (2^m*2^l)*3^j ≤ 17*(2^m*2^l*3^j) := by omega
      _ < _ := small
      _ ≤ 3^m*3^j := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right (3^m) hc
  have cube : (2^m)^3*(2^l)^3 < (3^m)^3 := by
    rw [←mul_pow];exact Nat.pow_lt_pow_left slope (by decide)
  have bound : (3^m)^3 ≤ (2^m)^3*(2^m)^2 := by
    rw [←pow_add,←pow_mul,←pow_mul, Nat.mul_comm m 3,Nat.mul_comm m (3+2),pow_mul,pow_mul]
    exact Nat.pow_le_pow_left (by decide) m
  have red := Nat.lt_of_mul_lt_mul_left (cube.trans_le bound)
  have money : 2^m < A := (show 2^m≤x+1 by rw [src];simpa using Nat.mul_le_mul_left (2^m) tpos).trans_lt paid
  exact red.trans (Nat.pow_lt_pow_left money (by decide))

/-- Necessary trit and size bounds for an original-price reverse run,
including any ordinary all-odd prefix of the original upper arm. -/
theorem native_reverse_necessary {D j l m A B v y x t : ℕ}
    (large : 100≤A) (parent : 27*B+31=32*A) (physical : A=2^j*v)
    (crest : 3^j*v=y+1) (reverse : 3^m*t=2^l*y+1) (source : x+1=2^m*t)
    (paid : 38*x<B) (near : 3^D ∣ A-17) :
    3^D≤17*2^l ∧ 3^(3*D)<17^3*A^2 := by
  have cost : 17*(x+1)<A-1 := by omega
  have ht : 0<t := by by_contra! z; rw [Nat.eq_zero_of_le_zero z,Nat.mul_zero] at reverse;omega
  have small := normalized_slope (by positivity) (Nat.pow_le_pow_left (by decide) j)
    (by positivity) (by positivity) physical crest reverse source cost
  have lower := mod_bound (by omega) physical crest reverse near small
  have upper := cube_bound (A:=A) ht source small (by omega)
  refine ⟨lower,?_⟩
  rw [Nat.mul_comm 3 D,pow_mul]
  calc
    (3^D)^3 ≤ (17*2^l)^3 := Nat.pow_le_pow_left lower 3
    _ = 17^3*(2^l)^3 := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_left upper (by decide)

/-- With D=2h+10 there are physical parents for which both local depths grow
and the real height is too small for the single-run price threshold. -/
private theorem compact_parents (h : ℕ) (hh : 7 ≤ h) :
    let D := 2*h+10
    ∃ k : ℕ, let A := 17+243*k
      100 ≤ A ∧ 2^h ∣ A ∧ A ≡ 17 [MOD 3^D] ∧ 17^3*A^2 ≤ 3^(3*D) := by
  let D := 2*h+10
  change ∃ k : ℕ, let A := 17+243*k
    100≤A ∧ 2^h∣A ∧ A ≡ 17 [MOD 3^D] ∧ 17^3*A^2≤3^(3*D)
  have cop : (2^h).Coprime (3^D) := Nat.Coprime.pow _ _ (by decide)
  let x := Nat.chineseRemainder cop 0 17
  let A : ℕ := x.val
  have dy : 2^h ∣ A := Nat.modEq_zero_iff_dvd.mp x.property.1
  have tr : A ≡ 17 [MOD 3^D] := x.property.2
  have size : A < 2^h*3^D := Nat.chineseRemainder_lt_mul cop 0 17 (by positivity) (by positivity)
  have hd : 5 ≤ D := by dsimp [D];omega
  have mod5 := tr.of_dvd (Nat.pow_dvd_pow 3 hd)
  change A%243=17%243 at mod5
  have pos : 0<A := by omega
  have hundred := (Nat.pow_le_pow_right (n:=2) (by decide) hh).trans (Nat.le_of_dvd pos dy)
  let k := A/243
  have eq : 17+243*k=A := by dsimp [k];omega
  refine ⟨k,?_⟩
  dsimp only
  rw [eq]
  refine ⟨by omega,dy,tr,?_⟩
  have fac : 17^3*(2^h)^2 ≤ 3^D := by
    calc
      17^3*(2^h)^2 ≤ 3^10*(3^h)^2 :=
        Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by decide : 2≤3) h) 2)
      _ = 3^D := by dsimp [D];rw [pow_add,Nat.mul_comm 2 h,pow_mul];ring
  calc
    17^3*A^2 ≤ 17^3*(2^h*3^D)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size.le 2)
    _ = (17^3*(2^h)^2)*(3^D)^2 := by ring
    _ ≤ (3^D)*(3^D)^2 := Nat.mul_le_mul_right _ fac
    _ = 3^(3*D) := by rw [Nat.mul_comm 3 D,pow_mul];ring

/-- At arbitrarily large binary depths there are physical row members for
which no paid single reverse odd run reaches any of the initial odd-prefix sites. -/
theorem compact_parents_no_native_run (h : ℕ) (hh : 7 ≤ h) :
    ∃ k : ℕ, let A := 17+243*k
      let B := 19+288*k
      100 ≤ A ∧ 2^h ∣ A ∧ A ≡ 17 [MOD 3^(2*h+10)] ∧
      ∀ j l m v y x t : ℕ, A=2^j*v → 3^j*v=y+1 → 3^m*t=2^l*y+1 →
        x+1=2^m*t → B≤38*x := by
  obtain ⟨k,large,dy,near,bound⟩ := compact_parents h hh
  refine ⟨k,large,dy,near,?_⟩
  intro j l m v y x t phys crest run source
  by_contra! cheap
  have parent : 27*(19+288*k)+31=32*(17+243*k) := by ring
  have dvd : 3^(2*h+10) ∣ (17+243*k)-17 :=
    (Nat.modEq_iff_dvd' (by omega : 17≤17+243*k)).mp near.symm
  have ob := native_reverse_necessary large parent phys crest run source cheap dvd
  exact (Nat.not_lt_of_ge bound) ob.2

#print axioms reverse_run_pointwise
#print axioms native_reverse_necessary
#print axioms compact_parents_no_native_run
end CollatzConjecture.LowerFirstVariableReturn
