import Collatz.Community.Ledger.SteepRowPaper
import Collatz.Community.Ledger.ExpandingPeriodThreeMeetings
import Collatz.Community.Ledger.CrestResidual4Member

/-! Physical paper-request sources near the signed period-three orbit of −5. -/
namespace CollatzConjecture.PeriodThreeSparseSources
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport

private theorem lap {a x : ℕ} (e : x+5=8*a) :
    x  ≤  shortcutStep x ∧ x  ≤  shortcutStep^[2] x ∧ x  ≤  shortcutStep^[3] x ∧
    shortcutStep^[3] x + 5 = 9*a := by
  have p : ¬Even x := by rw [Nat.even_iff]; omega
  have p1 : ¬Even ((3*x+1)/2) := by rw [Nat.even_iff]; omega
  have p2 : Even ((3*((3*x+1)/2)+1)/2) := by rw [Nat.even_iff]; omega
  simp only [iterate_succ_apply,iterate_zero_apply,shortcutStep,ite_eq_right p,ite_eq_right p1,ite_eq_left p2]
  omega

private theorem orbit_prefix (h : ℕ) {x u : ℕ} (e : x+5=8^h*u) :
    (∀ i ≤ 3*h, x ≤ shortcutStep^[i] x) ∧ shortcutStep^[3*h] x+5=9^h*u := by
  induction h generalizing x u with
  | zero => simpa using e
  | succ h ih =>
    have e8 : x+5=8*(8^h*u) := by rw [e,pow_succ]; ring
    obtain ⟨l1,l2,l3,last⟩ := lap e8
    have next : shortcutStep^[3] x+5=8^h*(9*u) := by rw [last]; ring
    obtain ⟨pre,fin⟩ := ih next
    constructor
    · intro i hi
      rcases Nat.lt_or_ge i 3 with lo|ge
      · interval_cases i <;> first | exact l1 | exact l2 | exact le_rfl
      · obtain ⟨j,hj⟩ : ∃ j, i=j+3 := ⟨i-3,by omega⟩
        rw [hj,iterate_add_apply]
        exact l3.trans (pre j (by omega))
    · rw [show 3*(h+1)=3*h+3 by omega, iterate_add_apply, fin, pow_succ]
      ring

private theorem lowerScale (h x : ℕ) : x  ≤  2^h * shortcutStep^[h] x := by
  induction h generalizing x with
  | zero => simp
  | succ h ih =>
    have one : x ≤ 2*shortcutStep x := by
      unfold shortcutStep
      split
      · rename_i hx
        rw [Nat.even_iff] at hx
        omega
      · omega
    rw [pow_succ,iterate_succ_apply]
    have := Nat.mul_le_mul_left 2 (ih (shortcutStep x))
    nlinarith only [one,this]

private theorem reserve {m : ℕ} (hm : 96 ≤ m) : 32768*8^m ≤ 9^m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add,pow_add,←Nat.mul_assoc]
  exact Nat.mul_le_mul (by decide +kernel) (Nat.pow_le_pow_left (by decide) _)

private theorem noDrop {n x f : ℕ} (ok : ∀ i ≤ f, n ≤ shortcutStep^[i] x) :
    drops n f x=false := by
  induction f generalizing x with
  | zero =>
    have h : n ≤ x := ok 0 (by omega)
    simp [drops, show ¬(0<x ∧ x<n) by omega]
  | succ f ih =>
    have h : n ≤ x := ok 0 (by omega)
    have h0 : ¬(0<x ∧ x<n) := by omega
    simp only [drops,decide_eq_false h0,Bool.false_or]
    apply ih
    intro i hi
    simpa only [iterate_succ_apply] using ok (i+1) (by omega)

def ray : RequestRay := ⟨94203,82944,3014506,2654208⟩

theorem ray_mem : ray ∈ paperRequests :=
  SteepRowPaper.mem_paper_of_chunk (i:=1) (by decide +kernel) (by decide +kernel)

/-- Full binary-length survival, including the final permitted iterate. -/
theorem source_survives {m u n : ℕ} (hm : 96 ≤ m) (hu : u ≤ 10368)
    (eqn : n+5=2^(10+3*m)*u) : drops n n.size n=false := by
  let H := m+3
  have pow8 : 8^H=2^(3*H) := by rw [show (8:ℕ)=2^3 by decide,←pow_mul]
  have eq' : n+5=8^H*(2*u) := by
    rw [eqn, pow8, show 10+3*m=3*H+1 by dsimp [H]; omega, pow_succ]; ring
  obtain ⟨pre,fin⟩ := orbit_prefix H eq'
  have res := Nat.mul_le_mul_right (2*u) (reserve (m:=H) (by dsimp [H];omega))
  have cash : 32768*n  ≤  shortcutStep^[3*H] n := by
    rw [Nat.mul_assoc,←eq',←fin] at res
    omega
  have hz : n.size ≤ 3*H+15 := by
    apply Nat.size_le.mpr
    rw [pow_add]
    have hu' : 2*u  ≤  32768 := by omega
    have p := Nat.mul_le_mul_left (8^H) hu'
    rw [←eq',pow8] at p
    norm_num
    omega
  apply noDrop
  intro i hi
  by_cases early : i ≤ 3*H
  · exact pre i early
  · obtain ⟨d,hd⟩ : ∃ d, i=d+3*H := ⟨i-3*H,by omega⟩
    have cap : (2:ℕ)^d  ≤  32768 := Nat.pow_le_pow_right (by decide) (show d ≤ 15 by omega)
    rw [hd,iterate_add_apply]
    have low := lowerScale d (shortcutStep^[3*H] n)
    have up := Nat.mul_le_mul_right (shortcutStep^[d] (shortcutStep^[3*H] n)) cap
    omega

theorem physical_sparse {m u t : ℕ} (hm : 96 ≤ m) (hu : u ≤ 10368)
    (coords : 8^m*u=92+81*t) : S (2^(15+3*m)*u-150) := by
  have p : 2^(3*m)=8^m := by rw [show (8:ℕ)=2^3 by decide,←pow_mul]
  have mass (a : ℕ) : 2^(a+3*m)*u=2^a*(92+81*t) := by rw [pow_add,p,Nat.mul_assoc,coords]
  have par : 2^(15+3*m)*u-150=parent ray t := by
    rw [mass]; change 32768*(92+81*t)-150=3014506+2654208*t
    omega
  have src : source ray t+5=2^(10+3*m)*u := by
    rw [mass]; change 94203+82944*t+5=1024*(92+81*t)
    omega
  rw [par]
  apply sparse_of_request ray_mem (by decide)
  · change (3014506+2654208*t)%144=10
    omega
  · exact source_survives hm hu src

/-- Every lap count has a physical phase on ray 66 with a uniformly bounded cofactor. -/
theorem sparse_phase (m : ℕ) (hm : 96 ≤ m) :
    ∃ u, 0 < u ∧ u ≤ 10368 ∧ 3^(7+2*m)*u % 128 = 31 ∧ S (2^(15+3*m)*u-150) := by
  let z := Nat.chineseRemainder (by decide : Nat.Coprime 81 128) (92*71^m) (31*35*57^m)
  let u := z.val
  have small : u < 10368 := Nat.chineseRemainder_lt_mul (by decide : Nat.Coprime 81 128)
    (92*71^m) (31*35*57^m) (by decide) (by decide)
  have one81 := ((show 8*71 ≡ 1 [MOD 81] by decide).pow m).mul_left 92
  have one128 := (((show 9*57 ≡ 1 [MOD 128] by decide).pow m).mul
    (show 3^7*35 ≡ 1 [MOD 128] by decide)).mul_left 31
  have ha : 8^m*u ≡ 92 [MOD 81] := calc
    _ ≡ 8^m*(92*71^m) [MOD 81] := z.prop.1.mul_left _
    _ = 92*((8*71)^m) := by rw [mul_pow]; ring
    _ ≡ 92 [MOD 81] := by simpa using one81
  have hb : 3^(7+2*m)*u ≡ 31 [MOD 128] := calc
    _ ≡ 3^(7+2*m)*(31*35*57^m) [MOD 128] := z.prop.2.mul_left _
    _ = 31*((9*57)^m*(3^7*35)) := by
      rw [pow_add,pow_mul,mul_pow]; norm_num; ring
    _ ≡ 31 [MOD 128] := by simpa using one128
  have phase : 3^(7+2*m)*u % 128 = 31 := hb
  have up : 0 < u := by
    by_contra! h
    have q : u=0 := by omega
    simp [q] at phase
  have high : 92 ≤ 8^m*u := calc
    92 ≤ 8^3 := by decide
    _ ≤ 8^m := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 8^m*u := Nat.le_mul_of_pos_right _ up
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' high).mp ha.symm
  exact ⟨u,up,small.le,phase,physical_sparse (t:=t) hm small.le (by omega)⟩

/-- For every lap count from 96, an actual sparse parent meets its upper arm
at the stated clock using ordinary iterates alone. -/
theorem sparse_meeting (m : ℕ) (hm : 96 ≤ m) :
    ∃ u, 0 < u ∧ u ≤ 10368 ∧
      let B := 2^(15+3*m)*u-150
      S B ∧ shortcutStep^[22+3*m] B = shortcutStep^[22+3*m] (9*B-1) := by
  obtain ⟨u,up,cap,phase,sp⟩ := sparse_phase m hm
  exact ⟨u,up,cap,sp,ExpandingPeriodThreeMeetings.physical_meeting m u _ up rfl phase⟩

private def MissesCenter (r : ℕ × ℕ × Bool) : Prop :=
  r.1 ≤ 26 ∧ (r.2.1+150) % 2^r.1 ≠ 0

private instance (r : ℕ × ℕ × Bool) : Decidable (MissesCenter r) := by
  unfold MissesCenter
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem tables_miss :
    (∀ r ∈ CrestLadderFamily.table, MissesCenter r) ∧
    (∀ r ∈ CrestLadderFamilyDeep.table, MissesCenter r) := by decide +kernel

theorem off_crest {B : ℕ} (mass : 2^26 ∣ B+150) : ¬CrestLadderFamilyDeep.InFamAll B := by
  have impossible (r : ℕ × ℕ × Bool) (h : MissesCenter r) (a : ℕ)
      (eqn : B=r.2.1+9*2^r.1*a) : False := by
    obtain ⟨depth,bad⟩ := h
    have divides : 2^r.1 ∣ B+150 := (pow_dvd_pow 2 depth).trans mass
    have e : B+150=(r.2.1+150)+(9*a)*2^r.1 := by rw [eqn]; ring
    have zero := Nat.mod_eq_zero_of_dvd divides
    rw [e,Nat.add_mul_mod_self_right] at zero
    exact bad zero
  rintro (⟨r,hr,a,_,_,eqn,_⟩ | ⟨r,hr,a,_,_,eqn,_⟩)
  · exact impossible r (tables_miss.1 r hr) a eqn
  · exact impossible r (tables_miss.2 r hr) a eqn

/-- Every lap count from 96 is the first synchronous meeting of a true sparse
parent outside both published crest tables. -/
theorem first_off_crest (m : ℕ) (hm : 96 ≤ m) :
    ∃ B, S B ∧ ¬CrestLadderFamilyDeep.InFamAll B ∧
      shortcutStep^[22+3*m] B=shortcutStep^[22+3*m] (9*B-1) ∧
      ∀ i < 22+3*m, shortcutStep^[i] B≠shortcutStep^[i] (9*B-1) := by
  obtain ⟨u,up,_,phase,sp⟩ := sparse_phase m hm
  let B := 2^(15+3*m)*u-150
  have enough : 150 ≤ 2^(15+3*m)*u := calc
    150 ≤ 2^15 := by decide
    _ ≤ 2^(15+3*m) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ 2^(15+3*m)*u := Nat.le_mul_of_pos_right _ up
  have dv : 2^26 ∣ B+150 := by
    dsimp [B]
    rw [Nat.sub_add_cancel enough]
    exact (pow_dvd_pow 2 (by omega : 26 ≤ 15+3*m)).trans (dvd_mul_right _ _)
  exact ⟨B,sp,off_crest dv,ExpandingPeriodThreeMeetings.physical_meeting m u B up rfl phase,
    ExpandingPeriodThreeMeetings.physical_first m u B up rfl phase⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 5000000 in
/-- One true paper-sparse member at the exact Residual4 predicate, outside both
crest tables. The all-m theorem above asserts S membership; exact Residual4
membership is certified here for this particular input. -/
theorem actual_residual_example :
    let B := 3892313962
    S B ∧ TriplingFullHorizonResidual.Residual4 B ∧
    ¬CrestLadderFamilyDeep.InFamAll B ∧ shortcutStep^[34] B=shortcutStep^[34] (9*B-1) := by
  dsimp only
  let B : ℕ := 3892313962
  let r : RequestRay := ⟨548863,497664,70254442,63700992⟩
  have mem : r ∈ paperRequests :=
    SteepRowPaper.mem_paper_of_chunk (i:=218) (by decide +kernel) (by decide +kernel)
  have sp : S B := by
    have hB : parent r 60 = B := by decide
    unfold S
    rw [←hB]
    apply sparse_of_request mem (by decide)
    · decide
    · decide +kernel
  have cheap : ResistantTwoBlockNative.forwardCheck B B = false := by decide +kernel
  have bank : TriplingExactWordDecision.bank B B = false := by decide +kernel
  have backward : TriplingShortAncestorResidual.search B (B.log2+1) B=false := by
    rw [←TriplingResidual4Witness.prunedSearch_eq]
    decide +kernel
  have short : TriplingShortAncestorResidual.search B (TriplingSymmetricResidual.clock B) B=false := by
    simpa only [show TriplingSymmetricResidual.clock B=B.log2+1 by decide] using backward
  have resid : TriplingFullHorizonResidual.Residual4 B := by
    have index : 10+144*(B/144)=B := by decide
    dsimp only [TriplingFullHorizonResidual.Residual4,TriplingFullHorizonResidual.test4,
      TriplingFullHorizonResidual.fullPair,TriplingSymmetricResidual.test,
      TriplingSymmetricResidual.pairSearch,TriplingShortAncestorResidual.extended,
      TriplingExactWordDecision.improved]
    simp only [index,cheap,bank,short,backward,Bool.false_and,Bool.false_or]
  exact ⟨sp,resid,off_crest (B:=B) (by decide),
    ExpandingPeriodThreeMeetings.physical_meeting 4 29 B (by decide) (by decide) (by decide)⟩

/-- Necessary growth over the complete signed source laps and the following
eight parity bits, expressed without subtraction or logarithms. -/
theorem prefix_reserve {m u n : ℕ} (eqn : n+5=2^(10+3*m)*u) :
    9^(m+3)*n ≤ 256*8^(m+3)*shortcutStep^[17+3*m] n ∧
    (∀ i ≤ 3*(m+3), n ≤ shortcutStep^[i] n) := by
  let H := m+3
  have pow8 : 8^H=2^(3*H) := by rw [show (8:ℕ)=2^3 by decide,←pow_mul]
  have eq' : n+5=8^H*(2*u) := by
    rw [eqn,pow8,show 10+3*m=3*H+1 by dsimp [H];omega,pow_succ]; ring
  obtain ⟨pre,fin⟩ := orbit_prefix H eq'
  have big : 8^H ≤ 9^H := Nat.pow_le_pow_left (by decide) _
  have e : 9^H*(n+5)=8^H*(shortcutStep^[3*H] n+5) := by rw [eq',fin]; ring
  have low : 9^H*n ≤ 8^H*shortcutStep^[3*H] n := by
    nlinarith only [e,big]
  have loss := lowerScale 8 (shortcutStep^[3*H] n)
  rw [←iterate_add_apply,show 8+3*H=17+3*m by dsimp [H];omega] at loss
  norm_num at loss
  have w := low.trans (Nat.mul_le_mul_left (8^H) loss)
  exact ⟨by simpa only [Nat.mul_left_comm,Nat.mul_assoc] using w,pre⟩

/-- Every suffix itinerary whose multiplier spends at most the explicit
period-three reserve survives the whole source horizon, including eight
arbitrary final halvings. The allowed suffix slopes can be smaller than one. -/
theorem survives_with_reserve {m u n L : ℕ} (hm : 96 ≤ m)
    (eqn : n+5=2^(10+3*m)*u) (len : n.size ≤ 17+3*m+L+8)
    (paid : ∀ j ≤ L, 2^(j+16)*8^(m+3) ≤
      shortcutSlope j (shortcutStep^[17+3*m] n)*9^(m+3)) :
    drops n n.size n = false := by
  let H := m+3
  let d := 17+3*m
  let y := shortcutStep^[d] n
  obtain ⟨atD,pre⟩ := prefix_reserve eqn
  have cost : ∀ j ≤ L, 256*n ≤ shortcutStep^[j] y := by
    intro j hj
    have a := Nat.mul_le_mul_right n (paid j hj)
    have b := Nat.mul_le_mul_left (shortcutSlope j y) atD
    have c := Nat.mul_le_mul_left (256*8^H) (shortcutSlope_mul_le_shortcutIterate j y)
    have key : (2^j*256*8^H)*(256*n) ≤ (2^j*256*8^H)*shortcutStep^[j] y := by
      dsimp only [H,d,y] at *
      rw [pow_add] at a
      norm_num at a
      nlinarith only [a,b,c]
    exact Nat.le_of_mul_le_mul_left key (by positivity)
  have pred : ∀ i ≤ d, n ≤ shortcutStep^[i] n := by
    intro i hi
    by_cases early : i ≤ 3*H
    · exact pre i early
    · obtain ⟨j,hj⟩ : ∃ j,i=j+3*H := ⟨i-3*H,by omega⟩
      have j8 : j ≤ 8 := by dsimp [d,H] at *;omega
      have enough := reserve (m:=H) (by dsimp [H];omega)
      have pow8 : 8^H=2^(3*H) := by rw [show (8:ℕ)=2^3 by decide,←pow_mul]
      have eq' : n+5=8^H*(2*u) := by
        rw [eqn,pow8,show 10+3*m=3*H+1 by dsimp [H];omega,pow_succ];ring
      obtain ⟨_,fin⟩ := orbit_prefix H eq'
      have cash := Nat.mul_le_mul_right (2*u) enough
      rw [Nat.mul_assoc,←eq',←fin] at cash
      have hp : (2:ℕ)^j ≤ 256 := Nat.pow_le_pow_right (by decide) j8
      have low := lowerScale j (shortcutStep^[3*H] n)
      have g := Nat.mul_le_mul_right (shortcutStep^[j] (shortcutStep^[3*H] n)) hp
      rw [hj,iterate_add_apply]
      omega
  apply noDrop
  intro i hi
  by_cases first : i ≤ d
  · exact pred i first
  by_cases middle : i ≤ d+L
  · obtain ⟨j,hj⟩ : ∃ j,i=j+d := ⟨i-d,by omega⟩
    have q := cost j (by omega)
    rw [hj,iterate_add_apply]
    change n ≤ shortcutStep^[j] y
    omega
  · obtain ⟨e,he⟩ : ∃ e,i=e+(L+d) := ⟨i-(L+d),by omega⟩
    have e8 : e ≤ 8 := by dsimp [d] at *;omega
    have hp : (2:ℕ)^e ≤ 256 := Nat.pow_le_pow_right (by decide) e8
    have q := cost L le_rfl
    have low := lowerScale e (shortcutStep^[L] y)
    have g := Nat.mul_le_mul_right (shortcutStep^[e] (shortcutStep^[L] y)) hp
    rw [he,iterate_add_apply,iterate_add_apply]
    change n ≤ shortcutStep^[e] (shortcutStep^[L] y)
    omega

end CollatzConjecture.PeriodThreeSparseSources
