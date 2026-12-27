import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.TriplingFullHorizonSparseOccupancy
import Mathlib

/-! At parents one more than a power of three, both full-horizon inverse
searches and both one-block banks reject. On the simultaneous dyadic and
ternary congruences below, liveness of the original row-zero source suffices
for genuine residual membership. -/
namespace CollatzConjecture.ResidualPowerSector
open Function TriplingPhysicalBitHorizonWords TriplingInverseWordFirstAddress TriplingOneFamilySparseRequests
open private center_excludes_paid_word word_of_iterate from
  Collatz.Community.Ledger.TriplingFullHorizonResidual

abbrev parentAt (q : ℕ) : ℕ := 1+3^q
abbrev exponentAt (s : ℕ) : ℕ := 51238+262144*s

private theorem exact_suffix {w : List Bool} {r : ℕ} (lt : r < odds w) :
    ∃ u v : List Bool, w = u++v ∧ u ≠ [] ∧ odds v=r := by
  induction w with
  | nil => simp [odds] at lt
  | cons b w ih =>
    by_cases gt : r<odds w
    · obtain ⟨u,v,eqn,_,o⟩ := ih gt
      exact ⟨b::u,v,by simp [eqn],by simp,o⟩
    · have eqn : odds w=r := by cases b <;> simp [odds] at lt <;> omega
      exact ⟨[b],w,rfl,by simp,eqn⟩

private theorem shift (b m k : ℕ) : b+m*k ≡ b [MOD m] := by simp [Nat.ModEq]

/-- A first inverse suffix with more than e odd steps is longer than a suffix
with exactly e. The latter lifts to a positive source at the center c. -/
theorem search_at_center {B X c e : ℕ} (cp : 0<c) (budget : c<196609) (cx : c≤ X)
    (scale : B≤ X) (center : X ≡ c [MOD 3^e])
    (separate : ∀ j≤ B.log2, ¬3^e≤2^j*c) :
    TriplingShortAncestorResidual.search B (B.log2+1) X=false := by
  cases flag : TriplingShortAncestorResidual.search B (B.log2+1) X with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨y,j,yp,paid,clock,orb⟩ := (TriplingShortAncestorResidual.search_iff ..).mp flag
    obtain ⟨w,len,route⟩ := word_of_iterate j y
    rw [orb] at route
    by_cases small : odds w ≤ e
    · exact center_excludes_paid_word cp budget cx center small yp (paid.trans scale) route
    · obtain ⟨u,v,eqn,nonempty,ov⟩ := exact_suffix (not_le.mp small)
      have pre : 0<u.length := List.length_pos_iff.mpr nonempty
      have len' : v.length ≤ B.log2 := by rw [eqn,List.length_append] at len; omega
      have addr := (address_iff_source w (cp.trans_le cx)).mpr ⟨y,yp,route⟩
      rw [eqn] at addr
      have tail := substring_address u v addr
      have atc : Address v c := by
        unfold Address at tail ⊢
        rw [ov] at tail ⊢
        exact (center.mul_left (2^v.length)).symm.trans tail
      obtain ⟨x,xp,z⟩ := positive_source v cp atc
      have aff := (route_iff v x c).mp z
      have term := Nat.le_mul_of_pos_right (3^e) xp
      rw [ov] at aff
      exact separate v.length len' (by omega)

private theorem dyadic_bound {B j : ℕ} (bp : 0<B) (h : j≤ B.log2) : 2^j≤ B :=
  (Nat.pow_le_pow_right (n:=2) (by decide) h).trans (Nat.log2_self_le bp.ne')

private theorem three_mod_eight (q : ℕ) : (3:ℕ)^q%8=1 ∨ (3:ℕ)^q%8=3 := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

/-- Neither arm has a paid pure predecessor in the entire binary horizon. -/
theorem lower_ancestor_false {q : ℕ} (hq : 2≤ q) :
    TriplingShortAncestorResidual.search (parentAt q) ((parentAt q).log2+1) (parentAt q)=false := by
  have qlo : 9≤(3:ℕ)^q := Nat.pow_le_pow_right (n:=3) (by decide) hq
  apply search_at_center (c:=1) (e:=q) (by decide) (by decide)
    (by dsimp [parentAt]; omega) (le_refl _) (by simp [parentAt,Nat.ModEq])
  intro j bound contra
  have high := dyadic_bound (by dsimp [parentAt]; omega : 0<parentAt q) bound
  have low : 3^q≤2^j := by simpa using contra
  have past : 3≤ j := by
    by_contra! lt
    have small := Nat.pow_le_pow_right (n:=2) (by decide) (by omega : j≤2)
    omega
  have dy := Nat.pow_dvd_pow 2 past
  have tr := three_mod_eight q
  change 8∣2^j at dy
  dsimp [parentAt] at high
  omega

theorem upper_ancestor_false {q : ℕ} (hq : 2≤ q) :
    TriplingShortAncestorResidual.search (parentAt q) ((parentAt q).log2+1) (9*parentAt q-1)=false := by
  have qlo : 9≤(3:ℕ)^q := Nat.pow_le_pow_right (n:=3) (by decide) hq
  have eqU : 9*parentAt q-1=8+3^(q+2)*1 := by dsimp [parentAt]; rw [pow_add]; omega
  apply search_at_center (c:=8) (e:=q+2) (by decide) (by decide) (by rw [eqU]; omega)
    (by dsimp [parentAt]; omega) (eqU ▸ shift 8 _ 1)
  intro j bound
  have high := dyadic_bound (by dsimp [parentAt]; omega : 0<parentAt q) bound
  dsimp [parentAt] at high
  rw [pow_add]
  omega

private theorem bank_center {B Z c e : ℕ} (large : B≤ Z) (congrZ : Z ≡ c [MOD 3^e])
    (wallet : ∀ y, 196609*y≤ B → (c+1)*(y+1)<Z)
    (thin : ∀ y, 196609*y≤ B → (y+1)*c+1<3^e) :
    TriplingExactWordDecision.bank B Z=false := by
  cases flag : TriplingExactWordDecision.bank B Z with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨d,h,u,y,up,yp,dy,ter,fee⟩ := (TriplingExactWordDecision.bank_iff large).mp flag
    have dh := (TriplingExactWordDecision.bounds large up yp dy ter fee).1
    have wh : 2^h ≤ y+1 := by rw [dy]; exact Nat.le_mul_of_pos_right _ up
    have wd := Nat.pow_le_pow_right (n:=2) (by decide) dh.le
    let a := min h e
    have left : 3^a ∣ 2^d*Z+1 := (pow_dvd_pow 3 (min_le_left h e)).trans ⟨u,ter.symm⟩
    have same := ((congrZ.of_dvd (pow_dvd_pow 3 (min_le_right h e))).mul_left (2^d)).add_right 1
    have atc : 3^a ∣ 2^d*c+1 := Nat.modEq_zero_iff_dvd.mp (same.symm.trans (Nat.modEq_zero_iff_dvd.mpr left))
    have cap := Nat.le_of_dvd (by positivity : 0<2^d*c+1) atc
    by_cases small : h≤ e
    · rw [show a=h from min_eq_left small] at cap
      have power : 0<(2:ℕ)^d := by positivity
      have unit : 3^h ≤ 2^d*(c+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
      have uy : u≤ y+1 := by rw [dy]; exact Nat.le_mul_of_pos_left _ (by positivity)
      have bad : 2^d*Z < 2^d*Z := calc
        _ < 2^d*Z+1 := by omega
        _ = 3^h*u := ter.symm
        _ ≤ (2^d*(c+1))*u := Nat.mul_le_mul_right _ unit
        _ ≤ (2^d*(c+1))*(y+1) := Nat.mul_le_mul_left _ uy
        _ = 2^d*((c+1)*(y+1)) := by ring
        _ < 2^d*Z := Nat.mul_lt_mul_of_pos_left (wallet y fee) power
      exact (Nat.lt_irrefl _) bad
    · rw [show a=e from min_eq_right (by omega)] at cap
      exact (not_lt_of_ge cap) ((Nat.add_le_add_right (Nat.mul_le_mul_right c (wd.trans wh)) 1).trans_lt (thin y fee))

/-- Both one-block banks reject, including all admissible even and odd clocks. -/
theorem lower_bank_false {q : ℕ} (hq : 2≤ q) :
    TriplingExactWordDecision.bank (parentAt q) (parentAt q)=false := by
  have lo : 9≤(3:ℕ)^q := Nat.pow_le_pow_right (n:=3) (by decide) hq
  apply bank_center (c:=1) (e:=q) (le_refl _)
  · simp [parentAt,Nat.ModEq]
  all_goals dsimp [parentAt]; intro y fee; omega

theorem upper_bank_false {q : ℕ} (hq : 2≤ q) :
    TriplingExactWordDecision.bank (parentAt q) (6*parentAt q-1)=false := by
  have lo : 9≤(3:ℕ)^q := Nat.pow_le_pow_right (n:=3) (by decide) hq
  apply bank_center (c:=5) (e:=q+1) (by dsimp [parentAt]; omega)
  · have fixed : 6*parentAt q-1=5+3^(q+1)*2 := by dsimp [parentAt]; rw [pow_succ]; omega
    exact fixed ▸ shift 5 _ 2
  · dsimp [parentAt]; intro y fee; omega
  · dsimp [parentAt]; rw [pow_succ]; intro y fee; omega

private theorem step_bound (x : ℕ) : x≤2*shortcutStep x := by
  rw [shortcutStep]
  split
  next e => rw [Nat.even_iff] at e; omega
  next => omega

private theorem source_tie {B : ℕ} (p : 0<B) :
    shortcutStep^[2] (4*B-1)=9*B-1 := by
  have step (x : ℕ) (pos : 0<x) : shortcutStep (2*x-1)=3*x-1 := by
    rw [shortcutStep, ite_eq_right (by rw [Nat.even_iff]; omega)]
    omega
  change shortcutStep (shortcutStep (4*B-1))=9*B-1
  rw [show 4*B=2*(2*B) by omega,step _ (by omega),show 3*(2*B)=2*(3*B) by omega,step _ (by omega)]
  omega

/-- On a live row-zero request the inclusive original forward clock cannot pay the upper arm. -/
theorem upper_forward_false {B : ℕ} (p : 0<B) (live : FullHorizonOccupancy.Live (4*B-1)) :
    ResistantTwoBlockNative.forwardCheck B (9*B-1)=false := by
  let n := 4*B-1
  have lower : 2^(B.log2+1) ≤ n := by
    rw [pow_succ]
    have e := Nat.log2_self_le p.ne'
    dsimp [n]; omega
  have lc := (Nat.le_log2 (by dsimp [n]; omega : n≠0)).mpr lower
  cases flag : ResistantTwoBlockNative.forwardCheck B (9*B-1) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨j,hj,_,pay⟩ := (by
      simpa only [ResistantTwoBlockNative.forwardCheck,List.any_eq_true,List.mem_range,decide_eq_true_eq]
        using flag : ∃ j< B.log2+2,0<shortcutStep^[j] (9*B-1) ∧ 196609*shortcutStep^[j] (9*B-1)≤ B)
    cases j with
    | zero => simp only [iterate_zero_apply] at pay; omega
    | succ j =>
      have alive := live.2 (j+2) (by change j+2≤ n.log2+1; omega)
      have peer : shortcutStep^[j+2] n=shortcutStep^[j] (9*B-1) := by
        rw [iterate_add_apply,source_tie p]
      change n≤ shortcutStep^[j+2] n at alive
      rw [peer] at alive
      rw [iterate_succ_apply'] at pay
      have drop := step_bound (shortcutStep^[j] (9*B-1))
      dsimp [n] at alive
      omega

private theorem compare_power (e r m : ℕ) (h : Nat.powMod 3 e m=r%m) :
    (3:ℕ)^e ≡ r [MOD m] := (Nat.powMod_def 3 e m).symm.trans h

theorem sector (s : ℕ) :
    (parentAt (exponentAt s))%2^20=367962 ∧ (parentAt (exponentAt s))%3^37=1 := by
  have root := compare_power 51238 367961 (2^20) (by decide +kernel)
  have per := compare_power 262144 1 (2^20) (by decide +kernel)
  have power : (3:ℕ)^(exponentAt s) ≡ 367961 [MOD 2^20] := by
    unfold exponentAt
    rw [pow_add,pow_mul]
    simpa only [one_pow,Nat.mul_one] using root.mul (per.pow s)
  refine ⟨(power.add_left 1 : (1+3^(exponentAt s))%2^20=(1+367961)%2^20),?_⟩
  have divides := Nat.pow_dvd_pow 3 (show 37≤ exponentAt s by unfold exponentAt; omega)
  have cong := (Nat.modEq_zero_iff_dvd.mpr divides).add_left 1
  exact cong

/-- All four inverse tests fail simultaneously at unbounded heights on the exact
two-arm congruence sector, without requiring an assumption about source liveness. -/
theorem cofinal_inverse_rejections (N : ℕ) : ∃ B>N,
    B%2^20=367962 ∧ B%3^37=1 ∧
    TriplingShortAncestorResidual.search B (B.log2+1) B=false ∧
    TriplingShortAncestorResidual.search B (B.log2+1) (9*B-1)=false ∧
    TriplingExactWordDecision.bank B B=false ∧ TriplingExactWordDecision.bank B (6*B-1)=false := by
  let q := exponentAt N
  have grow := Nat.lt_pow_self (n:=q) (by decide : 1<3)
  have high : 2≤ q := by dsimp [q,exponentAt]; omega
  obtain ⟨d,t⟩ := sector N
  refine ⟨parentAt q,?_,d,t,lower_ancestor_false high,upper_ancestor_false high,
    lower_bank_false high,upper_bank_false high⟩
  dsimp [q,exponentAt,parentAt] at grow ⊢
  omega

/-- On this family the original two ordinary forward tests decide the entire
residual. Both pure inverse branches and both one-block banks have been eliminated. -/
theorem residual_iff_forward {q : ℕ} (hq : 2≤ q) (phase : (parentAt q)%144=10) :
    TriplingFullHorizonResidual.Residual4 (parentAt q) ↔
      ResistantTwoBlockNative.forwardCheck (parentAt q) (parentAt q)=false ∨
      ResistantTwoBlockNative.forwardCheck (parentAt q) (9*parentAt q-1)=false := by
  let B := parentAt q
  let k := B/144
  have eqn : 10+144*k=B := by dsimp [k,B]; omega
  have upper : TriplingShortAncestorResidual.search B (B.log2+1) (9*B-1)=false := upper_ancestor_false hq
  have blo : TriplingExactWordDecision.bank B B=false := lower_bank_false hq
  have bhi : TriplingExactWordDecision.bank B (6*B-1)=false := upper_bank_false hq
  have short : TriplingShortAncestorResidual.shortAncestor B (9*B-1)=false := by
    cases flag : TriplingShortAncestorResidual.shortAncestor B (9*B-1) with
    | false => rfl
    | true =>
      exfalso
      have yes := (TriplingShortAncestorResidual.search_iff B (B.log2+1) (9*B-1)).mpr
        ((TriplingShortAncestorResidual.shortAncestor_iff ..).mp flag)
      exact Bool.noConfusion (upper.symm.trans yes)
  have old : TriplingShortAncestorResidual.search B (TriplingSymmetricResidual.clock B) (9*B-1)=false := by
    cases flag : TriplingShortAncestorResidual.search B (TriplingSymmetricResidual.clock B) (9*B-1) with
    | false => rfl
    | true =>
      exfalso
      obtain ⟨y,j,pos,pay,clk,hit⟩ := (TriplingShortAncestorResidual.search_iff ..).mp flag
      have long := (TriplingShortAncestorResidual.search_iff B (B.log2+1) (9*B-1)).mpr
        ⟨y,j,pos,pay,clk.trans (min_le_left _ _),hit⟩
      exact Bool.noConfusion (upper.symm.trans long)
  change TriplingFullHorizonResidual.test4 k = false ↔
    ResistantTwoBlockNative.forwardCheck B B=false ∨ ResistantTwoBlockNative.forwardCheck B (9*B-1)=false
  unfold TriplingFullHorizonResidual.test4 TriplingFullHorizonResidual.fullPair
    TriplingSymmetricResidual.test TriplingSymmetricResidual.pairSearch
    TriplingShortAncestorResidual.extended TriplingExactWordDecision.improved
  simp only [eqn,upper,short,old,bhi,blo,
    Bool.and_false,Bool.or_false]
  cases ResistantTwoBlockNative.forwardCheck B B <;>
    cases ResistantTwoBlockNative.forwardCheck B (9*B-1) <;> decide

theorem residual_of_live {q : ℕ} (hq : 2≤ q) (phase : (parentAt q)%144=10)
    (live : FullHorizonOccupancy.Live (4*parentAt q-1)) :
    TriplingFullHorizonResidual.Residual4 (parentAt q) :=
  (residual_iff_forward hq phase).mpr (Or.inr (upper_forward_false (B:=parentAt q) (by unfold parentAt; positivity) live))

private theorem sparse_row_zero {B : ℕ} (phase : B%144=10) (big : 154≤ B)
    (live : FullHorizonOccupancy.Live (4*B-1)) : TriplingMersenneSupport.S B := by
  apply sparse_iff.mpr
  let r : RequestRay := ⟨615,576,154,144⟩
  have mem : r ∈ TriplingMersenneSupport.paperRequests := List.mem_of_getElem?
    (show TriplingMersenneSupport.paperRequests[0]? = some r by rfl)
  let j := (B-154)/144
  have hit : 154+144*j=B := by dsimp [j]; omega
  refine ⟨r,mem,j,by decide,hit,phase,?_⟩
  have src : source r j=4*B-1 := by change 615+576*j=4*B-1; omega
  rw [src]
  have length : (4*B-1).size=(4*B-1).log2+1 := Nat.le_antisymm
    (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le live.1.ne'))
  rw [length]
  exact (FullHorizonOccupancy.live_iff_drops live.1).mp live

theorem genuine_if_live (s : ℕ)
    (live : FullHorizonOccupancy.Live (4*parentAt (exponentAt s)-1)) :
    TriplingMersenneSupport.S (parentAt (exponentAt s)) ∧
      TriplingFullHorizonResidual.Residual4 (parentAt (exponentAt s)) := by
  let B := parentAt (exponentAt s)
  obtain ⟨dy,ter⟩ := sector s
  have dyad : B ≡ 367962 [MOD 2^20] := dy
  have tern : B ≡ 1 [MOD 3^37] := ter
  have phase : B%144=10 := (Nat.modEq_and_modEq_iff_modEq_mul
      (a:=B) (b:=10) (by decide : Nat.Coprime 16 9)).mp
    ⟨(dyad.of_dvd (by decide)).trans (by decide), (tern.of_dvd (by decide)).trans (by decide)⟩
  have big : 154≤ B := calc
    154 ≤ 367962 := by decide
    _ = B%1048576 := dy.symm
    _ ≤ B := Nat.mod_le _ _
  exact ⟨sparse_row_zero phase big live,
    residual_of_live (q:=exponentAt s) (by dsimp [exponentAt]; omega) phase live⟩

#print axioms lower_ancestor_false
#print axioms upper_ancestor_false
#print axioms upper_bank_false
#print axioms cofinal_inverse_rejections
#print axioms residual_iff_forward
#print axioms genuine_if_live
end CollatzConjecture.ResidualPowerSector
