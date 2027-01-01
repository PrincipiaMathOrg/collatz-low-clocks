import Collatz.Community.Ledger.PairedBoundary
import Collatz.Community.Ledger.RedirectedPivotSelection
import Collatz.Community.Ledger.TriplingPaperPackedTable

/-! A one-step inverse excludes every high lift of the long-prefix example.
The exclusion holds in every choice of prescribed witnesses. -/

namespace CollatzConjecture.BoundaryIncidence
open TriplingPaperOccupancyCensus
open Function TriplingOneFamilySparseRequests TriplingMersenneSupport

def C (q : ℕ) := 4203226+3981312*q
def A (q : ℕ) := 1532075914+1451188224*q
def B (q : ℕ) := 886618+839808*q

def r0 : RequestRay := ⟨615,576,154,144⟩
def rM : RequestRay := ⟨748959,497664,221914,147456⟩
def rX : RequestRay := ⟨525403,497664,4203226,3981312⟩
def rA : RequestRay := ⟨525403,497664,1532075914,1451188224⟩
def rB : RequestRay := ⟨525403,497664,886618,839808⟩

def permitted (r : RequestRay) : Bool :=
  let g := Nat.gcd r.parentStride 26121388032
  let x := Nat.gcd r.sourceStride 497664
  let m := Nat.gcd r.sourceStride 13436928
  decide ((r.parentBase%g = 18127135450%g → r=r0 ∨ r=rX ∨ r=rM) ∧
          (r.sourceBase%x = 525403%x → r=rX ∨ r=rA ∨ r=rB) ∧
          (r.sourceBase%m = 14185887%m → r=rM))

def readChunk (p : PackedChunk) := certifiedReader p.count p.start p.bits
def chunkPass (p : PackedChunk) := (readChunk p).all permitted
def passGroup (g : List PackedChunk) := g.all chunkPass

private theorem prepend {p : PackedChunk} {ps : List PackedChunk}
    (ok : chunkPass p = true) (tail : passGroup ps = true) : passGroup (p::ps)=true :=
  Bool.and_eq_true_iff.mpr ⟨ok,tail⟩

set_option maxRecDepth 200000
set_option maxHeartbeats 10000000
private theorem rows00 : passGroup numericGroup00 = true := by
  unfold numericGroup00
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows01 : passGroup numericGroup01 = true := by
  unfold numericGroup01
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows02 : passGroup numericGroup02 = true := by
  unfold numericGroup02
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows03 : passGroup numericGroup03 = true := by
  unfold numericGroup03
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows04 : passGroup numericGroup04 = true := by
  unfold numericGroup04
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows05 : passGroup numericGroup05 = true := by
  unfold numericGroup05
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows06 : passGroup numericGroup06 = true := by
  unfold numericGroup06
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows07 : passGroup numericGroup07 = true := by
  unfold numericGroup07
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows08 : passGroup numericGroup08 = true := by
  unfold numericGroup08
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows09 : passGroup numericGroup09 = true := by
  unfold numericGroup09
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

private theorem rows10 : passGroup numericGroup10 = true := by
  unfold numericGroup10
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows11 : passGroup numericGroup11 = true := by
  unfold numericGroup11
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows12 : passGroup numericGroup12 = true := by
  unfold numericGroup12
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows13 : passGroup numericGroup13 = true := by
  unfold numericGroup13
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows14 : passGroup numericGroup14 = true := by
  unfold numericGroup14
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows15 : passGroup numericGroup15 = true := by
  unfold numericGroup15
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows16 : passGroup numericGroup16 = true := by
  unfold numericGroup16
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows17 : passGroup numericGroup17 = true := by
  unfold numericGroup17
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl
private theorem rows18 : passGroup numericGroup18 = true := by
  unfold numericGroup18
  repeat' (refine prepend (by decide +kernel) ?_)
  rfl

private theorem join (gg : List (List PackedChunk)) :
    (gg.flatten.flatMap readChunk).all permitted = gg.all passGroup := by
  induction gg with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.flatten_cons,List.flatMap_append,List.all_append,
      List.all_cons,ih,passGroup,List.all_flatMap]
    rfl

private theorem whole_cons (g : List PackedChunk) (gs : List (List PackedChunk))
    (head : passGroup g = true) (tail : gs.all passGroup = true) :
    (g::gs).all passGroup = true := Bool.and_eq_true_iff.mpr ⟨head,tail⟩

private theorem all_groups : verifiedPackedGroups.all passGroup = true := by
  unfold verifiedPackedGroups
  refine whole_cons numericGroup00 _ rows00 ?_
  refine whole_cons numericGroup01 _ rows01 ?_
  refine whole_cons numericGroup02 _ rows02 ?_
  refine whole_cons numericGroup03 _ rows03 ?_
  refine whole_cons numericGroup04 _ rows04 ?_
  refine whole_cons numericGroup05 _ rows05 ?_
  refine whole_cons numericGroup06 _ rows06 ?_
  refine whole_cons numericGroup07 _ rows07 ?_
  refine whole_cons numericGroup08 _ rows08 ?_
  refine whole_cons numericGroup09 _ rows09 ?_
  refine whole_cons numericGroup10 _ rows10 ?_
  refine whole_cons numericGroup11 _ rows11 ?_
  refine whole_cons numericGroup12 _ rows12 ?_
  refine whole_cons numericGroup13 _ rows13 ?_
  refine whole_cons numericGroup14 _ rows14 ?_
  refine whole_cons numericGroup15 _ rows15 ?_
  refine whole_cons numericGroup16 _ rows16 ?_
  refine whole_cons numericGroup17 _ rows17 ?_
  refine whole_cons numericGroup18 _ rows18 ?_
  rfl

private theorem joined (xs : List RequestRay) (gg : List (List PackedChunk)) (heads : xs.all permitted = true)
    (all_groups : gg.all passGroup = true) :
    (xs ++ gg.flatten.flatMap readChunk).all permitted = true := by
  rw [List.all_append,join,heads,all_groups]; rfl

theorem all_prices : paperRequests.all permitted = true :=
  (congrArg (fun xs : List RequestRay => xs.all permitted) original_numeric_rows).trans
    (joined initialRequests verifiedPackedGroups (by decide +kernel) all_groups)


private theorem mem_chunk {α : Type} {xs : List α} {f : α → List RequestRay}
    {r : RequestRay} (i j : ℕ)
    (hit : xs[i]?.bind (fun x => (f x)[j]?) = some r) : r ∈ xs.flatMap f := by
  obtain ⟨x, hx, hr⟩ := Option.bind_eq_some_iff.mp hit
  exact List.mem_flatMap.mpr ⟨x, List.mem_of_getElem? hx, List.mem_of_getElem? hr⟩

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem hitrM : rM ∈ paperRequests := by
  unfold paperRequests
  apply List.mem_append_right
  apply mem_chunk 8 47
  decide +kernel

private theorem hitrX : rX ∈ paperRequests := by
  unfold paperRequests
  apply List.mem_append_right
  apply mem_chunk 143 14
  decide +kernel

private theorem hitrA : rA ∈ paperRequests := by
  unfold paperRequests
  apply List.mem_append_right
  apply mem_chunk 143 15
  decide +kernel

private theorem hitrB : rB ∈ paperRequests := by
  unfold paperRequests
  apply List.mem_append_right
  apply mem_chunk 143 16
  decide +kernel

open BoundaryFirst (X M)
open ActualSparseIncidence OneFamilyComponentMinimum

theorem issues (q : ℕ) :
    Request (X q) (C q) ∧ Request (X q) (A q) ∧ Request (X q) (B q) ∧
    Request (M q) (C q) := by
  refine ⟨⟨_,hitrX,q,rfl,rfl⟩,⟨_,hitrA,q,rfl,rfl⟩,⟨_,hitrB,q,rfl,rfl⟩,
    ⟨_,hitrM,27+27*q,?_,?_⟩⟩ <;> simp only [M,C,rM,parent,source] <;> omega


private def value (p : ℕ × ℕ) (q : ℕ) := p.1 + p.2 * q

private def advance (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 % 2 = 0 then (p.1 / 2, p.2 / 2) else ((3 * p.1 + 1) / 2, 3 * (p.2 / 2))

private theorem step_value (p : ℕ × ℕ) (q : ℕ) (even : 2 ∣ p.2) :
    shortcutStep (value p q) = value (advance p) q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨d, hd⟩ := even
  change b = 2 * d at hd
  subst b
  simp only [advance, value, Nat.mul_div_cancel_left _ (by decide : 0 < 2), Nat.mul_assoc]
  split <;> simp only [Nat.mul_assoc]
  · rw [shortcutStep_of_mod_two_eq_zero (by omega)]
    omega
  · rw [shortcutStep_of_mod_two_eq_one (by omega)]
    omega

private theorem iterate_value (p : ℕ × ℕ) (q i n : ℕ) (hi : i ≤ n)
    (even : ∀ j : Fin n, 2 ∣ (advance^[j.val] p).2) :
    shortcutStep^[i] (value p q) = value (advance^[i] p) q := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    exact step_value _ _ (even ⟨i, hi⟩)


private theorem necessary {a b c d k q : ℕ} (e : a+b*k=c+d*q) :
    a%Nat.gcd b d=c%Nat.gcd b d := by
  let g := Nat.gcd b d
  have z : b*k%g=0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _)
  have w : d*q%g=0 :=
    Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_right _ _) _)
  have h := congrArg (fun x => x%g) e
  rwa [Nat.add_mod, Nat.add_mod c, z,w,add_zero,add_zero,Nat.mod_mod,Nat.mod_mod] at h

theorem sources {q x : ℕ}
    (modq : q%6561=4552) (rq : Request x (C q)) :
    x=X q ∨ x=M q ∨ x=4*C q-1 := by
  obtain ⟨r,mem,k,src,par⟩ := rq
  have eq : C q = 18127135450+26121388032*(q/6561) := by unfold C; omega
  rw [eq] at par
  have h := List.all_eq_true.mp all_prices r mem
  unfold permitted at h
  unfold parent at par
  rcases (of_decide_eq_true h).1 (necessary par) with rfl | rfl | rfl <;>
    simp only [source,r0,rX,rM,C,X,M] at * <;> omega

theorem requestsX {q c : ℕ}
    (rq : Request (X q) c) : c=C q ∨ c=A q ∨ c=B q := by
  obtain ⟨r,mem,k,src,par⟩ := rq
  have h := List.all_eq_true.mp all_prices r mem
  unfold permitted at h
  unfold source X at src
  rcases (of_decide_eq_true h).2.1 (necessary src) with rfl | rfl | rfl <;>
    simp only [parent,rX,rA,rB,C,A,B] at * <;> omega

theorem requestsM {q c : ℕ}
    (rq : Request (M q) c) : c=C q := by
  obtain ⟨r,mem,k,src,par⟩ := rq
  have h := List.all_eq_true.mp all_prices r mem
  unfold permitted at h
  unfold source M at src
  obtain rfl := (of_decide_eq_true h).2.2 (necessary src)
  simp only [parent,rM,C] at *
  omega

theorem zero_join (q : ℕ) : OneFamilyComponentMinimum.Joined (4*C q-1) (M q) := by
  have l : 4*C q-1 = value (16812903,15925248) q := by simp only [value, C]; omega
  have r : M q = value (14185887,13436928) q := by simp only [value, M]
  refine ⟨12,7,?_⟩
  rw [l,r,iterate_value _ _ _ 12 le_rfl (by decide +kernel),
    iterate_value _ _ _ 7 le_rfl (by decide +kernel)]
  rfl

theorem upper_join (q : ℕ) : OneFamilyComponentMinimum.Joined (9*C q-1) (M q) := by
  have l : 9*C q-1 = value (37829033,35831808) q := by simp only [value, C]; omega
  have r : M q = value (14185887,13436928) q := by simp only [value, M]
  refine ⟨10,7,?_⟩
  rw [l,r,iterate_value _ _ _ 10 le_rfl (by decide +kernel),
    iterate_value _ _ _ 7 le_rfl (by decide +kernel)]
  rfl

theorem lower_join (q : ℕ) : OneFamilyComponentMinimum.Joined (C q) (X q) := by
  have l : C q = value (4203226,3981312) q := by simp only [value, C]
  have r : X q = value (525403,497664) q := by simp only [value, X]
  refine ⟨4,1,?_⟩
  rw [l,r,iterate_value _ _ _ 4 le_rfl (by decide +kernel),
    iterate_value _ _ _ 1 le_rfl (by decide +kernel)]
  rfl

theorem first_join (q : ℕ) : OneFamilyComponentMinimum.Joined (9*A q-1) (M q) := by
  have l : 9*A q-1 = value (13788683225,13060694016) q := by simp only [value, A]; omega
  have r : M q = value (14185887,13436928) q := by simp only [value, M]
  refine ⟨12,10,?_⟩
  rw [l,r,iterate_value _ _ _ 12 le_rfl (by decide +kernel),
    iterate_value _ _ _ 10 le_rfl (by decide +kernel)]
  rfl

theorem second_join (q : ℕ) : OneFamilyComponentMinimum.Joined (A q) (9*B q-1) := by
  have l : A q = value (1532075914,1451188224) q := by simp only [value, A]
  have r : 9*B q-1 = value (7979561,7558272) q := by simp only [value, B]; omega
  refine ⟨10,4,?_⟩
  rw [l,r,iterate_value _ _ _ 10 le_rfl (by decide +kernel),
    iterate_value _ _ _ 4 le_rfl (by decide +kernel)]
  rfl

theorem exclude_zero (q : ℕ) : ¬ ComponentMin (4*C q-1) := by
  intro m
  have h := m (M q) (by unfold M; omega) (zero_join q)
  unfold C M at h
  omega

def Y (r : ℕ) := 13433542491+20920706406*r

theorem rescue (r : ℕ) :
    0 < Y r ∧ Y r < M (1314+2048*r) ∧
    shortcutStep^[22] (M (1314+2048*r)) = shortcutStep (Y r) := by
  refine ⟨by unfold Y; omega, by unfold Y M; omega, ?_⟩
  have e : M (1314+2048*r) = value (17670309279,27518828544) r := by
    simp only [M,value]
    omega
  rw [e,iterate_value _ _ _ 22 le_rfl (by decide +kernel),
      shortcutStep_of_mod_two_eq_one (by unfold Y;omega)]
  change 20150313737+31381059609*r = (3*Y r+1)/2
  unfold Y
  omega

theorem noM {q : ℕ} (modq : q%2048=1314) : ¬ ComponentMin (M q) := by
  have e : q=1314+2048*(q/2048) := by omega
  generalize q/2048 = r at e
  subst q
  obtain ⟨pos,lt,eq⟩ := rescue r
  intro mn
  exact (Nat.not_le.mpr lt) (mn _ pos ⟨22,1,eq⟩)

theorem lifted {q H : ℕ} (high : 11 ≤ H) (lift : 2^H*47393 = BoundaryFirst.W q) :
    q%2048=1314 ∧ ¬ComponentMin (M q) := by
  have d : 2048 ∣ BoundaryFirst.W q := by
    rw [←lift]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 high) _
  have z : q%2048=1314 := by unfold BoundaryFirst.W at d; omega
  exact ⟨z,noM z⟩

theorem minimum_eq {q x : ℕ}
    (modq : q%6561=4552) (h : q%2048=1314)
    (rq : Request x (C q)) (mn : ComponentMin x) : x=X q := by
  rcases sources modq rq with e | rfl | rfl
  · exact e
  · exact (noM h mn).elim
  · exact (exclude_zero q mn).elim
#print axioms rescue
#print axioms lifted
#print axioms minimum_eq


theorem all_sources {q x : ℕ}
    (modq : q%6561=4552) :
    Request x (C q) ↔ x=X q ∨ x=M q ∨ x=4*C q-1 := by
  refine ⟨sources modq,?_⟩
  rintro (rfl | rfl | rfl)
  · exact (issues q).1
  · exact (issues q).2.2.2
  · have h : r0 ∈ paperRequests := List.mem_append_left _ (by decide +kernel : r0 ∈ initialRequests)
    refine ⟨r0,h,29188+27648*q,?_,?_⟩ <;> simp only [r0,source,parent,C] <;> omega

open BoundaryFirst BoundaryClock BoundaryObstruction


/-- On this additional ternary subray X itself has a smaller inverse. -/
def Z (s : ℕ) := 14636543158271+17592186044416*s

theorem rescueX (s : ℕ) :
    0 < Z s ∧ Z s < X (35814490+43046721*s) ∧
    shortcutStep^[33] (Z s) = X (35814490+43046721*s) := by
  refine ⟨by unfold Z; omega, by unfold Z X; omega, ?_⟩
  have e : Z s = value (14636543158271,17592186044416) s := rfl
  rw [e,iterate_value _ _ _ 33 le_rfl (by decide +kernel)]
  change 17823582876763+21422803359744*s = _
  unfold X
  omega

theorem noX {q : ℕ} (modq : q%43046721=35814490) : ¬ ComponentMin (X q) := by
  have e : q=35814490+43046721*(q/43046721) := by omega
  generalize q/43046721 = s at e
  subst q
  obtain ⟨pos,lt,eq⟩ := rescueX s
  intro mn
  exact (Nat.not_le.mpr lt) (mn _ pos ⟨0,33,eq.symm⟩)

private theorem bit_period (E : ℕ) :
    ∃ k : ℕ, 3^(2^E) = 1+2^(E+1)*k := by
  induction E with
  | zero => exact ⟨1,rfl⟩
  | succ j ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k+2^j*k^2,?_⟩
    rw [pow_succ 2 j, pow_mul, hk, pow_succ 2 (j+1),pow_succ 2 j]
    ring

private theorem shift (r E : ℕ) :
    ∃ u, r ≤ u ∧ u%6561=4232 ∧
      3^(75094325118456+12*11889934807410*u)*47393 ≡
        3^(75094325118456+12*11889934807410*r)*47393 [MOD 2^E] := by
  let a := 4232+6561-r%6561
  let b := 2^(4374*E)*a
  have step : 2^4374 ≡ 1 [MOD 6561] := by decide +kernel
  have rem : b ≡ a [MOD 6561] := by
    unfold b
    rw [pow_mul]
    simpa only [one_pow,one_mul] using (step.pow E).mul_right a
  refine ⟨r+b,Nat.le_add_right _ _,?_,?_⟩
  · have h := (rem.add_left r)
    unfold Nat.ModEq at h
    rw [h]
    unfold a
    omega
  obtain ⟨k,hk⟩ := bit_period E
  have e : 3^(2^E) ≡ 1 [MOD 2^E] := by
    rw [hk, pow_succ, mul_assoc]
    exact Nat.add_modEq_left_iff.mpr (dvd_mul_right _ _)
  have h : 2^E ∣ 12*11889934807410*b :=
    dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega : E ≤ 4374*E)) _) _
  obtain ⟨v,hv⟩ := h
  rw [mul_add,←add_assoc,hv,pow_add,pow_mul]
  simpa only [one_pow,mul_one] using ((e.pow v).mul_left
    (3^(75094325118456+12*11889934807410*r))).mul_right 47393

private theorem refined_phase {P H V R N : ℕ}
    (step : Nat.powMod 2 P (N*43046721) = 1%(N*43046721))
    (seed : (Nat.powMod 2 H (N*43046721)*V)%(N*43046721) = R+N*35814490)
    (r : ℕ) :
    ∃ q : ℕ, q%43046721 = 35814490 ∧ 2^(H+P*r)*V = R+N*q := by
  rw [Nat.powMod_def] at step
  rw [Nat.powMod_def, Nat.mod_mul_mod] at seed
  have ha : 2^P ≡ 1 [MOD N*43046721] := step
  have he : 2^(H+P*r)*V ≡ 2^H*V [MOD N*43046721] := by
    rw [pow_add, pow_mul]
    simpa only [one_pow, mul_one] using ((ha.pow r).mul_left (2^H)).mul_right V
  let W := 2^(H+P*r)*V
  have hw : W%(N*43046721) = R+N*35814490 := Eq.trans he seed
  refine ⟨35814490+43046721*(W/(N*43046721)), by omega, ?_⟩
  rw [mul_add N, ← add_assoc, ← mul_assoc N 43046721, ← hw, Nat.mod_add_div]

/-- The same parameter simultaneously fixes the height and the ternary residue. -/
private theorem height_at (r : ℕ) :
    ∃ q : ℕ, q%43046721 = 35814490 ∧
      2^(118899348104215+19*11889934807410*(4232+6561*r))*47393 =
        7153*1683193+39921+7153*1594323*q := by
  rw [show 118899348104215+19*11889934807410*(4232+6561*r) =
    118899348104215+19*11889934807410*4232+(19*11889934807410*6561)*r by omega]
  exact refined_phase (P := 19*11889934807410*6561) (H := 118899348104215+19*11889934807410*4232) (V := 47393)
    (R := 7153*1683193+39921) (N := 7153*1594323)
    (by decide +kernel) (by decide +kernel) r

/-- Both smaller inverse visitors coexist with disjoint long forward searches. -/
theorem two_inverses (E L : ℕ) :
    ∃ q : ℕ, L ≤ q ∧ q%43046721=35814490 ∧ q%2048=1314 ∧
      ¬ComponentMin (X q) ∧ ¬ComponentMin (M q) ∧
      (∀ i ≤ (X q).size+E, X q ≤ shortcutStep^[i] (X q)) ∧
      (∀ j ≤ (M q).size+E, M q ≤ shortcutStep^[j] (M q)) ∧
      ∀ i ≤ (X q).size+E, ∀ j ≤ (M q).size+E,
        shortcutStep^[i] (X q) ≠ shortcutStep^[j] (M q) := by
  obtain ⟨w,bw,cong⟩ := BoundaryLift.unbounded E (L+E)
  obtain ⟨r,br,modr,keep⟩ := shift w E
  have e : 4232+6561*(r/6561) = r := by omega
  obtain ⟨q,modq,lift⟩ := height_at (r/6561)
  rw [e] at lift
  have l : L ≤ q := by
    have v : 118899348104215+19*11889934807410*r <
        2^(118899348104215+19*11889934807410*r) := Nat.lt_two_pow_self
    omega
  let H := 118899348104215+19*11889934807410*r
  let K := 75094325118456+12*11889934807410*r
  let d := 6257860426532+11889934807410*r
  have eh : H = 107+19*d := by unfold H d; omega
  have ek : K = 72+12*d := by unfold K d; omega
  have data : Conditions q H K E := by
    refine ⟨lift,by unfold H;omega,by unfold K;omega,Eq.trans keep cong,?_,?_⟩
    · rw [eh,ek]
      exact phase false d
    · rw [eh,show K-2=70+12*d by omega]
      exact phase true d
  obtain ⟨hx,hm⟩ := binary_bounds data.lift
  obtain ⟨h,ex⟩ := lifted (H:=H) (q:=q) (by unfold H; omega) lift
  refine ⟨q,l,modq,h,noX modq,ex,?_,?_,?_⟩
  · intro i hi
    exact (info data false (i:=i) (by omega)).survive
  · intro j hj
    exact (info data true (i:=j) (by omega)).survive
  · intro i hi j hj
    have ai : i ≤ 11+H+E := by omega
    have aj : j ≤ 11+H+E := by omega
    exact apart (info data false ai) (info data true aj) ai aj

#print axioms two_inverses
#print axioms all_sources
#print axioms issues
#print axioms sources
#print axioms requestsX
#print axioms requestsM
#print axioms exclude_zero

open BoundedPivotWitnesses

/-- The physical price in the construction never witnesses an exception,
even for selections made without redirecting or maximizing a pivot. -/
theorem no_exception {n q : ℕ} (modq : q%6561=4552) (h : q%2048=1314)
    {p m c : Fin n → ℕ} {σ : Equiv.Perm (Fin n)}
    (w : Witnesses p m c σ) (j : Fin n) (eq : c j=C q) :
    m j < 4*TriplingRankedPivotCore.B (p (σ j)) := by
  by_contra! bad
  obtain ⟨t,_,ht,_,lt,u,v,_⟩ := w.collision bad
  rw [eq] at u v
  exact lt.ne ((minimum_eq modq h u ht).trans
    (minimum_eq modq h v (w.heights j).2.1).symm)

#print axioms no_exception

theorem no_minimum {q x : ℕ} (qq : q%43046721=35814490) (h : q%2048=1314)
    (req : Request x (C q)) : ¬ComponentMin x := by
  intro m
  have modq : q%6561=4552 := by omega
  have eq := minimum_eq modq h req m
  exact noX qq (eq ▸ m)

/-- On the subray the price itself is absent, regardless of the permutation. -/
theorem not_used {n q : ℕ} (qq : q%43046721=35814490) (h : q%2048=1314)
    {p m c : Fin n → ℕ} {σ : Equiv.Perm (Fin n)}
    (w : Witnesses p m c σ) (j : Fin n) : c j ≠ C q := by
  intro e
  have rq := (w.usable j).1
  rw [e] at rq
  exact no_minimum qq h rq (w.heights j).2.1

#print axioms no_minimum
#print axioms not_used
end CollatzConjecture.BoundaryIncidence
