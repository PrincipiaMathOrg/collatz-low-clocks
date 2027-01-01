import Collatz.Community.Ledger.TriplingIntervalGermOrdinary
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.LinearCombination

/-! Classify the first forward or reverse gate met by any finite ordinary
path from the mixed interval point with binary value −1 and ternary value 0.
The positive clock difference gives an integral ordinary shadow. The opposite
clock difference gives a dyadic shadow whose possible phases are ruled out
by the fractional table. A symbolic tail argument eliminates unbounded
integer-shadow clocks before exact finite computation. -/

namespace CollatzConjecture.MixedFreeProfiles

structure State where
  z : Nat
  a : Nat -- 2^k
  b : Nat -- 3^(number of odd steps among the k steps)
  deriving Repr

def advance (s : State) : State :=
  if s.z % 2 == 0 then ⟨s.z/2, 2*s.a, s.b⟩
  else ⟨(3*s.z+1)/2, 2*s.a, 3*s.b⟩

def orbit : Nat → State → State
  | 0, s => s
  | k+1, s => orbit k (advance s)

end CollatzConjecture.MixedFreeProfiles

namespace CollatzConjecture.AstraZeroTable

/-- The negative shortcut orbit reaches −1 after exactly e even steps. -/
inductive ExactHits : Nat → Nat → Prop
  | one : ExactHits 1 0
  | odd {p e} : p%2=1 → ExactHits ((3*p-1)/2) e → ExactHits p e
  | even {p e} : p%2=0 → ExactHits (p/2) e → ExactHits p (e+1)

theorem one_exact {e} (h : ExactHits 1 e) : e=0 := by
  generalize he : (1:ℕ)=p at h
  induction h with
  | one => rfl
  | odd h _ ih => subst_vars; exact ih rfl
  | even h _ _ => omega

def reject : Nat → Nat → Nat → Bool
  | 0,_,_ => false
  | fuel+1,p,e =>
    if p==1 then e != 0
    else if p%2==1 then reject fuel ((3*p-1)/2) e
    else if e==0 then true else reject fuel (p/2) (e-1)

theorem reject_sound {n p e} (h : reject n p e=true) : ¬ ExactHits p e := by
  intro hit
  induction n generalizing p e with
  | zero => simp [reject] at h
  | succ n ih =>
    by_cases hn : p=1
    · subst p
      rw [one_exact hit] at h
      simp [reject] at h
    · cases hit with
      | one => contradiction
      | odd parity rest => exact ih (by simpa [reject,hn,parity] using h) rest
      | even parity rest => exact ih (by simpa [reject,hn,parity] using h) rest

end CollatzConjecture.AstraZeroTable

namespace CollatzConjecture.AstraZeroTable
open MixedFreeProfiles
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

/-- Entries record G/R scaling (1/9), the integer shadow of the source,
and the numerator and denominator of the helper slope. -/
def entries : List (ℕ × ℕ × ℕ × ℕ) := [
(1,1,3,1),
   (1,1,4,1),
   (1,1,16,3),
   (1,1,64,9),
   (1,1,256,27),
   (1,1,1024,81),
   (1,1,4096,243),
   (1,1,16384,729),
   (1,1,65536,2187),
   (1,10,18,1),
   (1,10,32,1),
   (1,19,27,1),
   (1,19,1024,27),
   (9,8,8,3),
   (9,8,32,9),
   (9,8,128,27),
   (9,8,512,81),
   (9,8,2048,243),
   (9,8,8192,729),
   (9,8,32768,2187),
   (9,8,131072,6561),
   (9,8,524288,19683),
   (9,8,2097152,59049),
   (9,89,128,9),
   (9,89,131072,6561),
   (9,89,2097152,59049)
  ]

def listed (d y a b : ℕ) : Bool := entries.any fun (D,Y,p,q) =>
  d == D && y == Y && q*a == p*(d*b)

private def tailSafe (C : ℕ) (s : State) : Prop :=
  (s.z=1 ∧ 3*(C*s.b)<2*s.a) ∨ (s.z=2 ∧ C*s.b<s.a)

private instance (C : ℕ) (s : State) : Decidable (tailSafe C s) := by
  unfold tailSafe; infer_instance

private theorem next_safe {C} {s : State} (h : tailSafe C s) : tailSafe C (advance s) := by
  obtain ⟨z,a,b⟩ := s
  change (z=1 ∧ 3*(C*b)<2*a) ∨ (z=2 ∧ C*b<a) at h
  have rearr : C*(3*b)=3*(C*b) := by ring
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · right
    norm_num [advance]
    omega
  · left
    norm_num [advance]
    omega

private theorem tail_large {C} {s : State} (h : tailSafe C s) (k : ℕ) :
    C*(orbit k s).b < (orbit k s).a := by
  induction k generalizing s with
  | zero =>
    change C*s.b<s.a
    unfold tailSafe at h
    omega
  | succ k ih => exact ih (next_safe h)

private def eCheck (d y : ℕ) (s : State) : ℕ → ℕ → ℕ → Bool
  | 0,_,m => 38*d*s.b < s.a*m
  | f+1,e,m =>
    if 38*d*s.b < s.a*m then true
    else (decide (m ≤ s.z) || reject 100 (m-s.z) e || listed d y (s.a*m) s.b) &&
      eCheck d y s f (e+1) (3*m)

private theorem eCheck_sound {d y s f e m} (h : eCheck d y s f e m = true) (t : ℕ)
    (price : s.a*(m*3^t) ≤ 38*d*s.b) (neg : s.z < m*3^t)
    (phase : ExactHits (m*3^t-s.z) (e+t)) : listed d y (s.a*(m*3^t)) s.b=true := by
  have cheap : s.a*m ≤ 38*d*s.b :=
    (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity : 0<3^t))).trans price
  induction f generalizing m e t with
  | zero => change decide _=true at h;have := of_decide_eq_true h;omega
  | succ f ih =>
    rw [eCheck,ite_eq_right (not_lt.mpr cheap),Bool.and_eq_true] at h
    cases t with
    | zero =>
      simp only [pow_zero,mul_one,add_zero] at *
      rcases Bool.or_eq_true_iff.mp h.1 with h|h
      · rcases Bool.or_eq_true_iff.mp h with h|h
        · have := of_decide_eq_true h;omega
        · exact (reject_sound h phase).elim
      · exact h
    | succ t =>
      have he : m*3^(t+1) = (3*m)*3^t := by rw [pow_succ];ring
      rw [he] at neg price phase ⊢
      rw [show e+(t+1) = (e+1)+t by omega] at phase
      apply ih h.2 t price neg phase
      exact (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity : 0<3^t))).trans price

private def kCheck (d y : ℕ) : ℕ → State → Bool
  | 0,s => decide (tailSafe (38*d) s)
  | f+1,s => if tailSafe (38*d) s then true else
    eCheck d y s 9 0 1 && kCheck d y f (advance s)

private theorem kCheck_sound {d y f s} (h : kCheck d y f s=true) (k e : ℕ)
    (price : (orbit k s).a*3^e ≤ 38*d*(orbit k s).b)
    (neg : (orbit k s).z < 3^e) (phase : ExactHits (3^e-(orbit k s).z) e) :
    listed d y ((orbit k s).a*3^e) (orbit k s).b=true := by
  induction f generalizing s k with
  | zero =>
    have := tail_large (of_decide_eq_true h) k
    have := Nat.le_mul_of_pos_right (orbit k s).a (by positivity : 0<3^e)
    omega
  | succ f ih =>
    rw [kCheck] at h
    split at h
    · rename_i ht
      have := tail_large ht k
      have := Nat.le_mul_of_pos_right (orbit k s).a (by positivity : 0<3^e)
      omega
    · obtain ⟨h0,h1⟩ := Bool.and_eq_true_iff.mp h
      cases k with
      | zero =>
        simpa [orbit] using (eCheck_sound h0 e (by simpa [orbit] using price)
          (by simpa [orbit] using neg) (by simpa [orbit] using phase))
      | succ k => exact ih h1 k price neg phase

theorem integer_table {d y k e : ℕ} (kind : (d=1 ∧ y%9=1) ∨ (d=9 ∧ y%81=8))
    (small : y < 38*d) (price : (orbit k ⟨y,1,1⟩).a*3^e ≤ 38*d*(orbit k ⟨y,1,1⟩).b)
    (neg : (orbit k ⟨y,1,1⟩).z < 3^e) (phase : ExactHits (3^e-(orbit k ⟨y,1,1⟩).z) e) :
    listed d y ((orbit k ⟨y,1,1⟩).a*3^e) (orbit k ⟨y,1,1⟩).b=true := by
  apply kCheck_sound (f:=80) _ k e price neg phase
  rcases kind with ⟨rfl,h⟩|⟨rfl,h⟩
  · have h' : y=1 ∨ y=10 ∨ y=19 ∨ y=28 ∨ y=37 := by omega
    rcases h' with rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · have h' : y=8 ∨ y=89 ∨ y=170 ∨ y=251 ∨ y=332 := by omega
    rcases h' with rfl|rfl|rfl|rfl|rfl <;> decide +kernel

end CollatzConjecture.AstraZeroTable

namespace CollatzConjecture.AstraZeroTable
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private theorem past14 (j : ℕ) : 342*2^(15+j) < 3^(15+j) := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    rw [show 15+(j+1)=(15+j)+1 by omega, pow_succ, pow_succ]
    have := Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 2)
    omega

private def tripleOK (d res l e p : ℕ) : Bool :=
  if l=0 ∨ p=0 ∨ 38*d*2^l < 3^(l+e) then true
  else if 3^(l+e)%(9*d) = ((p+res)*2^l)%(9*d) then reject 100 p e else true

private def surplusCheck (d r : ℕ) : Bool :=
  (List.range 15).all fun l => (List.range 6).all fun e => (List.range 343).all (tripleOK d r l e)

theorem fractional_table {d res l e p : ℕ}
    (kind : (d=1 ∧ res=1) ∨ (d=9 ∧ res=8)) (pos : 0<l) (pp : 0<p) (pmax : p≤342)
    (price : 3^(l+e) ≤ 38*d*2^l) (gate : 3^(l+e)%(9*d) = ((p+res)*2^l)%(9*d))
    (phase : ExactHits p e) : False := by
  have cap : 38*d ≤ 342 := by rcases kind with h|h <;> omega
  have limit := price.trans (Nat.mul_le_mul_right (2^l) cap)
  have pl : 3^l ≤ 3^(l+e) := by rw [pow_add];exact Nat.le_mul_of_pos_right _ (by positivity)
  have hl : l<15 := by
    by_contra! h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
    exact (not_lt.mpr (pl.trans limit)) (past14 j)
  have he : e < 6 := by
    rw [pow_add, Nat.mul_comm (3^l)] at limit
    have mono : 2^l ≤ 3^l := Nat.pow_le_pow_left (by decide) _
    have bound := (Nat.mul_le_mul_left (3^e) mono).trans limit
    have small : 3^e ≤ 342 := Nat.le_of_mul_le_mul_right bound (by positivity)
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<3) h
    omega
  have check : surplusCheck d res=true := by
    rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide +kernel
  have a := List.all_eq_true.mp check _ (List.mem_range.mpr hl)
  have b := List.all_eq_true.mp a _ (List.mem_range.mpr he)
  have c := List.all_eq_true.mp b _ (List.mem_range.mpr (show p<343 by omega))
  have nh : ¬ (l=0 ∨ p=0 ∨ 38*d*2^l < 3^(l+e)) := by omega
  exact reject_sound (by simpa only [tripleOK,ite_eq_right nh,ite_eq_left gate] using c) phase

end CollatzConjecture.AstraZeroTable

namespace CollatzConjecture.AstraZeroTable

/-- Rational auxiliary coordinate at n₃ = 0 for each gate orientation. -/
def helper (d y : ℕ) : ℚ := if d=1 then y else ((y:ℚ)+1)/9

/-- The nineteen slopes over shadow 1 are all intrinsically marked.
The remaining seven helper germs are listed with their exact slopes. -/
def Classified (z γ : ℚ) : Prop :=
  z=1 ∨ (z=10 ∧ γ=18) ∨ (z=19 ∧ γ=27) ∨ (z=19 ∧ γ=1024/27) ∨
    (z=10 ∧ γ=32) ∨ (z=10 ∧ γ=128/9) ∨ (z=10 ∧ γ=131072/6561) ∨
    (z=10 ∧ γ=2097152/59049)

instance (z γ : ℚ) : Decidable (Classified z γ) := by unfold Classified;infer_instance

private def classifiedEntry (v : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (d,y,p,q) := v
  decide (0<q ∧ 2≤(p:ℚ)/q ∧ Classified (helper d y) (p/q))

theorem listed_bounds_and_classified {d y a b : ℕ} (hd : 0<d) (hb : 0<b) {γ : ℚ}
    (scale : γ*(d*b:ℕ)=a) (hit : listed d y a b=true) :
    2≤γ ∧ Classified (helper d y) γ := by
  obtain ⟨⟨D,Y,p,q⟩,mem,tst⟩ := List.any_eq_true.mp hit
  simp only [Bool.and_eq_true,beq_iff_eq] at tst
  obtain ⟨⟨rfl,rfl⟩,he⟩ := tst
  have check : entries.all classifiedEntry=true := by decide +kernel
  have h := List.all_eq_true.mp check _ mem
  change decide (0<q ∧ 2≤(p:ℚ)/q ∧ Classified (helper d y) (p/q))=true at h
  obtain ⟨hq,hc⟩ := of_decide_eq_true h
  have nn : (d*b : ℕ) ≠ 0 := by positivity
  have h0 : (q:ℚ)≠0 := by positivity
  have scaled : (q:ℚ)*a = (p:ℚ)*(d*b:ℕ) := by exact_mod_cast he
  have eq : γ = (p:ℚ)/q := by
    apply (eq_div_iff h0).mpr
    apply (mul_left_inj' (show ((d*b:ℕ):ℚ)≠0 by exact_mod_cast nn)).mp
    calc γ*q*(d*b:ℕ) = q*(γ*(d*b:ℕ)) := by ring
         _ = p*(d*b:ℕ) := by rw [scale];exact scaled
  simpa only [eq] using hc

end CollatzConjecture.AstraZeroTable

namespace CollatzConjecture.MixedAlignment
open Function TriplingMixedFork

/-- Count binary halving steps in the ordinary forward mixed path. -/
def halves (q : ℤ) : ℕ → TriplingMixedFork.State → ℕ
  | 0,_ => 0
  | n+1,p => (if p.bin%2=0 then 0 else 1) + halves q n (step q p)

/-- The slope at the end of an ordinary run, with its halvings factored out. -/
theorem end_slope (q : ℤ) (n : ℕ) (p : TriplingMixedFork.State) :
  ((step q)^[n] p).slope*2^n*3^(halves q n p) = p.slope*3^n := by
  induction n generalizing p with
  | zero => simp [halves]
  | succ n ih =>
    rw [iterate_succ_apply, halves, pow_succ (2:ℚ),pow_succ (3:ℚ) n]
    have a := ih (step q p)
    by_cases h : p.bin%2=0
    · simp [h, step] at a ⊢
      linarith only [a]
    · simp [h, step, pow_add] at a ⊢
      linarith only [a]

private theorem prefix_one (q : ℤ) (p : TriplingMixedFork.State) (s : MixedFreeProfiles.State)
    (start : p.ter=(s.z:ℚ)+1) {m : ℕ} (finish : (step q p).ter=(m:ℚ)+1) :
    (step q p).ter = ((MixedFreeProfiles.advance s).z:ℚ)+1 ∧
      (step q p).slope*(MixedFreeProfiles.advance s).a*s.b = p.slope*(MixedFreeProfiles.advance s).b*s.a := by
  obtain ⟨z,a,b⟩ := s
  change p.ter = (z:ℚ)+1 at start
  by_cases h : p.bin%2=0
  · have eq : 2*(m:ℚ) = 3*z+1 := by simp [step,h,start] at finish; linarith only [finish]
    have eq' : 2*m=3*z+1 := by exact_mod_cast eq
    have hz : z%2≠0 := by omega
    have hm : (3*z+1)/2=m := by omega
    simp [MixedFreeProfiles.advance,step,h,hz,hm]
    constructor
    · simp [step,h] at finish; exact finish
    · ring
  · have eq : 2*(m:ℚ)=z := by simp [step,h,start] at finish; linarith only [finish]
    have eq' : 2*m=z := by exact_mod_cast eq
    have hz : z%2=0 := by omega
    have hm : z/2=m := by omega
    simp [MixedFreeProfiles.advance,step,h,hz,hm]
    constructor
    · simpa [step,h] using finish
    · ring

theorem positive_prefix (q : ℤ) (k : ℕ) (p : TriplingMixedFork.State) (s : MixedFreeProfiles.State)
    (start : p.ter=(s.z:ℚ)+1) (ha : 0<s.a) (hb : 0<s.b)
    (whole : ∀ l ≤ k, ∃ m : ℕ, ((step q)^[l] p).ter=(m:ℚ)+1) :
    ((step q)^[k] p).ter=((MixedFreeProfiles.orbit k s).z:ℚ)+1 ∧
    ((step q)^[k] p).slope*(MixedFreeProfiles.orbit k s).a*s.b=p.slope*(MixedFreeProfiles.orbit k s).b*s.a := by
  induction k generalizing p s with
  | zero => simp [MixedFreeProfiles.orbit, start]; ring
  | succ k ih =>
    obtain ⟨m,hm⟩ := whole 1 (by omega)
    simp only [iterate_one] at hm
    obtain ⟨t,u⟩ := prefix_one q p s start hm
    have next (l : ℕ) (hl : l ≤ k) : ∃ m : ℕ, ((step q)^[l] (step q p)).ter=(m:ℚ)+1 := by
      simpa only [iterate_succ_apply] using whole (l+1) (by omega)
    have posA : 0 < (MixedFreeProfiles.advance s).a := by unfold MixedFreeProfiles.advance; split <;> simp_all
    have posB : 0 < (MixedFreeProfiles.advance s).b := by unfold MixedFreeProfiles.advance; split <;> simp_all
    obtain ⟨e1,e2⟩ := ih _ _ t posA posB next
    rw [iterate_succ_apply,MixedFreeProfiles.orbit]
    refine ⟨e1,?_⟩
    have nonzero : ((MixedFreeProfiles.advance s).b:ℚ) ≠ 0 := by positivity
    apply mul_right_cancel₀ nonzero
    linear_combination (s.b:ℚ)*e2 + ((MixedFreeProfiles.orbit k (MixedFreeProfiles.advance s)).b:ℚ)*u

def coherent (q : ℤ) (M : ℕ) (p : TriplingMixedFork.State) : Prop :=
  (p.bin:ℚ) = q*(p.ter-(M:ℚ)*p.slope)

private theorem coherent_step (q : ℤ) (M : ℕ) (p : TriplingMixedFork.State)
    (hq : q%2=1) : coherent q M (step q p) ↔ coherent q M p := by
  by_cases h : p.bin%2=0
  · have eq : (((3*p.bin/2:ℤ):ℚ))*2=3*(p.bin:ℚ) := by
      exact_mod_cast (show (3*p.bin/2)*2=3*p.bin by omega)
    simp only [coherent,step,h,ite_true]
    constructor <;> intro he
    · linarith only [eq,he]
    · linarith only [eq,he]
  · have eq : ((((p.bin+q)/2:ℤ):ℚ))*2=(p.bin:ℚ)+q := by
      exact_mod_cast (show ((p.bin+q)/2)*2=p.bin+q by omega)
    simp only [coherent,step,ite_eq_right h]
    constructor <;> intro he
    · linarith only [eq,he]
    · linarith only [eq,he]

theorem coherent_iter (q : ℤ) (M j : ℕ) (p : TriplingMixedFork.State)
    (hq : q%2=1) : coherent q M ((step q)^[j] p) ↔ coherent q M p := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iterate_succ_apply',coherent_step q M _ hq,ih]

theorem seed_scale (q : ℤ) (M f j : ℕ) {s : TriplingMixedFork.State}
    (bin : s.bin=0) (ter : s.ter=M) (slope : s.slope=1) (hq : q%2=1) :
    let a := (step q)^[j] ((scale 2)^[f] s)
    a.bin=0 ∧ coherent q M a ∧ a.slope*2^j=3^j*2^f := by
  have scaleStart : ((scale 2)^[f] s).bin=0 ∧
      ((scale 2)^[f] s).ter=(2:ℚ)^f*M ∧ ((scale 2)^[f] s).slope=(2:ℚ)^f := by
    induction f with
    | zero => simp [bin,ter,slope]
    | succ f ih => rw [iterate_succ_apply']; simp [scale,ih,pow_succ,mul_comm,mul_left_comm]
  have coh := (coherent_iter q M j _ hq).mpr (show coherent q M ((scale 2)^[f] s) by
    simp [coherent,scaleStart,mul_comm])
  refine ⟨?_,coh,?_⟩
  · clear coh
    induction j with
    | zero => exact scaleStart.1
    | succ j ih => rw [iterate_succ_apply']; simp [step,ih]
  · have h : ∀ l, ((step q)^[l] ((scale 2)^[f] s)).bin=0 ∧
        ((step q)^[l] ((scale 2)^[f] s)).slope*2^l=3^l*2^f := by
      intro l
      induction l with
      | zero => simp [scaleStart]
      | succ l ih =>
        rw [iterate_succ_apply']
        simp only [step,ih.1,Int.zero_emod,ite_true]
        refine ⟨by norm_num,?_⟩
        rw [pow_succ (2:ℚ) l,pow_succ (3:ℚ) l]
        linarith only [ih.2]
    exact (h j).2

private theorem next_integral (q : ℤ) (p : TriplingMixedFork.State)
    (h : MixedPositiveShadow.ThreeIntegral (p.ter-1)) :
    MixedPositiveShadow.ThreeIntegral ((step q p).ter-1) := by
  obtain ⟨a,b,unit,he⟩ := h
  have two : ¬3 ∣ 2*b := by
    intro hd
    exact ((Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp hd).elim (by decide) unit
  by_cases par : p.bin%2=0
  · refine ⟨3*a+(b:ℤ),2*b,two,?_⟩; simp [step,par]; linarith only [he]
  · refine ⟨a,2*b,two,?_⟩; simp [step,par]; linarith only [he]

private theorem iter_integral (q : ℤ) (p : TriplingMixedFork.State) (l : ℕ)
    (h : MixedPositiveShadow.ThreeIntegral (p.ter-1)) :
    MixedPositiveShadow.ThreeIntegral (((step q)^[l] p).ter-1) := by
  induction l with
  | zero => exact h
  | succ l ih => rw [iterate_succ_apply']; exact next_integral q _ ih

end CollatzConjecture.MixedAlignment

namespace CollatzConjecture.MixedPositiveShadow
open Function TriplingMixedFork

private theorem binary_times_three {q : ℤ} (hq : q%2=1)
    {i : ℕ} {y : State} (hit : ((step q)^[i] y).bin=0) :
    q ∣ (3:ℤ)^i*y.bin := by
  induction i generalizing y with
  | zero => change y.bin=0 at hit; simp [hit]
  | succ i ih =>
    rw [iterate_succ_apply] at hit
    obtain ⟨w,hw⟩ := ih hit
    by_cases par : y.bin%2=0
    · simp [step,par] at hw
      have twice : 2*(3*y.bin/2)=3*y.bin := by omega
      refine ⟨2*w,?_⟩
      rw [pow_succ]
      linear_combination 2*hw - (3:ℤ)^i*twice
    · simp [step,par] at hw
      have twice : 2*((y.bin+q)/2) = y.bin+q := by omega
      refine ⟨6*w-3^(i+1),?_⟩
      rw [pow_succ]
      linear_combination 6*hw - 3*(3:ℤ)^i*twice

/-- A rational binary coordinate reaching zero under the mixed shortcut
step has a denominator dividing a power of three. Ternary integrality of
that same rational then makes it an ordinary integer. -/
theorem binary_integral_of_hit {q : ℤ} {i : ℕ} {y : State} (hq : q % 2 = 1) (qp : 0<q)
    (hit : ((step q)^[i] y).bin=0) (integral : ThreeIntegral ((y.bin:ℚ)/q)) :
    ∃ A : ℤ, y.bin=q*A := by
  obtain ⟨w,hw⟩ := binary_times_three hq hit
  obtain ⟨a,n,hn,ha⟩ := integral
  have qz : (q:ℚ)≠0 := by positivity
  have hr : (n:ℚ)*y.bin=q*a := by field_simp [qz] at ha; linear_combination ha
  have hi : (n:ℤ)*y.bin=q*a := by exact_mod_cast hr
  have co : Nat.Coprime (3^i) n :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hn).pow_left i
  have bez := Nat.gcd_eq_gcd_ab (3^i) n
  rw [co.gcd_eq_one] at bez
  push_cast at bez
  refine ⟨w*Nat.gcdA (3^i) n + a*Nat.gcdB (3^i) n,?_⟩
  linear_combination y.bin*bez + (Nat.gcdA (3^i) n)*hw + (Nat.gcdB (3^i) n)*hi

/-- Subtracting a dyadic slope preserves ternary integrality. -/
theorem ternary_sub_slope {ter slope : ℚ} {l d : ℕ} (unit : ThreeIntegral (ter-1))
    (eq : slope*(2:ℚ)^l=3^(l+d)) : ThreeIntegral (ter-slope) := by
  obtain ⟨a,n,hn,ha⟩ := unit
  refine ⟨(2:ℤ)^l*(a+n)-(n:ℤ)*3^(l+d),2^l*n,?_,?_⟩
  · intro h
    obtain left | right := (Nat.Prime.dvd_mul (by decide : Nat.Prime 3)).mp h
    · have h2 := (by decide : Nat.Prime 3).dvd_of_dvd_pow left
      omega
    · exact hn right
  · push_cast
    linear_combination (2:ℚ)^l*ha - (n:ℚ)*eq

end CollatzConjecture.MixedPositiveShadow

namespace CollatzConjecture.MixedPositiveShadow

/-- A reduced ternary gate congruence survives clearing any power-of-two
denominator in a specialized affine value. -/
theorem gate_residue {x : ℚ} {A p l res f : ℕ}
    (unit : ThreeIntegral ((x-res)/(3:ℚ)^f))
    (eq : (2:ℚ)^l*(x+p)=A) : A%(3^f) = ((p+res)*2^l)%(3^f) := by
  obtain ⟨a,n,hn,hw⟩ := unit
  have inv : (3:ℚ)^f ≠ 0 := by positivity
  have hw' : (n:ℚ)*(x-res)=(3:ℚ)^f*a := by
    field_simp [inv] at hw
    linear_combination hw
  have relation : (n:ℚ)*(A-(p+res)*(2:ℚ)^l)=(3:ℚ)^f*(2^l*(a:ℚ)) := by
    linear_combination (2:ℚ)^l*hw' - (n:ℚ)*eq
  have rel : (n:ℤ)*((A:ℤ)-(p+res)*(2:ℤ)^l)=(3:ℤ)^f*(2^l*a) := by exact_mod_cast relation
  have dv : (3:ℤ)^f ∣ (n:ℤ)*(A-(p+res)*2^l) := ⟨_,rel⟩
  have co : Nat.Coprime (3^f) n :=
    ((by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr hn).pow_left f
  have gc : Int.gcd ((3:ℤ)^f) (n:ℤ)=1 := by
    exact_mod_cast (show Int.gcd (((3^f:ℕ):ℤ)) (n:ℤ)=1 by exact co)
  have dvd := Int.dvd_of_dvd_mul_right_of_gcd_one dv gc
  have cong : (A:ℤ)%(3:ℤ)^f=((p+res)*(2:ℤ)^l)%(3:ℤ)^f :=
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd dvd))
  exact_mod_cast cong

/-- A ternary residue condition always gives ternary integrality of the
endpoint itself. -/
theorem gate_integral {x:ℚ} {res f:ℕ} (unit:ThreeIntegral ((x-res)/(3:ℚ)^f)) :
    ThreeIntegral x := by
  obtain ⟨a,n,hn,hw⟩ := unit
  have inv : (3:ℚ)^f ≠ 0 := by positivity
  field_simp [inv] at hw
  refine ⟨(3:ℤ)^f*a+(n:ℤ)*res,n,hn,?_⟩
  push_cast
  linear_combination hw

end CollatzConjecture.MixedPositiveShadow

namespace CollatzConjecture.MixedZeroAlignment
open Function TriplingMixedFork MixedAlignment
theorem exact_signed_hits {q : ℤ} (hq : q % 2 = 1) (j : ℕ) {p : TriplingMixedFork.State}
    {x : ℤ} (enc : p.bin=q*(x+1)) (hit : ((step q)^[j] p).bin=0) :
    x<0 ∧ AstraZeroTable.ExactHits (-x).toNat (halves q j p) := by
  induction j generalizing p x with
  | zero =>
    simp at hit
    have qnz : q≠0 := by omega
    rw [enc] at hit
    have base := (mul_eq_zero.mp hit).resolve_left qnz
    have : x = -1 := by omega
    subst x
    exact ⟨by decide,AstraZeroTable.ExactHits.one⟩
  | succ j ih =>
    rw [iterate_succ_apply] at hit
    by_cases par : x%2=0
    · have hbin : p.bin%2 ≠ 0 := by rw [enc,Int.mul_emod,hq,Int.add_emod,par]; decide
      have twice : 2*(x/2)=x := by omega
      have next : (step q p).bin = q*(x/2+1) := by
        simp [step,hbin]
        rw [enc]
        have e : q*(x+1)+q=2*(q*(x/2+1)) := by linear_combination -q*twice
        rw [e]; omega
      obtain ⟨neg,h⟩ := ih next hit
      have negx : x<0 := by omega
      refine ⟨negx,?_⟩
      simp only [halves,ite_eq_right hbin,Nat.add_comm 1]
      apply AstraZeroTable.ExactHits.even (by omega)
      have half : (-x).toNat/2=(-(x/2)).toNat := by omega
      rw [half]; exact h
    · have xp : x%2=1 := by omega
      have hbin : p.bin%2=0 := by rw [enc,Int.mul_emod,hq,Int.add_emod,xp]; decide
      have twice : 2*((3*x+1)/2)=3*x+1 := by omega
      have next : (step q p).bin = q*((3*x+1)/2+1) := by
        simp [step,hbin]
        rw [enc]
        have e : 3*(q*(x+1))=2*(q*((3*x+1)/2+1)) := by linear_combination -q*twice
        rw [e]; omega
      obtain ⟨neg,h⟩ := ih next hit
      have negx : x<0 := by omega
      refine ⟨negx,?_⟩
      simp [halves,hbin]
      apply AstraZeroTable.ExactHits.odd (by omega)
      have nxt : (3*(-x).toNat-1)/2 = (-((3*x+1)/2)).toNat := by omega
      rw [nxt]; exact h

/-- The nonnegative surplus in backward clocks. The integrality of all
positive-coordinate prefixes follows from fork_zero_shadow; the negative
binary coordinate contributes the exact count of halvings. -/
theorem aligned_zero_of_ints {q : ℤ} (hq : q%2=1) (qp : 0<q) {s y : State}
    {j k m : ℕ} (bin : s.bin=0) (ter : s.ter=1) (slope : s.slope=1)
    (join : (step q)^[j] s = (step q)^[j+k] y)
    (ter0 : y.ter=(m:ℚ)+1)
    (whole : ∀ l ≤ k, ∃ n : ℕ, ((step q)^[l] y).ter=(n:ℚ)+1) :
    ∃ e : ℕ, let S := MixedFreeProfiles.orbit k ⟨m,1,1⟩
      S.z < 3^e ∧ AstraZeroTable.ExactHits (3^e - S.z) e ∧
      y.slope*S.b = (S.a:ℚ)*3^e ∧ m*S.b < S.a*3^e := by
  let S := MixedFreeProfiles.orbit k ⟨m,1,1⟩
  let x := (step q)^[k] y
  let e := halves q j x
  obtain ⟨sx,px⟩ := positive_prefix q k y ⟨m,1,1⟩ ter0 (show 0<1 by decide) (show 0<1 by decide) whole
  change x.ter=(S.z:ℚ)+1 at sx
  change x.slope*S.a*(1:ℕ)=y.slope*S.b*(1:ℕ) at px
  norm_num at px
  have fin : (step q)^[j] s = (step q)^[j] x := by simpa [x,iterate_add_apply] using join
  obtain ⟨zero,coh,sc⟩ := seed_scale q 1 0 j bin (by simpa using ter) slope hq
  simp only [iterate_zero_apply,pow_zero,mul_one] at zero coh sc
  rw [fin] at zero coh sc
  have count := end_slope q j x
  change ((step q)^[j] x).slope*2^j*3^e=x.slope*3^j at count
  rw [sc] at count
  have rate : x.slope = (3:ℚ)^e := by
    apply mul_right_cancel₀ (by positivity : (3:ℚ)^j ≠ 0)
    linear_combination -count
  have physical := (coherent_iter q 1 j x hq).mp coh
  unfold coherent at physical
  rw [sx,rate] at physical
  let t : ℤ := S.z-(3^e:ℕ)
  have coord : x.bin=q*(t+1) := by
    exact_mod_cast (show (x.bin:ℚ)=(q:ℚ)*((t:ℚ)+1) by
      dsimp [t]; push_cast at physical ⊢; linear_combination physical)
  obtain ⟨neg,hits⟩ := exact_signed_hits hq j coord zero
  have lt : S.z < 3^e := by change (S.z:ℤ)-((3^e:ℕ):ℤ)<0 at neg; omega
  have initial : (y.bin:ℚ)=(q:ℚ)*(y.ter-1*y.slope) := by
    simpa [coherent] using (coherent_iter q 1 k y hq).mp ((coherent_iter q 1 j x hq).mp coh)
  have yz : ((step q)^[j+k] y).bin=0 := by simpa [iterate_add_apply,x] using zero
  have ypos : y.bin<q := by
    by_contra! h
    have retain (l : ℕ) {p : State} (h : q ≤ p.bin) : q ≤ ((step q)^[l] p).bin := by
      induction l generalizing p with
      | zero => exact h
      | succ l ih => rw [iterate_succ_apply]; apply ih; unfold step; split <;> simp only <;> omega
    have a := retain (j+k) h; omega
  have raw : (m:ℚ) < y.slope := by
    have qpos : (0:ℚ)<q := by exact_mod_cast qp
    apply (mul_lt_mul_iff_right₀ qpos).mp
    rw [ter0] at initial
    have : (y.bin:ℚ)<q := by exact_mod_cast ypos
    linarith only [this,initial]
  have posB : ∀ n (st : MixedFreeProfiles.State), 0<st.b → 0<(MixedFreeProfiles.orbit n st).b := by
    intro n; induction n with
    | zero => exact fun _ h => h
    | succ n ih => intro st h; apply ih; unfold MixedFreeProfiles.advance; split <;> simp_all
  have sb : (0:ℚ)<S.b := by exact_mod_cast posB k ⟨m,1,1⟩ (show 0<1 by decide)
  have pr : y.slope*S.b = (S.a:ℚ)*3^e := by rw [←px,rate]; ring
  have size : m*S.b < S.a*3^e := by
    have v := mul_lt_mul_of_pos_right raw sb
    rw [pr] at v; exact_mod_cast v
  refine ⟨e,lt,?_,pr,size⟩
  have ht : -t = ((3^e-S.z:ℕ):ℤ) := by
    rw [Nat.cast_sub (le_of_lt lt)]
    change -((S.z:ℤ)-((3^e:ℕ):ℤ))=_; omega
  rw [ht,Int.toNat_natCast] at hits; exact hits


/-- At or behind the seed clock, every mixed contact produces the exact
integer-phase certificate used by the finite interval gate table. -/
theorem aligned_zero {q : ℤ} (hq : q%2=1) (qp : 0<q) {s y : State}
    {j k : ℕ} (bin : s.bin=0) (ter : s.ter=1) (slope : s.slope=1)
    (unit : MixedPositiveShadow.ThreeIntegral (y.ter-1))
    (join : (step q)^[j] s = (step q)^[j+k] y) :
    ∃ m e : ℕ, let S := MixedFreeProfiles.orbit k ⟨m,1,1⟩
      y.ter=(m:ℚ)+1 ∧ S.z < 3^e ∧ AstraZeroTable.ExactHits (3^e - S.z) e ∧
      y.slope*S.b = (S.a:ℚ)*3^e ∧ m*S.b < S.a*3^e := by
  obtain ⟨m,hm⟩ := ZeroShadow.fork_zero_shadow bin ter unit join
  have ter0 : y.ter=(m:ℚ)+1 := by linarith only [hm]
  have whole (l : ℕ) (hl : l ≤ k) : ∃ n : ℕ, ((step q)^[l] y).ter=(n:ℚ)+1 := by
    have meet : (step q)^[j] s = (step q)^[j+(k-l)] ((step q)^[l] y) := by
      rw [←Function.iterate_add_apply,show j+(k-l)+l=j+k by omega]
      exact join
    obtain ⟨n,hn⟩ := ZeroShadow.fork_zero_shadow bin ter (iter_integral q y l unit) meet
    exact ⟨n,by linarith only [hn]⟩
  obtain ⟨e,lt,h,pr,small⟩ := aligned_zero_of_ints hq qp bin ter slope join ter0 whole
  exact ⟨m,e,ter0,lt,h,pr,small⟩

theorem hits_size {p e : ℕ} (h : AstraZeroTable.ExactHits p e) : p ≤ 2^e := by
  induction h with
  | one => decide
  | odd mod _ ih => omega
  | even mod _ ih => rw [pow_succ]; omega

/-- If the seed is ahead by l clocks, ternary integrality makes the signed
binary center an integer. The number of dyadic halvings determines both the
gate slope and the exact stopping phase of that negative integer. -/
theorem surplus_zero {q : ℤ} (hq : q%2=1) (qp : 0<q) {s y : State}
    {i l : ℕ} (bin : s.bin=0) (ter : s.ter=1) (slope : s.slope=1)
    (unit : MixedPositiveShadow.ThreeIntegral (y.ter-1))
    (join : (step q)^[i+l] s = (step q)^[i] y) :
    ∃ p e : ℕ, 0<p ∧ p ≤ 2^e ∧ AstraZeroTable.ExactHits p e ∧
      y.bin=q*(1-(p:ℤ)) ∧ y.slope*2^l=(3:ℚ)^(l+e) ∧ y.ter-1=y.slope-p := by
  let e := halves q i y
  obtain ⟨zero,coh,sc⟩ := seed_scale q 1 0 (i+l) bin (by simpa using ter) slope hq
  simp only [iterate_zero_apply,pow_zero,mul_one] at zero coh sc
  rw [join] at zero coh sc
  have count := end_slope q i y
  change ((step q)^[i] y).slope*2^i*3^e=y.slope*3^i at count
  rw [pow_add,pow_add] at sc
  have eq : y.slope*2^l=(3:ℚ)^(l+e) := by
    rw [pow_add]
    apply mul_right_cancel₀ (by positivity : (3:ℚ)^i ≠ 0)
    linear_combination 3^e*sc-2^l*count
  have phys : (y.bin:ℚ)=(q:ℚ)*(y.ter-y.slope) := by
    simpa [coherent] using (coherent_iter q 1 i y hq).mp coh
  have qr : (q:ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt qp)
  have diff : (y.bin:ℚ)/q=y.ter-y.slope := by rw [phys]; field_simp
  have bint : MixedPositiveShadow.ThreeIntegral ((y.bin:ℚ)/q) := by
    rw [diff]
    exact MixedPositiveShadow.ternary_sub_slope unit eq
  obtain ⟨A,ha⟩ := MixedPositiveShadow.binary_integral_of_hit hq qp zero bint
  have base : y.bin=q*((A-1)+1) := by simpa using ha
  obtain ⟨neg,h⟩ := exact_signed_hits hq i base zero
  let p := (-(A-1)).toNat
  have hp : (p:ℤ)=1-A := by dsimp [p]; omega
  have pp : 0<p := by omega
  have binp : y.bin=q*(1-(p:ℤ)) := by rw [hp]; simpa using ha
  refine ⟨p,e,pp,hits_size h,h,binp,eq,?_⟩
  have bina : (y.bin:ℚ)=(q:ℚ)*(1-(p:ℚ)) := by exact_mod_cast binp
  have fin := mul_left_cancel₀ qr (phys.symm.trans bina)
  linarith only [fin]

end CollatzConjecture.MixedZeroAlignment

namespace CollatzConjecture.MixedZeroAlignment
open Function TriplingMixedFork MixedPositiveShadow AstraZeroTable

private theorem orbit_b_pos (n : ℕ) (s : MixedFreeProfiles.State) (b : 0<s.b) :
    0<(MixedFreeProfiles.orbit n s).b := by
  induction n generalizing s with
  | zero => exact b
  | succ n ih => apply ih; unfold MixedFreeProfiles.advance; split <;> simp_all

private theorem contact_entry {q : ℤ} (hq : q%2=1) (qp : 0<q) {s y : State} {d f res : ℕ}
    (bin : s.bin=0) (ter : s.ter=1) (slope : s.slope=1)
    (meet : Meet q s y) (kind : (d=1 ∧ res=1) ∨ (d=9 ∧ res=8))
    (modulus : 3^f=9*d) (gate : ThreeIntegral ((y.ter-1-res)/(3:ℚ)^f))
    (price : y.slope ≤ 38*(d:ℚ)) :
    ∃ m a b : ℕ, y.ter=(m:ℚ)+1 ∧ 0<b ∧
      y.slope*(b:ℚ)=a ∧ listed d m a b=true := by
  obtain ⟨j,i,join⟩ := meet
  have unit := gate_integral gate
  by_cases le : j ≤ i
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
    obtain ⟨m,e,hm,neg,phase,scale,small⟩ := aligned_zero hq qp bin ter slope unit join
    let S := MixedFreeProfiles.orbit k ⟨m,1,1⟩
    change y.slope*S.b=(S.a:ℚ)*3^e at scale
    change m*S.b<S.a*3^e at small
    have pb : 0<S.b := orbit_b_pos k ⟨m,1,1⟩ (show (0:ℕ)<1 by decide)
    have bnn : (0:ℚ)≤S.b := Nat.cast_nonneg _
    have price' : S.a*3^e ≤ 38*d*S.b := by
      exact_mod_cast (show (S.a:ℚ)*3^e ≤ 38*(d:ℚ)*S.b by rw [←scale]; exact mul_le_mul_of_nonneg_right price bnn)
    have msmall : m<38*d := (Nat.mul_lt_mul_right pb).mp (lt_of_lt_of_le small price')
    have eq : (2:ℚ)^0*((y.ter-1)+(0:ℕ))=m := by rw [hm]; ring
    have residue := gate_residue gate eq
    simp only [zero_add,pow_zero,mul_one] at residue
    rw [modulus] at residue
    have adm : (d=1 ∧ m%9=1) ∨ (d=9 ∧ m%81=8) := by
      rcases kind with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Or.inl ⟨rfl,by simpa using residue⟩
      · exact Or.inr ⟨rfl,by norm_num at residue; exact residue⟩
    exact ⟨m, S.a*3^e, S.b,hm,pb,by exact_mod_cast scale,
      integer_table adm msmall price' neg phase⟩
  · have le' : i ≤ j := by omega
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le le'
    obtain ⟨p,e,pp,lim,phase,_,scale,frac⟩ := surplus_zero hq qp bin ter slope unit join
    have price' : 3^(l+e) ≤ 38*d*2^l := by
      exact_mod_cast (show (3:ℚ)^(l+e) ≤ 38*(d:ℚ)*2^l by rw [←scale]; exact mul_le_mul_of_nonneg_right price (by positivity))
    have cap : 3^e ≤ 38*d := by
      have t : 2^l ≤ 3^l := Nat.pow_le_pow_left (by decide) _
      rw [pow_add,mul_comm (3^l)] at price'
      exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul_left _ t).trans price') (by positivity)
    have cap' : 38*d ≤ 342 := by rcases kind with h|h <;> omega
    have pmax := lim.trans ((Nat.pow_le_pow_left (by decide : 2 ≤ 3) e).trans (cap.trans cap'))
    have eq : (2:ℚ)^l*((y.ter-1)+p)=(3^(l+e):ℕ) := by
      rw [frac]; push_cast; linear_combination scale
    have residue := gate_residue gate eq
    rw [modulus] at residue
    exact (fractional_table kind (by omega) pp pmax price' residue phase).elim

/-- At the mixed clock-two interval germ, every admissible first gate costing at
most 38 has helper slope at least two and one of the finite classified germs. -/
theorem zero_gate_classified {q : ℤ} (hq : q%2=1) (qp : 0<q) {s y : State} {d : ℕ}
    (bin : s.bin=0) (ter : s.ter=1) (slope : s.slope=1)
    (meet : Meet q s y)
    (gate : (d=1 ∧ ThreeIntegral ((y.ter-2)/9)) ∨ (d=9 ∧ ThreeIntegral ((y.ter-9)/81)))
    (price : y.slope ≤ 38*(d:ℚ)) :
    2 ≤ y.slope/d ∧ Classified (if d=1 then y.ter-1 else y.ter/9) (y.slope/d) := by
  have a : ∃ f res : ℕ, ((d=1 ∧ res=1) ∨ (d=9 ∧ res=8)) ∧ 3^f=9*d ∧
      ThreeIntegral ((y.ter-1-res)/(3:ℚ)^f) := by
    rcases gate with ⟨rfl,g⟩|⟨rfl,g⟩
    · refine ⟨2,1,Or.inl ⟨rfl,rfl⟩,rfl,?_⟩
      convert g using 1; norm_num; ring
    · refine ⟨4,8,Or.inr ⟨rfl,rfl⟩,rfl,?_⟩
      convert g using 1; norm_num; ring
  obtain ⟨f,res,kind,modulus,unit⟩ := a
  obtain ⟨m,a,b,hm,pb,scale,entry⟩ := contact_entry hq qp bin ter slope meet kind modulus unit price
  have dpos : 0<d := by rcases kind with h|h <;> omega
  have dnonzero : (d:ℚ)≠0 := by positivity
  have eq : (y.slope/d)*(d*b:ℕ)=a := by push_cast; field_simp; exact scale
  have classed := listed_bounds_and_classified dpos pb eq entry
  simpa only [hm,add_sub_cancel_right,helper] using classed

end CollatzConjecture.MixedZeroAlignment

#print axioms CollatzConjecture.AstraZeroTable.integer_table
#print axioms CollatzConjecture.AstraZeroTable.fractional_table
#print axioms CollatzConjecture.MixedZeroAlignment.zero_gate_classified
