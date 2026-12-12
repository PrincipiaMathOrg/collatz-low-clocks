import Collatz.Community.Ledger.OriginalEarlyPairResidualTest

/-! # Shortening an upstream inverse on a shared 328-step block

On a fixed subprogression, both the child and the parent move by integer
multiples of the usual physical stride. Its late-clock estimate applies to
the parent at the same time as the full upper exclusion on the child.
-/
namespace CollatzConjecture.OriginalEarlyPairInverseClock
open Filter Finset Function
open OriginalTransientUpperBankCore (A Q)
open OriginalSinglePairReduction (upper)
open OriginalTwelveJointResidual (NoUpper)
open OriginalRowZeroLateCount (bad)
open OriginalRowZeroTwelveShortPath (accepts)
open WidePaidEnumeration (count)
open WidePaidProgression (stride)
open WidePaidResidues (prefixLength eligible mem_of_survival)
open WidePaidLongCount (triples)
open private size_of_band visitors from Collatz.Community.Ledger.OriginalRowZeroLateCount
open private last_point envelope from Collatz.Community.Ledger.LastAffordableCertificate
open private transient free from Collatz.Community.Ledger.OriginalRepeatingMeetingResidual
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option exponentiation.threshold 1800

/-- The source of a shortened arrival can differ from that of the original. -/
def PaidAt (P x h : ℕ) := ∃ y j, 0 < y ∧ 196609*y ≤ P ∧ j ≤ h ∧ T^[j] y=x

abbrev Hit (P h : ℕ) := PaidAt P (upper P) h

private theorem shorten {m X N t : ℕ} (hm : 33 ≤ m) (ht : t < N)
    (large : 2^(1000*m) ≤ X+stride m*t) (out : t∉bad m X N) :
    Hit (X+stride m*t) (2000*m) → Hit (X+stride m*t) (100*m) := by
  let B:=X+stride m*t
  have bp : 0 < B := (by positivity : 0 < (2:ℕ)^(1000*m)).trans_le large
  rintro ⟨y,j,yp,fee,clock,hit⟩
  have path : ∃ z i : ℕ, 0 < z ∧ z ≤ B/196609 ∧ i ≤ 2000*m ∧ T^[i] z=9*B-1 :=
    ⟨y,j,yp,(Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.mul_comm y] using fee),clock,hit⟩
  obtain ⟨z,i,zp,paid,time,arrive,band,high⟩:=last_point (by omega : B/196609 < 9*B-1) path
  by_cases early : i ≤ 100*m
  · have price:=(Nat.le_div_iff_mul_le (by decide : 0 < 196609)).mp paid
    exact ⟨z,i,zp,by simpa only [Nat.mul_comm z] using price,early,arrive⟩
  · exact (out (OriginalRowZeroLateCount.mem_of_last_time hm ht zp (by omega) large time paid arrive band high
      (fun small safe=>envelope zp i small safe))).elim

/-- A lower arrival enters the same rotation estimate at the translated
parent B+1 and with two additional ternary powers. -/
private theorem lower_mem {m P N t y j : ℕ} (hm : 33 ≤ m) (ht : t < N)
    (late : 100*m < j) (clock : j ≤ 1500*m) (yp : 0 < y) :
    let B:=P+stride m*t
    2^(1000*m) ≤ B → y ≤ B/196609 → T^[j] y=B → 2*(B/196609)+1 ≤ 3*y →
    (∀ i, 0 < i → i ≤ j → B/196609 < T^[i] y) → t∈bad m (P+1) N := by
  classical
  intro B large cheap hit band high
  have paid : 196609*y ≤ B := by simpa only [Nat.mul_comm y] using (Nat.le_div_iff_mul_le (by decide : 0 < 196609)).mp cheap
  have safe (i : ℕ) (hi : i ≤ j) : y ≤ T^[i] y := by
    cases i with
    | zero => rfl
    | succ i => exact cheap.trans (high (i+1) (by omega) hi).le
  obtain ⟨size,clock2⟩:=size_of_band hm large band
  have jy : j ≤ y := (by omega : j ≤ 2000*m).trans clock2
  obtain ⟨a,aj,lo,hi⟩:=envelope yp j jy safe
  rw [hit] at lo hi
  have bp : 0 < B := yp.trans_le ((Nat.le_mul_of_pos_left _ (by decide : 0 < 196609)).trans paid)
  have slo : 2^j ≤ 3^a := Nat.le_of_mul_le_mul_right
    (hi.trans (Nat.mul_le_mul_left _ (by omega : y+j ≤ B))) bp
  have sup : 3^a ≤ (2*196609)*2^j := by
    apply Nat.le_of_mul_le_mul_right _ yp
    exact lo.trans ((Nat.mul_le_mul_left (2^j) (by omega : B ≤ 2*196609*y)).trans_eq (by ring))
  have s3 : 3^(a+2)=9*3^a := by rw [pow_add];ring
  have smin : 2^j ≤ 3^(a+2) := slo.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have smax : 3^(a+2) ≤ (20*196609)*2^j := by rw [s3];omega
  let Z:=9*OriginalRowZeroLateCount.parent m (P+1) t-1
  have form : Z=9*B+8 := by dsimp only [Z,OriginalRowZeroLateCount.parent,B];omega
  have bot : 3^(a+2)*y ≤ 2^j*Z := calc
    _ = 9*(3^a*y) := by rw [s3];ring
    _ ≤ 9*(2^j*B) := Nat.mul_le_mul_left _ lo
    _ ≤ _ := by rw [form];nlinarith only [Nat.zero_le (8*2^j)]
  have top : 2^j*Z ≤ 3^(a+2)*(y+j+1) := calc
    _ = 9*(2^j*B)+8*2^j := by rw [form];ring
    _ ≤ 9*(3^a*(y+j))+8*3^a := Nat.add_le_add (Nat.mul_le_mul_left _ hi) (Nat.mul_le_mul_left _ slo)
    _ ≤ _ := by rw [s3];nlinarith only [Nat.zero_le (3^a)]
  let d:=(2^j*Z)/3^(a+2)-y
  have low : y ≤ (2^j*Z)/3^(a+2) := (Nat.le_div_iff_mul_le (by positivity)).mpr ((Nat.mul_comm ..).le.trans bot)
  have up : (2^j*Z)/3^(a+2) ≤ y+j+1 := Nat.le_of_mul_le_mul_left ((Nat.mul_div_le ..).trans top) (by positivity)
  let k:=prefixLength (1000*m)
  have fits : 10*k ≤ 1000*m := WidePaidResidues.prefix_fits (by omega)
  have tern : 3^k ≤ 2^(2*k) := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
  have res:=mem_of_survival (tern.trans ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 2*k ≤ 200*m)).trans size)) (safe k (by omega))
  apply mem_biUnion.mpr
  refine ⟨(j,a+2,d),?_,?_⟩
  · exact mem_product.mpr ⟨mem_range.mpr (show j < 2*(1000*m)+1 by omega),
      mem_product.mpr ⟨mem_range.mpr (show a+2 < 2*(1000*m)+1 by omega),
        mem_range.mpr (show d < 2*(1000*m)+1 by dsimp only [d];omega)⟩⟩
  · exact mem_filter.mpr ⟨mem_range.mpr ht,⟨late,by omega,smin,smax⟩,y,res,by change (2^j*Z)/3^(a+2)=y+d;dsimp only [d];omega⟩

private theorem shorten_lower {m X N t : ℕ} (hm : 33 ≤ m) (ht : t < N)
    (large : 2^(1000*m) ≤ X+stride m*t) (out : t∉bad m (X+1) N) :
    let B:=X+stride m*t
    PaidAt B B (1500*m) → PaidAt B B (100*m) := by
  intro B
  have bp : 0 < B := (by positivity : 0 < (2:ℕ)^(1000*m)).trans_le large
  rintro ⟨y,j,yp,fee,clock,hit⟩
  have path : ∃ z i : ℕ, 0 < z ∧ z ≤ B/196609 ∧ i ≤ 1500*m ∧ T^[i] z=B :=
    ⟨y,j,yp,(Nat.le_div_iff_mul_le (by decide)).mpr (by simpa only [Nat.mul_comm y] using fee),clock,hit⟩
  obtain ⟨z,i,zp,paid,time,arrive,band,high⟩:=last_point (by omega : B/196609 < B) path
  by_cases early : i ≤ 100*m
  · have price:=(Nat.le_div_iff_mul_le (by decide : 0 < 196609)).mp paid
    exact ⟨z,i,zp,by simpa only [Nat.mul_comm z] using price,early,arrive⟩
  · exact (out (lower_mem hm ht (by omega) time zp large paid arrive band high)).elim

private theorem preimage {N s : ℕ} (pos : 0 < s) (bad : Finset ℕ) :
    ((range N).filter (fun t=>s*t∈bad)).card ≤ bad.card := by
  apply card_le_card_of_injOn (fun t=>s*t)
  · intro t inside;exact (mem_filter.mp inside).2
  · intro t _ v _ equal;exact Nat.eq_of_mul_eq_mul_left pos equal

private theorem select {N a b : ℕ} (ap : 0 < a) (bp : 0 < b) (large : 4*a ≤ N)
    (first second : Finset ℕ) (small : 4*a*first.card ≤ N) (later : 4*a*second.card ≤ N) :
    ∃ t, a*t < N ∧ t < N ∧ a*t∉first ∧ b*t∉second := by
  classical
  let k:=N/a
  let lower:=(range k).filter (fun t=>a*t∈first)
  let upper:=(range k).filter (fun t=>b*t∈second)
  have unionBound : (lower ∪ upper).card ≤ first.card+second.card :=
    (card_union_le ..).trans (Nat.add_le_add (preimage ap first) (preimage bp second))
  have kpos : 0 < k := Nat.div_pos (by omega) ap
  have under : a*k ≤ N := Nat.mul_div_le ..
  have top : N < a*(k+1) := (Nat.div_lt_iff_lt_mul ap).mp (show N/a < k+1 from by omega) |>.trans_eq (Nat.mul_comm ..)
  have less : first.card+second.card < k := by
    by_contra! ge
    have scaled:=Nat.mul_le_mul_left (4*a) ge
    rw [Nat.mul_add] at scaled
    have pa : a ≤ a*k := Nat.le_mul_of_pos_right _ kpos
    rw [Nat.mul_add,Nat.mul_one] at top
    rw [Nat.mul_assoc] at scaled
    omega
  obtain ⟨t,within,out⟩ : ∃ t∈range k, t∉lower ∪ upper := by
    by_contra! all
    have sub : range k⊆lower ∪ upper := fun t hi=>all t hi
    have cap := card_le_card sub
    rw [card_range] at cap
    omega
  have tk:=mem_range.mp within
  have source:=(Nat.mul_lt_mul_of_pos_left tk ap).trans_le under
  refine ⟨t,source,(Nat.le_mul_of_pos_left _ ap).trans_lt source,?_,?_⟩
  · intro hit;exact out (mem_union_left _ (mem_filter.mpr ⟨within,hit⟩))
  · intro hit;exact out (mem_union_right _ (mem_filter.mpr ⟨within,hit⟩))

/-- The same index supplies the child's full upper exclusion and a short
last-affordable suffix for every full historical upper hit at the parent. -/
def Select (m : ℕ) := ∀ X P : ℕ, 2^(1000*m) ≤ X → X≡10 [MOD 3^(10*m-1)] → 2^(1000*m) ≤ P →
  ∃ t, A*t < count m ∧ NoUpper (X+stride m*(A*t)) (2000*m) ∧
    (Hit (P+stride m*(Q*t)) (2000*m) → Hit (P+stride m*(Q*t)) (100*m)) ∧
    (let B:=P+stride m*(Q*t); PaidAt B B (1500*m) → PaidAt B B (100*m))

theorem together (cz : WidePaidDiophantine.CZRational23) : ∀ᶠ m in atTop, Select m := by
  let K:=8*A*Q
  obtain ⟨stage,late⟩:=OriginalRowZeroLateCount.late_count cz K
  filter_upwards [eventually_ge_atTop (max 33 stage),OriginalTransientShortPath.scaled 10 89 K
      (by decide) (by decide) (by decide) transient free] with m since short
  have hm : 33 ≤ m := (Nat.le_max_left ..).trans since
  have ready := late m ((Nat.le_max_right ..).trans since)
  intro X P xbig near pbig
  have xpos : 0 < X := (by positivity : 0 < (2:ℕ)^(1000*m)).trans_le xbig
  have ppos : 0 < P := (by positivity : 0 < (2:ℕ)^(1000*m)).trans_le pbig
  let N:=count m
  have countRoom : 2^(200*m) ≤ N := WidePaidEnumeration.count_lower (by omega)
  have larger : 4*A ≤ N := (show 4*A=2^330 by decide +kernel).le.trans
    ((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 330 ≤ 200*m)).trans countRoom)
  let child:=accepts m X ∪ bad m X N
  let parent:=bad m P (Q*N) ∪ bad m (P+1) (Q*N)
  have early:=short X xbig near
  have childLate:=ready X N xpos countRoom
  have pLate:=ready P (Q*N) ppos (countRoom.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have pLate2:=ready (P+1) (Q*N) (by omega) (countRoom.trans (Nat.le_mul_of_pos_left _ (by positivity)))
  have first : 4*A*child.card ≤ N := by
    have sumSize := Nat.mul_le_mul_left (4*A) (card_union_le (accepts m X) (bad m X N))
    have a : 8*A*(accepts m X).card ≤ N := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity : 0 < Q))).trans early
    have b : 8*A*(bad m X N).card ≤ N := (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by positivity : 0 < Q))).trans childLate
    change (4*A)*child.card ≤ (4*A)*((accepts m X).card+(bad m X N).card) at sumSize
    rw [Nat.mul_add] at sumSize
    rw [show 8*A=2*(4*A) by ring,Nat.mul_assoc] at a b
    omega
  have second : 4*A*parent.card ≤ N := by
    have cost (f : Finset ℕ) (h : K*f.card ≤ Q*N) : 8*A*f.card ≤ N := by
      apply Nat.le_of_mul_le_mul_left (c:=Q) _ (by positivity)
      rw [show Q*(8*A*f.card)=K*f.card by dsimp only [K];ring]
      exact h
    have a:=cost _ pLate
    have b:=cost _ pLate2
    have sumSize:=Nat.mul_le_mul_left (4*A) (card_union_le (bad m P (Q*N)) (bad m (P+1) (Q*N)))
    change (4*A)*parent.card ≤ (4*A)*((bad m P (Q*N)).card+(bad m (P+1) (Q*N)).card) at sumSize
    rw [Nat.mul_add] at sumSize
    rw [show 8*A=2*(4*A) by ring,Nat.mul_assoc] at a b
    omega
  obtain ⟨t,childRange,under,childFree,parentFree⟩:=select (by positivity : 0 < A) (by positivity : 0 < Q) larger child parent first second
  have child1 : A*t∉accepts m X := fun h=>childFree (mem_union_left _ h)
  have child2 : A*t∉bad m X N := fun h=>childFree (mem_union_right _ h)
  have clear1 : NoUpper (X+stride m*(A*t)) (2000*m) := OriginalUpperWindowDensity.success_of_avoids (A:=fun _=>X) (t:=A*t) hm childRange
    (xbig.trans (Nat.le_add_right ..)) child1 child2
  have index : Q*t < Q*N := Nat.mul_lt_mul_of_pos_left under (by positivity)
  have bound : 2^(1000*m) ≤ P+stride m*(Q*t) := pbig.trans (Nat.le_add_right ..)
  exact ⟨t,childRange,clear1,shorten hm index bound (fun h=>parentFree (mem_union_left _ h)),
    shorten_lower hm index bound (fun h=>parentFree (mem_union_right _ h))⟩

#print axioms together
end CollatzConjecture.OriginalEarlyPairInverseClock
