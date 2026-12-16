import Collatz.Community.Ledger.OriginalSignedWallFixedCenterRigidity
import Collatz.Community.Ledger.OriginalSignedWallTerminalExit
import Collatz.Community.Ledger.OriginalSignedWallTerminalPrecision

/-! # Unique guarded ordinary matches after the crossed terminal exit

The two signed exits enter the same 76-cycle after ten and thirty-four
steps. Its period removes the drift from the odd-step count. The new
integer mass is 1 modulo 3 for every parent, so agreement of a single
ordinary endpoint forces the corrected counts, clocks, arms and parents
to agree. A literal original call has only one further possible clock. -/
namespace CollatzConjecture.OriginalSignedWallExitRigidity

open Function
open OriginalSignedWallTerminalExit (Exit mass)
open OriginalSignedWallIteration (ExactChain)
open OriginalSignedWallMatchingPaths (arm)
open OriginalSignedWallFixedCenterCycle (bit)
open private val from Collatz.Community.Ledger.OriginalReturnClockBarrier
local notation "T" => shortcutStep

private abbrev D : ℕ := 148638724176771
private abbrev K : ℕ := 31958592617504131
private def start (a : Bool) : ℕ := if a then 9*K+D else K
private def mag (x : ℕ) := if x%2=0 then x/2 else (3*x-D)/2
private def center (a : Bool) (i : ℕ) := mag^[i] (start a)
private def count (a : Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => count a i+center a i%2

private def entry (a : Bool) : ℕ := if a then 34 else 10
private def key (a : Bool) (i : ℕ) : ℕ :=
  if i<entry a then 76+10*bit a+i else (i+38*bit a)%76
private def next (n : ℕ) :=
  if n<76 then (n+1)%76 else if n=85 then 10 else if n=119 then 72 else n+1
private def score (a : Bool) (i : ℕ) : ℤ := 19*((count a i+2*bit a : ℕ):ℤ)-12*i
private def advance (v : ℕ×ℤ) : ℕ×ℤ := (mag v.1,v.2+19*((v.1%2 : ℕ):ℤ)-12)
private def track : ℕ → ℕ×ℤ → List (ℕ×ℤ)
  | 0, _ => []
  | n+1, v => v :: track n (advance v)
private def rows := track 76 (31960525834665603,0) ++
  track 10 (start false,0) ++ track 34 (start true,38)
private def row (i : ℕ) : ℕ×ℤ := rows[i]!
private def residues := rows.map (fun s=>s.1%16384)

private theorem key_bound (a : Bool) (i : ℕ) : key a i<120 := by
  unfold key
  split <;> rename_i h
  · cases a <;> simp [bit,entry] at * <;> omega
  · exact (Nat.mod_lt _ (by decide : 0<76)).trans (by decide)

private theorem key_next (a : Bool) (i : ℕ) : key a (i+1)=next (key a i) := by
  by_cases early : i<entry a
  · cases a <;> simp [entry] at early <;> interval_cases i <;> decide +kernel
  · have late : ¬i+1<entry a := by omega
    have lim:=Nat.mod_lt (i+38*bit a) (by decide : 0<76)
    simp only [key,ite_eq_right early,ite_eq_right late,next,ite_eq_left lim,Nat.mod_add_mod]
    congr 1
    omega

private def Good (k : ℕ) : Prop := row (next k)=advance (row k) ∧ D≤(row k).1 ∧
  residues.idxOf ((row k).1%16384)=k ∧
  (let v:=(9*(row k).1+D)%16384; v∈residues →
    (k=76 ∧ residues.idxOf v=86) ∨ (k=115 ∧ residues.idxOf v=29))
private instance (k : ℕ) : Decidable (Good k) := by unfold Good;infer_instance

set_option maxRecDepth 22000 in
set_option maxHeartbeats 3500000 in
private theorem table : (List.range 120).all (fun k=>decide (Good k))=true := by decide +kernel

private theorem good {k : ℕ} (lt : k<120) : Good k :=
  of_decide_eq_true (List.all_eq_true.mp table _ (List.mem_range.mpr lt))

private theorem signed_step (a : Bool) (i : ℕ) : center a (i+1)=mag (center a i) :=
  iterate_succ_apply' _ _ _

private theorem signed_row (a : Bool) (i : ℕ) : (center a i,score a i)=row (key a i) := by
  induction i with
  | zero => cases a <;> decide +kernel
  | succ i ih =>
    rw [key_next,(good (key_bound a i)).1,←ih,signed_step]
    have gain : score a (i+1)=score a i+19*((center a i%2 : ℕ):ℤ)-12 := by
      simp only [score,count,Nat.cast_add,Nat.cast_one];ring
    rw [gain];rfl

private theorem read {a b : Bool} {i j : ℕ} (hm : center a i ≡ center b j [MOD 16384]) :
    key a i=key b j := by
  have left : center a i=(row (key a i)).1 := congrArg Prod.fst (signed_row a i)
  have right : center b j=(row (key b j)).1 := congrArg Prod.fst (signed_row b j)
  change center a i%16384=center b j%16384 at hm
  rw [left,right] at hm
  exact (good (key_bound a i)).2.2.1.symm.trans ((congrArg residues.idxOf hm).trans (good (key_bound b j)).2.2.1)

private theorem key_arm {a b : Bool} {i : ℕ} (eq : key a i=key b i) : a=b := by
  cases a <;> cases b <;> simp [key,entry,bit] at * <;> split_ifs at eq <;> omega

private theorem position {X d w i : ℕ} (a : Bool) (pos : 0<X) (mx : mass X=2^d*w) (room : i≤d) :
    D*T^[i] (arm a X)+center a i=2^(d-i)*(3^(count a i+2*bit a)*w) := by
  have start' : D*arm a X+center a 0=2^d*(3^(2*bit a)*w) := by
    cases a with
    | false => change mass X=2^d*(1*w);simpa only [Nat.one_mul] using mx
    | true =>
      change D*(9*X-1)+(9*K+D)=2^d*(9*w)
      calc _=D*(9*X-1+1)+9*K := by ring
           _=9*mass X := by rw [show 9*X-1+1=9*X by omega];dsimp only [mass,D,K];ring
           _=_ := by rw [mx];ring
  have safe (k : ℕ) : D≤3*center a k := by
    have rowEq : center a k=(row (key a k)).1 := congrArg Prod.fst (signed_row a k)
    exact ((good (key_bound a k)).2.1.trans_eq rowEq.symm).trans (Nat.le_mul_of_pos_left _ (by decide))
  have path:=OriginalSignedWallShadowArithmetic.word (center a) (count a) (by decide : D%2=1) safe
    rfl (fun k=>(signed_step a k).trans rfl) (fun _=>rfl) start' room
  simpa only [pow_add,Nat.mul_assoc] using path

private theorem shadow {X d w i : ℕ} (a : Bool) (pos : 0<X) (mx : mass X=2^d*w) (room : i+14≤d) :
    D*T^[i] (arm a X)+center a i ≡ 0 [MOD 16384] := by
  rw [position a pos mx (by omega : i≤d)]
  exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 14≤d-i)) _)

private theorem unit {X d w : ℕ} (mx : mass X=2^d*w) : ¬3∣w := by
  intro bad
  have d3 : 3∣mass X := mx ▸ dvd_mul_of_dvd_right bad _
  have z:=Nat.mod_eq_zero_of_dvd d3
  have u:=OriginalSignedWallTerminalExit.mass_mod_three X
  omega

private theorem ternary {p q w v : ℕ} (uw : ¬3∣w) (uv : ¬3∣v) (eq : 3^p*w=3^q*v) : p=q ∧ w=v := by
  have cost (n z : ℕ) (nz : ¬3∣z) : (3^n*z).factorization 3=n := by
    have notZero : z≠0 := fun e=>nz (e ▸ dvd_zero _)
    rw [Nat.factorization_mul (by positivity) notZero,Finsupp.add_apply,
      Nat.factorization_pow_self (by decide : Nat.Prime 3),Nat.factorization_eq_zero_of_not_dvd nz,Nat.add_zero]
  have same := (cost p w uw).symm.trans ((congrArg (fun z:ℕ=>z.factorization 3) eq).trans (cost q v uv))
  exact ⟨same,Nat.eq_of_mul_eq_mul_left (by positivity : 0<(3:ℕ)^q) (same ▸ eq)⟩

/-- A single coincident endpoint inside the two independent guarded
windows forces equality of its positive source parents, arms and clocks. -/
theorem guarded_hit_iff {X Y i j : ℕ} {a b : Bool} (xp : 0<X) (yp : 0<Y)
    (hi : i+14≤(mass X).factorization 2) (hj : j+14≤(mass Y).factorization 2) :
    T^[i] (arm a X)=T^[j] (arm b Y) ↔ X=Y ∧ a=b ∧ i=j := by
  refine ⟨fun hit=>?_,?_⟩
  · obtain ⟨d,w,ow,mx⟩:=Nat.exists_eq_two_pow_mul_odd (by dsimp only [mass];omega : mass X≠0)
    obtain ⟨e,v,ov,my⟩:=Nat.exists_eq_two_pow_mul_odd (by dsimp only [mass];omega : mass Y≠0)
    have dx:=val ow mx
    have ey:=val ov my
    have xl:=shadow a xp mx (by omega : i+14≤d)
    have yr:=shadow b yp my (by omega : j+14≤e)
    rw [hit] at xl
    have keys:=read (Nat.ModEq.add_left_cancel' _ (xl.trans yr.symm))
    have rowsEq := (signed_row a i).trans ((congrArg row keys).trans (signed_row b j).symm)
    have numer : center a i=center b j := congrArg Prod.fst rowsEq
    have charges : score a i=score b j := congrArg Prod.snd rowsEq
    have L:=position a xp mx (by omega : i≤d)
    have R:=position b yp my (by omega : j≤e)
    rw [hit,numer] at L
    obtain ⟨depth,oddMass⟩:=OriginalSignedWallShadowArithmetic.strip ow ov (L.symm.trans R)
    obtain ⟨oddCount,cofactor⟩:=ternary (unit mx) (unit my) oddMass
    unfold score at charges
    rw [oddCount] at charges
    have time : i=j := by omega
    have height : d=e := by omega
    have money : mass X=mass Y := by rw [mx,my,height,cofactor]
    have equal : X=Y := Nat.eq_of_mul_eq_mul_left (by decide : 0<D) (Nat.add_right_cancel money)
    exact ⟨equal,key_arm (time ▸ keys),time⟩
  · rintro ⟨rfl,rfl,rfl⟩;rfl

private theorem affine_keys {a b : Bool} {i j : ℕ} (near : center b j ≡ 9*center a i+D [MOD 16384]) :
    ((key a i=76 ∧ key b j=86) ∨ (key a i=115 ∧ key b j=29)) ∧ center b j=9*center a i+D := by
  have left : center a i=(row (key a i)).1 := congrArg Prod.fst (signed_row a i)
  have right : center b j=(row (key b j)).1 := congrArg Prod.fst (signed_row b j)
  change center b j%16384=(9*center a i+D)%16384 at near
  rw [left,right] at near
  have matchRow := (good (key_bound b j)).2.2.1
  have member : (row (key b j)).1%16384∈residues := by
    have lim : key b j<rows.length := (show rows.length=120 by decide +kernel) ▸ key_bound b j
    apply List.mem_map_of_mem
    unfold row
    rw [getElem!_pos rows _ lim];exact List.getElem_mem lim
  have choices:=(good (key_bound a i)).2.2.2 (near ▸ member)
  change (key a i=76 ∧ residues.idxOf _=86) ∨ (key a i=115 ∧ residues.idxOf _=29) at choices
  rw [←near,matchRow] at choices
  refine ⟨choices,?_⟩
  rw [left,right]
  rcases choices with ⟨h,k⟩|⟨h,k⟩ <;> rw [h,k] <;> decide +kernel

/-- An original affine relation in the guarded window occurs only in
the original order at zero, or in reversed order at a common clock 29. -/
theorem literal_cases {X i j : ℕ} {a b : Bool} (pos : 0<X)
    (hi : i+14≤(mass X).factorization 2) (hj : j+14≤(mass X).factorization 2)
    (hit : T^[j] (arm b X)+1=9*T^[i] (arm a X)) :
    (a=false ∧ i=0 ∧ b=true ∧ j=0) ∨ (a=true ∧ i=29 ∧ b=false ∧ j=29) := by
  obtain ⟨d,w,odd,mx⟩:=Nat.exists_eq_two_pow_mul_odd (by dsimp only [mass];omega : mass X≠0)
  have dx:=val odd mx
  have l:=shadow a pos mx (by omega : i+14≤d)
  have r:=shadow b pos mx (by omega : j+14≤d)
  have near : center b j ≡ 9*center a i+D [MOD 16384] := by
    apply Nat.ModEq.add_left_cancel' (D*T^[j] (arm b X))
    rw [show D*T^[j] (arm b X)+(9*center a i+D)=9*(D*T^[i] (arm a X)+center a i) by
      calc _=D*(T^[j] (arm b X)+1)+9*center a i := by ring
           _=_ := by rw [hit];ring]
    exact r.trans (l.mul_left 9).symm
  obtain ⟨forms,numer⟩:=affine_keys near
  have lpos:=position a pos mx (by omega : i≤d)
  have rpos:=position b pos mx (by omega : j≤d)
  have equal : 2^(d-j)*(3^(count b j+2*bit b)*w)=2^(d-i)*(3^((count a i+2*bit a)+2)*w) := calc
    _=D*(T^[j] (arm b X)+1)+9*center a i := by rw [←rpos,numer];ring
    _=9*(D*T^[i] (arm a X)+center a i) := by rw [hit];ring
    _=_ := by rw [lpos,pow_add (3:ℕ) (count a i+2*bit a) 2];ring
  have depth:=(OriginalSignedWallShadowArithmetic.strip odd odd equal).1
  have time : i=j := by omega
  subst j
  cases a <;> cases b <;> simp [key,entry,bit] at forms ⊢ <;> split_ifs at forms <;> omega

/-- The exact affine value of the smaller endpoint at the reversed return. -/
theorem reversed_mass {X : ℕ} (pos : 0<X) (hi : 29+14≤(mass X).factorization 2) :
    2^29*T^[29] (9*X-1)=3^19*X+1355769307 := by
  obtain ⟨d,w,odd,mx⟩:=Nat.exists_eq_two_pow_mul_odd (by dsimp only [mass];omega : mass X≠0)
  have dx:=val odd mx
  have p:=position true pos mx (by omega : 29≤d)
  rw [show center true 29=68811179918805540 by decide +kernel,
    show count true 29+2*bit true=19 by decide +kernel] at p
  change D*T^[29] (9*X-1)+68811179918805540=2^(d-29)*(3^19*w) at p
  have big : 2^29*(D*T^[29] (9*X-1)+68811179918805540)=3^19*mass X := calc
    _=2^29*(2^(d-29)*(3^19*w)) := congrArg (2^29 * ·) p
    _=3^19*(2^d*w) := by rw [←Nat.mul_assoc,←pow_add,show 29+(d-29)=d by omega];ring
    _=_ := by rw [mx]
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<D)
  apply Nat.add_right_cancel (m:=2^29*68811179918805540)
  calc _=2^29*(D*T^[29] (9*X-1)+68811179918805540) := by ring
       _=3^19*mass X := big
       _=_ := by dsimp only [D,mass];ring

/-- At the sole noninitial return the putative child exceeds its own
source, independently of the source's smallness or sparse membership. -/
theorem reverse_larger {X : ℕ} (pos : 0<X) (hi : 29+14≤(mass X).factorization 2) :
    X<T^[29] (9*X-1) := by
  apply Nat.lt_of_mul_lt_mul_left (a:=2^29)
  rw [reversed_mass pos hi]
  exact (Nat.mul_le_mul_right X (by decide : (2:ℕ)^29≤3^19)).trans_lt
    (Nat.lt_add_of_pos_right (by decide : 0<1355769307))

/-- No strictly smaller positive target can be reached as a literal
original pair from the exit parent in either orientation through 32+38k
steps, with the two clocks independent and no target address required. -/
theorem no_smaller {d k w B C Z Y X i j : ℕ} (chain : ExactChain d k w B C Z) (exit : Exit Z Y)
    (xp : 0<X) (smaller : X<Y) (hi : i≤32+38*k) (hj : j≤32+38*k) :
    ¬((T^[i] Y=X ∧ T^[j] (9*Y-1)=9*X-1) ∨ (T^[i] Y=9*X-1 ∧ T^[j] (9*Y-1)=X)) := by
  have prec:=exit.binary.trans (congrArg (30+·) (OriginalSignedWallTerminalPrecision.terminal chain))
  have left : i+14≤(mass Y).factorization 2 := by omega
  have right : j+14≤(mass Y).factorization 2 := by omega
  rintro (⟨lo,up⟩|⟨lo,up⟩)
  · have sign:=literal_cases (a:=false) (b:=true) exit.positive left right (by omega : T^[j] (9*Y-1)+1=9*T^[i] Y)
    rcases sign with ⟨_,rfl,_,_⟩|⟨h,_,_,_⟩
    · change Y=X at lo;omega
    · exact Bool.noConfusion h
  · have sign:=literal_cases (a:=true) (b:=false) exit.positive right left (by omega : T^[i] Y+1=9*T^[j] (9*Y-1))
    rcases sign with ⟨h,_,_,_⟩|⟨_,rfl,_,_⟩
    · exact Bool.noConfusion h
    · exact smaller.not_ge (up ▸ (reverse_larger exit.positive right).le)

#print axioms guarded_hit_iff
#print axioms literal_cases
#print axioms no_smaller
end CollatzConjecture.OriginalSignedWallExitRigidity
