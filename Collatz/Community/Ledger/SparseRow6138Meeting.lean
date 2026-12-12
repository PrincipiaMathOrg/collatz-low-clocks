import Collatz.Community.Ledger.TriplingMersenneSupport
import Collatz.Community.Ledger.TowerSecondWindowEndpoint
import Collatz.Community.Ledger.OneFamilySparseNeverDrops

/-!
# Unbounded first synchronized meetings on paper request 6138

Sixteen shortcut steps take the two original arms into odd towers with a
common height and crest ratio three. Two more steps after the towers give
their first synchronized meeting at the indicated residue. The cofactor 329
realizes this construction on actual sparse parents at every height
9+162m, including the initial row at m=0, through the original inclusive source horizon.
-/

namespace CollatzConjecture.SparseRow6138Meeting

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open TriplingProfile214ThickOriginalS (T odd_run_endpoint odd_run_survives even_step odd_step worst_halvings)
open private readRows unpack from Collatz.Community.Ledger.TriplingMersenneSupport

/-- The paper's zero-based request 6138, in physical-parent coordinates. -/
def row : RequestRay := ⟨673791,497664,408866698,301989888⟩

private def decode (r : ℕ × ℕ × String) := readRows r.1 r.2.1 (unpack r.2.2)

private theorem row_count (c p b : ℕ) : (readRows c p b).length=c := by
  induction c generalizing p b with
  | zero => rfl
  | succ c ih => simp only [readRows,List.length_cons,ih]

private theorem decoded_count (l : List (ℕ × ℕ × String)) :
    (l.flatMap decode).length=(l.map Prod.fst).sum := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,ih,decode,row_count]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem row_at : paperRequests[6138]?=some row := by
  let c := chunks[95]!
  have i : 95<chunks.length := by decide +kernel
  have split : chunks=chunks.take 95 ++ c::chunks.drop 96 := by
    dsimp only [c]
    rw [getElem!_pos chunks 95 i,←List.drop_eq_getElem_cons i,List.take_append_drop]
  have sz : ((chunks.take 95).flatMap decode).length=6080 :=
    (decoded_count _).trans (by decide +kernel)
  have len : (decode c).length=64 := (row_count _ _ _).trans (by decide +kernel)
  have entry : (decode c)[56]?=some row := by decide +kernel
  change (initialRequests ++ chunks.flatMap decode)[6138]?=some row
  rw [List.getElem?_append_right (by decide : initialRequests.length≤6138)]
  change (chunks.flatMap decode)[6136]?=some row
  conv_lhs => rw [split,List.flatMap_append,List.flatMap_cons]
  rw [List.getElem?_append_right (by omega : ((chunks.take 95).flatMap decode).length≤6136),sz]
  exact (List.getElem?_append_left (by omega : 56<(decode c).length)).trans entry

/-- Both physical arms after sixteen ordinary shortcut steps. The common
cofactor includes any subsequent two-power. -/
theorem arms_at_sixteen {B v : ℕ} (eqn : 27*B+7282=65536*v) :
    T^[16] B=27*v-1 ∧ T^[16] (9*B-1)=9*v-1 := by
  have rem : B ≡ 53130 [MOD 65536] := by
    have h : 27*B+7282 ≡ 0 [MOD 65536] := Nat.modEq_zero_iff_dvd.mpr ⟨v,eqn⟩
    apply Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 65536 27=1)
    exact Nat.ModEq.add_right_cancel' 7282 (h.trans (by decide))
  let z:=B/65536
  have form : B=53130+65536*z := by
    change B%65536=53130 at rem
    exact (Nat.mod_add_div B 65536).symm.trans (by rw [rem])
  have other : 9*B-1=19417+65536*(7+9*z) := by omega
  have a:=shortcutIterate_add_pow 16 53130 z
  have b:=shortcutIterate_add_pow 16 19417 (7+9*z)
  have ca : T^[16] 53130=593 ∧ shortcutSlope 16 53130=729 := by decide +kernel
  have cb : T^[16] 19417=8 ∧ shortcutSlope 16 19417=27 := by decide +kernel
  change T^[16] (53130+65536*z)=T^[16] 53130+shortcutSlope 16 53130*z at a
  change T^[16] (19417+65536*(7+9*z))=T^[16] 19417+shortcutSlope 16 19417*(7+9*z) at b
  rw [←form,ca.1,ca.2] at a
  rw [←other,cb.1,cb.2] at b
  constructor <;> omega

/-- A common value at clock j with every earlier synchronized pair distinct. -/
structure FirstMeeting (B j z : ℕ) : Prop where
  lower : T^[j] B=z
  upper : T^[j] (9*B-1)=z
  earlier : ∀ i<j, T^[i] B ≠ T^[i] (9*B-1)

private theorem earlier_of_last {a b : ℕ} (j : ℕ) (ne : T^[j] a ≠ T^[j] b) :
    ∀ i≤j, T^[i] a ≠ T^[i] b := by
  intro i lim h
  apply ne
  rw [show j=(j-i)+i by omega,iterate_add_apply,iterate_add_apply,h]

private theorem crest_pair {c : ℕ} (res : c%4=3) :
    T (3*c-1)≠T (c-1) ∧ T^[2] (3*c-1)=(3*c-1)/4 ∧ T^[2] (c-1)=(3*c-1)/4 := by
  let z:=c/4
  have form : c=4*z+3 := by dsimp only [z];omega
  have first : T (3*c-1)=2*(3*z+2) := by rw [show 3*c-1=2*(2*(3*z+2)) by omega,even_step]
  have other : T (c-1)=2*z+1 := by rw [show c-1=2*(2*z+1) by omega,even_step]
  have goal : (3*c-1)/4=3*z+2 := by omega
  change _ ∧ T (T (3*c-1))=_ ∧ T (T (c-1))=_
  rw [first,other,even_step,odd_step,goal]
  omega

/-- Every physical parent in this tower chart with the specified final
residue has its first synchronized meeting exactly at n+18. -/
theorem first_meeting {B n w : ℕ} (wp : 0<w)
    (eqn : 27*B+7282=2^(16+n)*w) (res : 9*3^n*w%4=3) :
    FirstMeeting B (n+18) ((27*3^n*w-1)/4) := by
  rw [pow_add,Nat.mul_assoc] at eqn
  obtain ⟨lo,hi⟩ := arms_at_sixteen eqn
  let c:=9*3^n*w
  have tower (r : ℕ) (rp : 0<r) : T^[n] (r*(2^n*w)-1)=r*3^n*w-1 := by
    rw [show r*(2^n*w)=2^n*(r*w) by ring,odd_run_endpoint n (r*w) (by positivity)]
    exact congrArg (·-1) (by ring)
  have left : T^[n+16] B=3*c-1 := by
    rw [iterate_add_apply,lo,tower _ (by decide)]
    exact congrArg (·-1) (by dsimp only [c];ring)
  have right : T^[n+16] (9*B-1)=c-1 := by rw [iterate_add_apply,hi,tower _ (by decide)]
  have cr := crest_pair (c:=c) res
  have late : T^[n+17] B≠T^[n+17] (9*B-1) := by
    rw [show n+17=(n+16)+1 by omega,iterate_succ_apply' T (n+16) B,iterate_succ_apply' T (n+16) (9*B-1),left,right]
    exact cr.1
  have price : 3*c=27*3^n*w := by dsimp only [c];ring
  refine ⟨?_,?_,fun i il => earlier_of_last _ late i (by omega)⟩
  · rw [show n+18=2+(n+16) by omega,iterate_add_apply,left,cr.2.1,price]
  · rw [show n+18=2+(n+16) by omega,iterate_add_apply,right,cr.2.2,price]

/-- The original parent index and the source address are exact all along the row. -/
theorem coordinates (t : ℕ) :
    parent row t=10+144*(2839352+2097152*t) ∧
    27*parent row t+7282=16384*(source row t+1) := by
  change 408866698+301989888*t=_ ∧ 27*(408866698+301989888*t)+7282=16384*(673791+497664*t+1)
  constructor <;> omega

theorem source_coordinate {n w t : ℕ}
    (eqn : 27*parent row t+7282=2^(16+n)*w) : source row t=2^(n+2)*w-1 := by
  have h := (coordinates t).2.symm.trans eqn
  rw [pow_add,Nat.mul_assoc] at h
  rw [pow_add,show 2^n*2^2*w=4*(2^n*w) by ring]
  change 16384*(source row t+1)=65536*(2^n*w) at h
  omega

private theorem source_budget {r w : ℕ} (wp : 0<w)
    (reserve : 2^(Nat.size (w-1))*(2^r*w-1)≤3^r*w-1) :
    ∀ i≤Nat.size (2^r*w-1), 2^r*w-1≤T^[i] (2^r*w-1) := by
  intro i lim
  by_cases hi : i≤r
  · exact odd_run_survives r w wp i hi
  let q:=i-r
  have eqn : i=q+r := by dsimp only [q];omega
  have len := TowerSecondWindowEndpoint.source_size r w wp
  have qlim : q≤Nat.size (w-1) := by omega
  have wallet := (Nat.mul_le_mul_right (2^r*w-1)
    (Nat.pow_le_pow_right (by decide : 0<2) qlim)).trans reserve
  rw [eqn,iterate_add_apply,odd_run_endpoint r w wp]
  exact Nat.le_of_mul_le_mul_left (wallet.trans (worst_halvings (3^r*w-1) q)) (by positivity)

/-- The entire inclusive paper test succeeds when the odd tower can cover
every remaining halving allowed by the actual bit length of its cofactor. -/
theorem sparse_of_reserve {n w t : ℕ} (wp : 0<w)
    (eqn : 27*parent row t+7282=2^(16+n)*w)
    (reserve : 2^(Nat.size (w-1))*(2^(n+2)*w-1)≤3^(n+2)*w-1) : S (parent row t) := by
  apply sparse_of_request (List.mem_of_getElem? row_at) (by decide)
  · rw [(coordinates t).1];omega
  · rw [source_coordinate eqn]
    apply Bool.eq_false_iff.mpr
    intro bad
    obtain ⟨i,lim,_,lt⟩ := (OneFamilySparseNeverDrops.drops_iff _ _ _).mp bad
    exact lt.not_ge (source_budget wp reserve i lim)

private theorem reserve329 {r : ℕ} (deep : 16≤r) :
    2^9*(2^r*329-1)≤3^r*329-1 := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le deep
  have growth : 2^9*2^(16+s)≤3^(16+s) := by
    rw [pow_add,pow_add,←Nat.mul_assoc]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left (by decide) s)
  have lim := Nat.mul_le_mul_right 329 growth
  rw [Nat.mul_assoc] at lim
  rw [Nat.mul_sub_left_distrib,Nat.mul_one]
  omega

private theorem chart329 (m : ℕ) :
    ∃ t, 27*parent row t+7282=2^(16+(9+162*m))*329 := by
  have power := (show 2^162 ≡ 1 [MOD 243] by decide +kernel).pow m
  rw [one_pow] at power
  obtain ⟨a,eqn⟩ := (Nat.modEq_iff_exists_eq_add (Nat.succ_le_of_lt (by positivity : 0<(2^162)^m))).mp power.symm
  refine ⟨329*a,?_⟩
  change 27*(408866698+301989888*(329*a))+7282=_
  rw [pow_add 2 16,pow_add 2 9,pow_mul,eqn]
  ring

private theorem order243 {r : ℕ} (h : 2^r ≡ 1 [MOD 243]) : 162 ∣ r := by
  have order := (show 2^162 ≡ 1 [MOD 243] by decide +kernel).pow (r/162)
  rw [one_pow] at order
  have same : 2^r ≡ 2^(r%162) [MOD 243] := by
    conv_lhs => rw [←Nat.mod_add_div r 162,pow_add,pow_mul]
    simpa only [Nat.mul_one] using order.mul_left (2^(r%162))
  have tab : ∀ p : Fin 162, 2^p.val%243=1 → p.val=0 := by decide +kernel
  exact Nat.dvd_of_mod_eq_zero (tab ⟨r%162,Nat.mod_lt _ (by decide)⟩ (same.symm.trans h))

/-- Cofactor 329 occurs on this specific paper row at precisely the stated
heights. The converse uses the exact order of 2 modulo 243. -/
theorem cofactor329_iff (n : ℕ) :
    (∃ t, 27*parent row t+7282=2^(16+n)*329) ↔ ∃ m, n=9+162*m := by
  constructor
  · rintro ⟨t,h⟩
    change 27*(408866698+301989888*t)+7282=_ at h
    rw [pow_add] at h
    have f : 2^n*329=512*(329+243*t) := by omega
    have deep : 9≤n := by
      by_contra! low
      have lim := Nat.pow_le_pow_right (by decide : 0<2) (by omega : n≤8)
      omega
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le deep
    rw [pow_add] at f
    have ar : 329*2^r=329+243*t := by omega
    have cf : 329*2^r ≡ 329*1 [MOD 243] := by
      rw [Nat.mul_one,ar]
      exact (Nat.modEq_iff_exists_eq_add (by omega : 329≤329+243*t)).mpr ⟨t,rfl⟩ |>.symm
    obtain ⟨m,hm⟩ := order243 (Nat.ModEq.cancel_left_of_coprime
      (by decide : Nat.gcd 243 329=1) cf)
    exact ⟨m,by rw [hm]⟩
  · rintro ⟨m,rfl⟩
    exact chart329 m

private theorem phase329 (m : ℕ) : 9*3^(9+162*m)*329%4=3 := by
  have p := (show 3^162 ≡ 1 [MOD 4] by decide +kernel).pow m
  rw [one_pow] at p
  have h := ((p.mul_left (3^9)).mul_left 9).mul_right 329
  rw [Nat.mul_one] at h
  rw [pow_add,pow_mul]
  exact Eq.trans h (by decide)

private theorem clock329 {B n : ℕ} (eqn : 27*B+7282=2^(16+n)*329) :
    B.log2=n+19 := by
  rw [pow_add] at eqn
  have pos : 0<2^n := by positivity
  have bp : B≠0 := by omega
  apply (Nat.log2_eq_iff bp).mpr
  rw [show n+19+1=n+20 by omega,pow_add,pow_add]
  omega

private theorem sparse_zero : S (parent row 0) := by
  apply sparse_of_request (List.mem_of_getElem? row_at) (by decide)
  · decide
  · decide +kernel

/-- Every progression parameter gives a literal surviving request.
The first equal-time encounter is two clocks inside the physical bit horizon
B.log2+1, and its exact common value is explicit. -/
theorem progression (m : ℕ) :
    let n:=9+162*m
    ∃ t, let B:=parent row t
      source row t=2^(n+2)*329-1 ∧ 27*B+7282=2^(16+n)*329 ∧ S B ∧ B.log2=n+19 ∧
      FirstMeeting B (n+18) ((27*3^n*329-1)/4) := by
  dsimp only
  obtain ⟨t,eqn⟩ := chart329 m
  have sp : S (parent row t) := by
    cases m with
    | zero =>
      have z : t=0 := by
        change 27*(408866698+301989888*t)+7282=2^25*329 at eqn
        omega
      exact z ▸ sparse_zero
    | succ m =>
      have reserve := reserve329 (r:=9+162*(m+1)+2) (by omega)
      exact sparse_of_reserve (by decide) eqn reserve
  exact ⟨t,source_coordinate eqn,eqn,sp,
    clock329 eqn,first_meeting (by decide) eqn (phase329 m)⟩

/-- Both the physical sparse parent and its first synchronized meeting clock
can exceed any specified threshold on this single indexed paper row. -/
theorem cofinal (M : ℕ) :
    ∃ t j z, M<parent row t ∧ M<j ∧ S (parent row t) ∧
      j+2=(parent row t).log2+1 ∧ FirstMeeting (parent row t) j z := by
  obtain ⟨t,_,eqn,sp,bits,hit⟩ := progression (M+1)
  have p := @Nat.lt_two_pow_self (9+162*(M+1))
  rw [pow_add 2 16] at eqn
  exact ⟨t,9+162*(M+1)+18,_,by omega,by omega,sp,by omega,hit⟩

#print axioms row_at
#print axioms first_meeting
#print axioms sparse_of_reserve
#print axioms cofactor329_iff
#print axioms progression
#print axioms cofinal

end CollatzConjecture.SparseRow6138Meeting
