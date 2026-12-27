import Collatz.Community.Ledger.OriginalSignedWallSingleChild
import Collatz.Community.Ledger.TowerDescentPlacement

/-! # The single signed-wall child at every large binary grade

The row-10634 congruence puts the parent simultaneously on the profile-ten
replay and on paper row 17311. Its source is exactly three binary places
below the parent and stays above its start for its full inclusive horizon
whenever the initial odd run covers the worst remaining halvings. -/

namespace CollatzConjecture.OriginalSignedWallCofactors

open Function TriplingOneFamilySparseRequests TriplingMersenneSupport
open TriplingProfile214ThickOriginalS (T odd_run_endpoint odd_run_survives worst_halvings)
open OriginalSignedWallSingleChild (Chart SingleChild)
open SparseReturnClockBarrier (row row_at)
open private on_line from Collatz.Community.Ledger.OriginalSignedWallSingleChild
open private coordinates from Collatz.Community.Ledger.SparseReturnClockBarrier
open private linear_class from Collatz.Community.Ledger.TowerDescentPlacement

def Incidence (B : ℕ) : Prop := 2^26*(B+6) ≡ 2264237915113009 [MOD 3^32]

private theorem factors {d t : ℕ} (lim : t≤d) (w : ℕ) :
    2^d*w=2^t*(2^(d-t)*w) := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le lim]

/-- The actual paper source and both ordinary paths to a single child
follow from the two input congruences. -/
theorem row_and_child {B d w : ℕ} (deep : 244≤d) (mass : B+6=2^d*w) (wp : 0<w)
    (inc : Incidence B) : ∃ t, parent row t=B ∧ source row t+1=2^(d-3)*w ∧
      ∃ C, SingleChild .profileTen B C := by
  let z:=2^(d-52)*w
  have dy : B+6=2^52*z := mass.trans (factors (by omega) _)
  have proj := inc.of_dvd (by decide : 3^26∣3^32)
  have atX : 2^78*z ≡ 2^78*467778482101 [MOD 3^26] := calc
    _ = 2^26*(B+6) := by rw [dy];ring
    _ ≡ 2264237915113009 [MOD 3^26] := proj
    _ ≡ _ [MOD 3^26] := by decide +kernel
  have cl := Nat.ModEq.cancel_left_of_coprime (by decide : (3^26).Coprime (2^78)) atX
  have floor : 467778482101≤z := (by decide : 467778482101≤2^40).trans
    ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 40≤d-52 by omega)).trans (Nat.le_mul_of_pos_right _ wp))
  obtain ⟨k,raw⟩:=(Nat.modEq_iff_exists_eq_add floor).mp cl.symm
  have mem:=on_line Chart.profileTen k
  change SingleChild .profileTen (2106686997681999832831492090+11447545997288281555215581184*k) _ at mem
  have eqn : 2106686997681999832831492090+11447545997288281555215581184*k=B := by omega
  rw [eqn] at mem
  let t:=(B-34865146)/23887872
  have rowB : parent row t=B := by
    change 34865146+23887872*t=B
    dsimp only [t];omega
  have src := coordinates t
  rw [rowB,mass,factors (t:=3) (by omega) w] at src
  have eqsrc : source row t+1=2^(d-3)*w := Nat.eq_of_mul_eq_mul_left (by decide : 0<8) src.symm
  exact ⟨t,rowB,eqsrc,_,mem⟩

/-- A quantitative reserve valid for the full, inclusive source test. -/
theorem source_window {x h w q : ℕ} (wp : 0<w) (form : x+1=2^h*w)
    (width : w≤2^q) (credit : 2^(h+q)≤3^h) :
    ∀ i≤Nat.size x, x≤T^[i] x := by
  have sz : Nat.size x≤h+q := Nat.size_le.mpr (by
    rw [pow_add];exact Nat.lt_of_succ_le (form.trans_le (Nat.mul_le_mul_left _ width)))
  have start : x=2^h*w-1 := by omega
  intro i hi
  by_cases first : i≤h
  · simpa only [start] using odd_run_survives h w wp i first
  · let j:=i-h
    have lim : j≤q := by dsimp only [j];omega
    have toll : 2^(j+h)≤3^h := (Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
      (show j+h≤h+q by omega)).trans credit
    have pay : 2^j*x≤3^h*w-1 := by
      have scaled : 2^j*x+2^j≤3^h*w := calc
        _ = 2^j*(x+1) := by ring
        _ = 2^(j+h)*w := by rw [form,pow_add];ring
        _ ≤ _ := Nat.mul_le_mul_right _ toll
      have p : 0<(2:ℕ)^j := by positivity
      omega
    have gain : T^[h] x=3^h*w-1 := by rw [start,odd_run_endpoint _ _ wp]
    have last:=worst_halvings (3^h*w-1) j
    rw [show i=j+h by dsimp only [j];omega,iterate_add_apply,gain]
    exact Nat.le_of_mul_le_mul_left (pay.trans last) (by positivity)

set_option exponentiation.threshold 512 in
private theorem half_credit {d : ℕ} (deep : 244≤d) : 2^(d-3+d/2)≤3^(d-3) := by
  have extend {a b : ℕ} (h : 2^a≤3^b) (k : ℕ) : 2^(a+3*k)≤3^(b+2*k) := by
    rw [pow_add,pow_add,pow_mul,pow_mul]
    exact Nat.mul_le_mul h (Nat.pow_le_pow_left (by decide) k)
  let k:=(d-244)/2
  rcases (show d=244+2*k ∨ d=245+2*k by dsimp only [k];omega) with even|odd
  · rw [show d-3+d/2=363+3*k by omega,show d-3=241+2*k by omega]
    exact extend (by decide : 2^363≤3^241) k
  · rw [show d-3+d/2=364+3*k by omega,show d-3=242+2*k by omega]
    exact extend (by decide : 2^364≤3^242) k

private theorem sparse_of_stays (t : ℕ) (stays : ∀ i≤Nat.size (source row t),
    source row t≤T^[i] (source row t)) : S (parent row t) := by
  apply sparse_of_request (List.mem_of_getElem? row_at) (by decide)
  · change (34865146+23887872*t)%144=10;omega
  · cases eqn : drops (source row t) (Nat.size (source row t)) (source row t) with
    | false => rfl
    | true =>
      obtain ⟨i,lim,_,drop⟩:=(OneFamilySparseNeverDrops.drops_iff _ _ _).mp eqn
      exact (Nat.not_lt_of_ge (stays i lim) drop).elim

/-- Both components link to the original-profile child, and the genuine
parent source survives on the entire indicated cofactor interval. -/
theorem resolve {B d w : ℕ} (deep : 244≤d) (mass : B+6=2^d*w) (wp : 0<w)
    (budget : w≤2^(d/2)) (inc : Incidence B) :
    S B ∧ ∃ C, SingleChild .profileTen B C := by
  obtain ⟨t,rowB,src,child⟩:=row_and_child deep mass wp inc
  exact ⟨rowB ▸ sparse_of_stays t (source_window wp src budget (half_credit deep)),child⟩

/-- Each grade has an odd cofactor smaller than twice the ternary modulus. -/
theorem seed (d : ℕ) :
    ∃ w<2*3^32, Odd w ∧ 2^26*(2^d*w) ≡ 2264237915113009 [MOD 3^32] := by
  obtain ⟨j,jp,choose⟩:=linear_class (p:=3^32) (a:=2^(26+d+1)) (b:=2^(26+d))
    (t:=2264237915113009) (by positivity) ((by decide : Nat.Coprime 3 2).pow _ _)
  have eqn:= (choose j).mpr (Nat.ModEq.refl _)
  refine ⟨1+2*j,by omega,⟨j,by omega⟩,?_⟩
  have rearr : 2^26*(2^d*(1+2*j))=2^(26+d)+2^(26+d+1)*j := by rw [pow_succ,pow_add];ring
  rw [rearr];exact eqn

/-- Every large exact binary grade occurs on the actual parent sparse set
with a uniformly bounded odd cofactor and the displayed single child. -/
theorem every_grade (d : ℕ) (deep : 244≤d) :
    ∃ w<2*3^32, Odd w ∧ ∃ B C, B+6=2^d*w ∧ Incidence B ∧ S B ∧ SingleChild .profileTen B C := by
  obtain ⟨w,small,odd,phase⟩:=seed d
  let B:=2^d*w-6
  have p : 6≤2^d*w := (by decide : 6≤2^3).trans
    ((Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 3≤d by omega)).trans (Nat.le_mul_of_pos_right _ odd.pos))
  have mass : B+6=2^d*w := by dsimp only [B];omega
  have inc : Incidence B := by unfold Incidence;rw [mass];exact phase
  have budget:=small.le.trans ((by decide : 2*3^32≤2^52).trans
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 52≤d/2 by omega)))
  obtain ⟨s,⟨C,c⟩⟩:=resolve deep mass odd.pos budget inc
  exact ⟨w,small,odd,B,C,mass,inc,s,c⟩

#print axioms row_and_child
#print axioms resolve
#print axioms every_grade
end CollatzConjecture.OriginalSignedWallCofactors
