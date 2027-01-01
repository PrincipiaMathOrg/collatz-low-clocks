import Collatz.Community.Ledger.SparseReturnUpperEndpoint
import Collatz.Community.Ledger.TriplingOriginalSymmetricSelection
import Collatz.Community.Ledger.OriginalParentReturnWords

/-! # Two cheaper ordinary representatives inside every ternary exponent class

The physical index of the signed-wall parent of exponent 244+486m gains
four ternary digits of precision relative to m. Every compatible lift of
that index occurs on an entire exponent progression. Applying the existing
two-word refinement there gives unbounded genuine sparse parents inside
every prescribed exponent class. Their two ordinary representatives have
the original strict prices. The historical bounded search accepts them.
-/

namespace CollatzConjecture.SparseWallJointTransfer

open Function
open TriplingPhysicalBitHorizonWords (Route itinerary odds offset route_iff)
open TriplingMersenneSupport (S)
open OriginalReturnClockBarrier (Barrier)
open OriginalParentReturnWords (Meet)
local notation "T" => shortcutStep

def depth (m : ℕ) := 244+486*m
def index (m : ℕ) := 2^(240+486*m)/9
def parent (m : ℕ) := 10+144*index m

theorem index_eq (m : ℕ) : 1+9*index m=2^(240+486*m) := by
  have h := (show 2^6≡1 [MOD 9] by decide).pow (40+81*m)
  rw [one_pow,←pow_mul,show 6*(40+81*m)=240+486*m by omega] at h
  have rem : (2^(240+486*m))%9=1 := h
  have e := Nat.mod_add_div (2^(240+486*m)) 9
  rwa [rem] at e

theorem parent_eq (m : ℕ) : parent m+6=2^(depth m) := by
  rw [show depth m=4+(240+486*m) by dsimp [depth];omega,pow_add,←index_eq]
  dsimp [parent]
  omega

private theorem physical (m : ℕ) :
    S (parent m) ∧ (parent m).log2+1=depth m ∧ Barrier (parent m) ((parent m).log2+1) := by
  obtain ⟨t,_,val,live,sz,bar⟩ := SparseReturnClockBarrier.progression m
  have same : parent m=TriplingOneFamilySparseRequests.parent SparseReturnClockBarrier.row t := by
    have p := parent_eq m
    change parent m+6=2^(244+486*m) at p
    omega
  rw [same];exact ⟨live,sz,bar⟩

private theorem period (D : ℕ) : ∃ v, 2^(486*3^D)=1+9*3^D*v := by
  induction D with
  | zero => exact ⟨(2^486-1)/9,by decide +kernel⟩
  | succ D ih =>
    obtain ⟨v,h⟩ := ih
    refine ⟨v+9*3^D*v^2+27*(3^D)^2*v^3,?_⟩
    rw [pow_succ 3 D,show 486*(3^D*3)=(486*3^D)*3 by ring,pow_mul,h]
    ring

/-- A full ternary period in m preserves the physical parent-index address. -/
theorem index_period (m D j : ℕ) : index (m+3^D*j) ≡ index m [MOD 3^D] := by
  obtain ⟨v,h⟩ := period D
  have step : 2^(486*3^D)≡1 [MOD 9*3^D] := by rw [h];simp [Nat.ModEq]
  have rep := step.pow j
  rw [one_pow,←pow_mul] at rep
  have win := rep.mul_left (2^(240+486*m))
  rw [Nat.mul_one,←pow_add,
    show 240+486*m+486*3^D*j=240+486*(m+3^D*j) by ring,←index_eq,←index_eq] at win
  exact Nat.ModEq.mul_left_cancel' (by decide : (9:ℕ)≠0) (Nat.ModEq.add_left_cancel' 1 win)

/-- Every compatible parent-index address refines the prescribed exponent
prefix, arbitrarily far out. The loss in the reverse direction is four digits. -/
theorem lift_address (s c D r N : ℕ) (precision : s+4 ≤ D)
    (compatible : r≡index c [MOD 3^(s+4)]) :
    ∃ m, N < m ∧ m≡c [MOD 3^s] ∧ index m≡r [MOD 3^D] := by
  let R:=r+3^D*index c
  have rr : R≡r [MOD 3^D] := by simp [R,Nat.ModEq]
  have ge : index c ≤ R := by
    have h:=Nat.le_mul_of_pos_left (index c) (by positivity : 0 < 3^D)
    dsimp [R];omega
  have low := (rr.of_dvd (Nat.pow_dvd_pow 3 precision)).trans compatible
  obtain ⟨z,rz⟩ := (Nat.modEq_iff_exists_eq_add ge).mp low.symm
  let A:=2^(240+486*c)
  have cop : (3^D).Coprime A := ((by decide : Nat.Coprime 3 2).pow_left D).pow_right _
  obtain ⟨b,hb⟩ := TriplingUniformTernaryWord.mul_class (by positivity : 0 < 3^D) cop z
  obtain ⟨t,e,w,large,_,es,ew,wm⟩ :=
    DeepMersenneTernaryRealization.cofactor_residue (s+5) D b N
  let m:=c+3^s*t
  have ex : e=486*(3^s*t) := by rw [es,pow_add];ring
  have pow : 2^(240+486*m)=A*(3^(s+6)*w+1) := by
    change 3^(s+6)*w+1=2^e at ew
    rw [ew,ex,←pow_add]
    congr 1;dsimp [m];ring
  have ki : index m=index c+3^(s+4)*(A*w) := by
    have a := index_eq m
    rw [pow,show 3^(s+6)=9*3^(s+4) by rw [show s+6=(s+4)+2 by omega,pow_add];ring,
      show A*(9*3^(s+4)*w+1)=A+9*(3^(s+4)*(A*w)) by ring] at a
    have b : 1+9*index c=A := index_eq c
    omega
  have cheap := Nat.le_mul_of_pos_left t (by positivity : 0 < 3^s)
  refine ⟨m,by dsimp [m];omega,by simp [m,Nat.ModEq],?_⟩
  rw [ki]
  apply Nat.ModEq.trans _ rr
  rw [rz]
  exact (((wm.mul_left A).trans hb).mul_left (3^(s+4))).add_left (index c)

private theorem same_meeting {a b x y p q : ℕ} (hx : T^[p] x=a) (hy : T^[q] y=b) :
    Meet a b ↔ Meet x y := by
  constructor
  · rintro ⟨i,j,eq⟩
    exact ⟨i+p,j+q,by simpa only [iterate_add_apply,hx,hy] using eq⟩
  · rintro ⟨i,j,eq⟩
    refine ⟨i+q,j+p,?_⟩
    have align (i b a x : ℕ) : T^[i+b] (T^[a] x)=T^[a+b] (T^[i] x) := by
      rw [←iterate_add_apply,←iterate_add_apply,show i+b+a=a+b+i by omega]
    rw [←hx,←hy,align i q p x,align j p q y,Nat.add_comm p q,eq]

/-- A positive physical wall together with all the original, cheaper labels
and the historical two-arm bounded-search receipt. -/
structure PaidAt (m : ℕ) (l u : List Bool) : Prop where
  sparse : S (parent m)
  barrier : Barrier (parent m) ((parent m).log2+1)
  representatives : ∃ y z, 0 < y ∧ 0 < z ∧ 196609*max y z < parent m ∧
    max y z < parent m/196609 ∧
    Route l y (parent m) ∧ Route u z (9*parent m-1) ∧
    (Meet (parent m) (9*parent m-1) ↔ Meet y z)
  fixedSearch : TriplingSymmetricResidual.pairSearch (index m)=true

private def wordRoom (w : List Bool) := 196609*(offset w+2^w.length)+196609*3^(odds w)
private def roomNeeded (l u : List Bool) := 2^(l.length+u.length)+wordRoom l+wordRoom u

private theorem floor_price {B y A e o : ℕ} (eqn : A*B=3^o*y+e) (fee : 196609*y<B)
    (cost : 196609*e ≤ B) (slope : 196609*3^o ≤ B) : y<B/196609 := by
  have diff : 196609*A≠3^o := fun eq => by
    have cp : Nat.Coprime 196609 (3^o) := (by decide : Nat.Coprime 196609 3).pow_right o
    have h := cp.eq_one_of_dvd (show 196609∣3^o from ⟨A,eq.symm⟩)
    omega
  have exactFee : (196609*A)*B=3^o*(196609*y)+196609*e := by
    rw [Nat.mul_assoc,eqn];ring
  have gap : 196609*A<3^o := by
    by_contra! rev
    have too := Nat.mul_le_mul_right B (show 3^o+1 ≤ 196609*A by omega)
    rw [Nat.add_mul,Nat.one_mul] at too
    have strict := Nat.mul_lt_mul_of_pos_left fee (by positivity : 0<3^o)
    omega
  have saved := Nat.mul_le_mul_right B (show 196609*A+1 ≤ 3^o by omega)
  rw [Nat.add_mul,Nat.one_mul] at saved
  have le : (y+1)*196609 ≤ B := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0<3^o)
    rw [show 3^o*((y+1)*196609)=3^o*(196609*y)+196609*3^o by ring]
    omega
  exact (Nat.le_div_iff_mul_le (by decide : 0<196609)).mpr le

private theorem pay (m : ℕ) (l u : List Bool) (room : roomNeeded l u ≤ m)
    (lower : ∃ y, 0 < y ∧ 196609*y < parent m ∧ Route l y (parent m))
    (upper : ∃ z, 0 < z ∧ 196609*z < parent m ∧ Route u z (9*parent m-1)) : PaidAt m l u := by
  obtain ⟨live,clock,bar⟩ := physical m
  obtain ⟨y,yp,yf,ly⟩ := lower
  obtain ⟨z,zp,zf,uz⟩ := upper
  have maxfee : 196609*max y z < parent m := by rcases le_total y z with h|h
                                                · rwa [max_eq_right h]
                                                · rwa [max_eq_left h]
  have parentRoom : m ≤ parent m := by
    have small := Nat.log2_le_self (parent m)
    dsimp [depth] at clock;omega
  have allRoom := room.trans parentRoom
  have firstRoom : wordRoom l ≤ roomNeeded l u :=
    (Nat.le_add_left (wordRoom l) (2^(l.length+u.length))).trans (Nat.le_add_right _ _)
  have lastRoom : wordRoom u ≤ roomNeeded l u := Nat.le_add_left _ _
  have budget (w : List Bool) (within : wordRoom w ≤ parent m) :
      196609*(offset w+2^w.length) ≤ parent m ∧ 196609*3^(odds w) ≤ parent m :=
    ⟨(Nat.le_add_right _ _).trans within,(Nat.le_add_left _ _).trans within⟩
  obtain ⟨le1,le2⟩ := budget l (firstRoom.trans allRoom)
  obtain ⟨ue1,ue2⟩ := budget u (lastRoom.trans allRoom)
  have loFloor : y<parent m/196609 :=
    floor_price ((route_iff ..).mp ly) yf
      ((Nat.mul_le_mul_left _ (Nat.le_add_right (offset l) _)).trans le1) le2
  have topEq := (route_iff ..).mp uz
  have bp : 0<parent m := by dsimp [parent];omega
  have adj : 2^u.length*(9*parent m)=2^u.length*(9*parent m-1)+2^u.length := by
    conv_lhs => rw [show 9*parent m=(9*parent m-1)+1 by omega,Nat.mul_add,Nat.mul_one]
  rw [topEq] at adj
  have hiFloor : z<parent m/196609 :=
    floor_price (A:=2^u.length*9) (o:=odds u) (e:=offset u+2^u.length)
      (by rw [Nat.mul_assoc,adj];omega) zf ue1 ue2
  have bothFloor := max_lt loFloor hiFloor
  have tRoom : 2^(l.length+u.length) ≤ roomNeeded l u :=
    (Nat.le_add_right _ (wordRoom l)).trans (Nat.le_add_right _ (wordRoom u))
  have base : 2^(l.length+u.length) ≤ (parent m).log2 := by
    have := tRoom.trans room
    dsimp [depth] at clock;omega
  have pos := lt_of_lt_of_le (by positivity : 0 < 2^(l.length+u.length)) base
  have small : l.length+u.length ≤ (parent m).log2.log2 := (Nat.le_log2 pos.ne').mpr base
  have range : l.length+u.length ≤ TriplingSymmetricResidual.clock (parent m) := by
    unfold TriplingSymmetricResidual.clock
    apply le_min
    · have := Nat.log2_le_self (parent m).log2;omega
    · omega
  have past (w : List Bool) {n X : ℕ} (np : 0 < n) (fee : 196609*n < parent m)
      (bound : w.length ≤ TriplingSymmetricResidual.clock (parent m)) (path : Route w n X) :
      TriplingShortAncestorResidual.search (parent m) (TriplingSymmetricResidual.clock (parent m)) X=true :=
    (TriplingShortAncestorResidual.search_iff ..).mpr ⟨n,w.length,np,fee.le,bound,(itinerary path).1⟩
  refine ⟨live,bar,⟨y,z,yp,zp,maxfee,bothFloor,ly,uz,same_meeting (itinerary ly).1 (itinerary uz).1⟩,?_⟩
  exact Bool.and_eq_true_iff.mpr ⟨past l yp yf (by omega) ly,past u zp zf (by omega) uz⟩

/-- Every prescribed ternary exponent class contains an entire cofinal
subprogression on which the same two ordinary words pay both original arms. -/
theorem every_prefix (s c N : ℕ) :
    let D:=36*(s+4)+332
    ∃ a>N, ∃ l u : List Bool, a≡c [MOD 3^s] ∧
      ∀ j, (a+3^D*j)≡c [MOD 3^s] ∧ PaidAt (a+3^D*j) l u := by
  let D:=36*(s+4)+332
  obtain ⟨r,l,u,re,_,_,word⟩ := TriplingUniformOriginalArms.uniform_joint (s+4) (index c)
  obtain ⟨a,large,member,idx⟩ := lift_address s c D r (N+roomNeeded l u) (by dsimp [D];omega) re
  refine ⟨a,(Nat.le_add_right N _).trans_lt large,l,u,member,?_⟩
  intro j
  have p : s ≤ D := by dsimp [D];omega
  have stable : a+3^D*j ≡ a [MOD 3^D] := by simp [Nat.ModEq]
  refine ⟨(stable.of_dvd (Nat.pow_dvd_pow 3 p)).trans member,?_⟩
  have win := (index_period a D j).trans idx
  obtain ⟨lo,hi⟩ := word _ win
  have room := (Nat.le_add_left (roomNeeded l u) N).trans_lt large
  exact pay (a+3^D*j) l u (room.le.trans (Nat.le_add_right a _)) lo hi

private theorem index_congr {a b D : ℕ} (member : a≡b [MOD 3^D]) :
    index a≡index b [MOD 3^D] := by
  have rep (x : ℕ) : index x≡index (x%3^D) [MOD 3^D] := by
    conv_lhs => rw [←Nat.mod_add_div x (3^D)]
    exact index_period _ _ _
  apply (rep a).trans
  rw [show a%3^D=b%3^D from member]
  exact (rep b).symm

/-- An exponent prefix compatible with the specific inexpensive admitted
donor of the 62-step construction. -/
def CompatibleDonor (s c : ℕ) : Prop :=
  ∃ a, a≡c [MOD 3^s] ∧ 2^(depth a)≡SparseReturnUpperEndpoint.phaseBase [MOD 3^56]

open private address from Collatz.Community.Ledger.SparseReturnUpperEndpoint

theorem donor_occurs : CompatibleDonor 0 0 := by
  obtain ⟨m,t,_,form⟩ := address 0
  refine ⟨m,by change m%1=0;omega,?_⟩
  change 2^(244+486*m) ≡ _ [MOD 3^56]
  rw [form]
  simp [Nat.ModEq]

/-- The admitted upper donor can be retained together with a cheaper
lower representative. Both accompany the same physical parent and its
original forward obstruction. -/
def AdmittedLower (m : ℕ) (l : List Bool) : Prop :=
  ∃ y C, 0<y ∧ 0<C ∧ 196609*y<parent m ∧ 9*196609*C<parent m ∧ C%144=127 ∧
    Route l y (parent m) ∧ T^[62] C=9*parent m-1 ∧ (Meet (parent m) (9*parent m-1) ↔ Meet y C)

/-- Simultaneous realization within every compatible prefix, on an entire
subprogression. The lower representative and admitted upper donor are
recorded separately. -/
theorem with_admitted (s c N : ℕ) (compatible : CompatibleDonor s c) :
    let p:=max s 56; let D:=36*(p+4)+332
    ∃ a>N, ∃ l u : List Bool, ∀ j, let m:=a+3^D*j
      m≡c [MOD 3^s] ∧ PaidAt m l u ∧ AdmittedLower m l := by
  obtain ⟨b,original,phase⟩ := compatible
  let p:=max s 56
  let D:=36*(p+4)+332
  obtain ⟨a,large,l,u,_,all⟩ := every_prefix p b N
  refine ⟨a,large,l,u,?_⟩
  intro j
  let m:=a+3^D*j
  obtain ⟨member,paid⟩ := all j
  change m≡b [MOD 3^p] at member
  change PaidAt m l u at paid
  have eqn := index_congr (member.of_dvd (Nat.pow_dvd_pow 3 (show 56 ≤ p from le_max_right ..)))
  have stay := (eqn.mul_left 144).add_left 16
  have power (n : ℕ) : 16+144*index n=2^(depth n) := by
    have := parent_eq n;dsimp [parent] at this;omega
  rw [power,power] at stay
  have hit := stay.trans phase
  have big : SparseReturnUpperEndpoint.phaseBase ≤ 2^(depth m) :=
    (by decide : SparseReturnUpperEndpoint.phaseBase ≤ 2^244).trans
      (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by dsimp [depth];omega))
  obtain ⟨t,et⟩ := (Nat.modEq_iff_exists_eq_add big).mp hit.symm
  let C:=SparseReturnUpperEndpoint.donorBase+9*2^62*t
  have val := (parent_eq m).trans et
  have fee : 9*196609*C<parent m := by
    dsimp only [C,SparseReturnUpperEndpoint.donorBase,SparseReturnUpperEndpoint.phaseBase] at val ⊢
    omega
  have path : T^[62] C=9*parent m-1 := by
    rw [show C=SparseReturnUpperEndpoint.donorBase+9*2^62*t from rfl,
      SparseReturnUpperEndpoint.donor_path,←val];omega
  obtain ⟨y,z,yp,_,maxfee,_,ly,_,_⟩ := paid.representatives
  refine ⟨(member.of_dvd (Nat.pow_dvd_pow 3 (show s ≤ p from le_max_left ..))).trans original,paid,
    y,C,yp,by dsimp [C,SparseReturnUpperEndpoint.donorBase];omega,?_,fee,?_,ly,path,
    same_meeting (itinerary ly).1 path⟩
  · exact (Nat.mul_le_mul_left _ (le_max_left y z)).trans_lt maxfee
  · dsimp [C,SparseReturnUpperEndpoint.donorBase];omega

end CollatzConjecture.SparseWallJointTransfer
