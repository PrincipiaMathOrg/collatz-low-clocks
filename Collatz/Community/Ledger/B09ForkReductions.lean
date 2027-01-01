import Collatz.Community.Ledger.B09RankInterval
import Collatz.Community.Ledger.ShortcutBasics

/-!
# Fork transfers, rank windows and a whole B09 progression

For any positive n the label of 3n-1 agrees with that of n-1 or 9n-1.
The disjunction is outside the quantifier over invariant predicates.
The signed comparison works for either unit residue at an explicit fee.
The two earlier prices in transfer are 12e+31 and 48e+139.
The source conversion uses two other earlier prices.

The arithmetic parent supplied by Dot at depth 77 is contained in
the depth 65 progression proved here. The conclusion fullParent is a
reduction to one test under Paid and Through. That test can remain open.

windowNine and its refinement apply to actual adjacent pairs.
They give a rank terminal on one endpoint or equality of both endpoints.
-/
namespace CollatzConjecture.B09ForkTransfer
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

def EqLabel (x y : ℕ) : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) → (P x ↔ P y)

theorem jump {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t a d c b f m : ℕ) (stride : d = 2^t*c)
    (val : shortcutStep^[t] a=b) (mul : shortcutSlope t a * c=f) :
    P (a + d*m) ↔ P (b+f*m) := by
  have e := invariantLabel_iterate inv t (a+d*m)
  rw [shortcutIterate_add_mul_of_eq stride, val, mul] at e
  exact e

theorem oddRun {u : ℕ} (hu : 0<u) : EqLabel (2*u-1) (3*u-1) := by
  intro P inv
  have h := inv (2*u-1)
  rw [shortcutStep_of_mod_two_eq_one (by omega),show (3*(2*u-1)+1)/2=3*u-1 by omega] at h
  exact h

theorem base {u : ℕ} (h : u%4=3) : EqLabel (u-1) (2*u-1) := by
  intro P inv
  obtain ⟨m,rfl⟩ : ∃ m, u=4*m+3 := ⟨u/4,by omega⟩
  rw [show 4*m+3-1=2+4*m by omega,show 2*(4*m+3)-1=5+8*m by omega]
  exact (jump inv 2 2 4 1 2 3 m rfl (by decide +kernel) (by decide +kernel)).trans
    (jump inv 3 5 8 1 2 3 m rfl (by decide +kernel) (by decide +kernel)).symm

theorem forkPow (h u : ℕ) (o : u%2=1) :
    EqLabel (2*(2^h*u)-1) (2^h*u-1) ∨ EqLabel (2*(2^h*u)-1) (4*(2^h*u)-1) := by
  induction h generalizing u with
  | zero =>
    rw [pow_zero,one_mul]
    by_cases g : u%4=3
    · exact .inl fun P i => (base g P i).symm
    right
    intro P i
    have a := oddRun (u:=2*u) (by omega) P i
    rw [show 2*(2*u)=4*u by omega,show 3*(2*u)=2*(3*u) by omega] at a
    exact ((oddRun (u:=u) (by omega) P i).trans (base (u:=3*u) (by omega) P i)).trans a.symm
  | succ h ih =>
    rw [pow_succ',mul_assoc]
    have b : 0<2^h*u := Nat.mul_pos (by positivity) (by omega)
    have l := ih (3*u) (by omega)
    rw [show 2^h*(3*u)=3*(2^h*u) by ring] at l
    have lift (k : ℕ) (pos : 0<k) : EqLabel (k*(2*(2^h*u))-1) (k*(3*(2^h*u))-1) := by
      rw [show k*(2*(2^h*u))=2*(k*(2^h*u)) by ring,
          show k*(3*(2^h*u))=3*(k*(2^h*u)) by ring]
      exact oddRun (Nat.mul_pos pos b)
    rcases l with a|a
    · exact .inl fun P i => ((lift 2 (by decide) P i).trans (a P i)).trans (oddRun b P i).symm
    · exact .inr fun P i => ((lift 2 (by decide) P i).trans (a P i)).trans (lift 4 (by decide) P i).symm

theorem fork (n : ℕ) (pos : 0<n) :
    EqLabel (2*n-1) (n-1) ∨ EqLabel (2*n-1) (4*n-1) := by
  have split (x : ℕ) (p : 0<x) : ∃ h u : ℕ, x=2^h*u ∧ u%2=1 := by
    induction x using Nat.strong_induction_on with
    | ind x ih =>
      by_cases o : x%2=1
      · exact ⟨0,x,by simp,o⟩
      obtain ⟨h,u,e,r⟩ := ih (x/2) (by omega) (by omega)
      exact ⟨h+1,u,by rw [pow_succ',mul_assoc,← e];omega,r⟩
  obtain ⟨h,u,rfl,o⟩ := split n pos
  exact forkPow h u o

/-- The choice survives a change to the odd-step image. Both alternative
    endpoints stay affine on the same progression whenever the stride is a
    multiple of three. No further binary subdivision is needed. -/
theorem ternaryFork (n : ℕ) (pos : 0<n) :
    EqLabel (3*n-1) (n-1) ∨ EqLabel (3*n-1) (9*n-1) := by
  rcases fork n pos with a|a
  · exact .inl fun P i => (oddRun pos P i).symm.trans (a P i)
  right
  intro P i
  have h := oddRun (u:=2*n) (by omega) P i
  rw [show 2*(2*n)=4*n by omega, show 3*(2*n)=2*(3*n) by omega] at h
  have j := oddRun (u:=3*n) (by omega) P i
  rw [show 3*(3*n)=9*n by omega] at j
  exact (((oddRun pos P i).symm.trans (a P i)).trans h).trans j

def Earlier (P : ℕ → Prop) (H : ℕ) :=
  ∀ d : ℕ, d%144=91 → d<H → (P d ↔ P (9*d-1))
def Link (H x y : ℕ) :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) → Earlier P H → (P x ↔ P y)

abbrev small (s : ℕ) := 641+6144*s
abbrev first (s : ℕ) := 7723+73728*s
abbrev second (s : ℕ) := 30907+294912*s
abbrev gate (s : ℕ) := 6188+59049*s

theorem prices (s : ℕ) : first s=12*small s+31 ∧ second s=48*small s+139 := by
  unfold first second small
  omega

theorem transfer {H s : ℕ} (fee : second s<H) :
    Link H (gate s) (small s) ∨ Link H (gate s) (second s) := by
  have h := ternaryFork (2063+19683*s) (by omega)
  rw [show 3*(2063+19683*s)-1=gate s by unfold gate; omega,
      show 2063+19683*s-1=2062+19683*s by omega,
      show 9*(2063+19683*s)-1=18566+177147*s by omega] at h
  rcases h with l|r
  · left
    intro P i e
    have a := e (first s) (by unfold first;omega) (by unfold first second at *;omega)
    rw [show 9*first s-1=69506+663552*s by unfold first; omega] at a
    exact ((((l P i).trans
      (jump i 13 69506 663552 81 2062 19683 s rfl (by decide +kernel) (by decide +kernel)).symm).trans
      a.symm).trans (jump i 10 7723 73728 72 611 5832 s rfl (by decide +kernel) (by decide +kernel))).trans
      (jump i 8 641 6144 24 611 5832 s rfl (by decide +kernel) (by decide +kernel)).symm
  · right
    intro P i e
    have a := e (second s) (by unfold second;omega) fee
    rw [show 9*second s-1=278162+2654208*s by unfold second; omega] at a
    exact ((r P i).trans
      (jump i 15 278162 2654208 81 18566 177147 s rfl (by decide +kernel) (by decide +kernel)).symm).trans a.symm



/-- A tripling witness for a pair of actual labels, chosen independently of P. -/
def Single (H x y : ℕ) :=
  ∃ b : ℕ, b%8=5 ∧ 14*b<H ∧ EqLabel x b ∧ EqLabel y (3*b)

theorem replaceRight {H x y z : ℕ} (a : EqLabel y z) (b : Single H x z) :
    Single H x y := by
  obtain ⟨u,o,b,l,r⟩ := b
  exact ⟨u,o,b,l,fun P i => (a P i).trans (r P i)⟩

/-- The direct case of the signed comparison, with a fixed phase. -/
theorem signedDirect {H x d : ℕ} (deep : 3≤d) (unit : 2^d*x%3=1)
    (fee : 14*(2^d*x-1)<3*H) : Single H x (3^d*x-1) := by
  let b := (2^d*x-1)/3
  have h : 3*b+1=2^d*x := by unfold b;omega
  have bit : b%8=5 := by
    obtain ⟨k,hk⟩ : ∃ k, d=3+k := ⟨d-3,by omega⟩
    rw [hk,pow_add,mul_assoc] at h
    norm_num at h
    omega
  refine ⟨b,bit,by omega,?_,?_⟩
  · intro P i
    obtain ⟨k,rfl⟩ : ∃ k, d=k+1 := ⟨d-1,by omega⟩
    rw [pow_succ',mul_assoc] at h
    have a := i b
    rw [shortcutStep_of_mod_two_eq_one (by omega),show (3*b+1)/2=2^k*x by omega] at a
    have z := invariantLabel_iterate i k (2^k*x)
    rw [shortcutIterate_two_pow_mul] at z
    exact (a.trans z).symm
  · intro P i
    have a := invariantLabel_iterate i d (2^d*x-1)
    rw [shortcutIterate_two_pow_mul_sub_one] at a
    rw [show 3*b=2^d*x-1 by omega]
    exact a.symm

/-- Remove the exact residue restriction on the signed comparison.
    In the mismatched case choose one of two neighboring depths. -/
theorem signedUnit {H x d : ℕ} (deep : 4≤d) (unit : x%3≠0)
    (fee : 14*(2^(d+1)*x-1)<3*H) : Single H x (3^d*x-1) := by
  obtain ⟨k,rfl⟩ : ∃ k, d=k+1 := ⟨d-1,by omega⟩
  have a : 2^k*x%3≠0 := by
    have l : ¬(3:ℕ) ∣ 2^k := by
      intro h
      have := Nat.prime_three.dvd_of_dvd_pow h
      norm_num at this
    intro q
    exact (Nat.prime_three.dvd_mul.mp (Nat.dvd_of_mod_eq_zero q)).elim l
      (fun h => unit (Nat.mod_eq_zero_of_dvd h))
  rw [pow_succ' 2 (k+1),mul_assoc,pow_succ' 2 k,mul_assoc] at fee
  by_cases b : 2^k*x%3=2
  · apply signedDirect (by omega)
    · rw [pow_succ',mul_assoc];omega
    · rw [pow_succ',mul_assoc];omega
  have pos : 0<x := by omega
  have f := ternaryFork (3^k*x) (by positivity)
  rw [pow_succ',mul_assoc]
  rcases f with lo|hi
  · exact replaceRight lo (signedDirect (by omega) (by omega) (by omega))
  apply replaceRight hi
  rw [show 9*(3^k*x)=3^(k+1+1)*x by ring]
  apply signedDirect (by omega)
  · rw [pow_succ' 2 (k+1),mul_assoc,pow_succ' 2 k,mul_assoc];omega
  · rw [pow_succ' 2 (k+1),mul_assoc,pow_succ' 2 k,mul_assoc];omega
section RowZero
set_option maxHeartbeats 18000000

abbrev idx (m : ℕ) := 28179+294912*(18429553739542485839577+2^74*(26102966856065227459+2^65*m))
abbrev scale (m : ℕ) := 70314343944428558717+3^44*idx m
abbrev limit (m : ℕ) := 536338+9437184*(5145036718444980+2^56*idx m)
abbrev indexS (m : ℕ) := 164192021699214191939368380902692054552270329008761737869831455753+232066203043628532565045340531182604896544238770765380550355483363*m

theorem sizes (m : ℕ) :
    second (indexS m)<limit m ∧ 0<small (indexS m) ∧ 25*small (indexS m)<288*scale m := by
  unfold second small indexS limit scale idx
  norm_num
  omega

theorem leftArm (m : ℕ) : EqLabel (144*scale m-23) (second (indexS m)) := by
  intro P i
  rw [show 144*scale m-23=20620523906699450549228128223599327082997312994811928747817601755074025+29144696790227859698616493566053156289662581133737707453620255755075584*m by unfold scale idx;norm_num;omega,
      show second (indexS m)=48422197503358655773223007948774719192119147268631941638667734279059643+68439108072002577795822651466732124375249654544363959908866436309549056*m by unfold second indexS;omega]
  exact jump i 143 20620523906699450549228128223599327082997312994811928747817601755074025 29144696790227859698616493566053156289662581133737707453620255755075584 2613786806742958403202613248 48422197503358655773223007948774719192119147268631941638667734279059643 68439108072002577795822651466732124375249654544363959908866436309549056 m
    (by decide) (by decide +kernel) (by decide +kernel)

theorem rightArm (m : ℕ) : EqLabel (144*scale m-17) (gate (indexS m)) := by
  intro P i
  rw [show 144*scale m-17=20620523906699450549228128223599327082997312994811928747817601755074031+29144696790227859698616493566053156289662581133737707453620255755075584*m by unfold scale idx;norm_num;omega,
      show gate (indexS m)=9695374689316898819827763523923063129257010657638371859475677630765085+13703277223523221219433362313025801636536040755174924956117940937101787*m by unfold gate indexS;omega]
  exact jump i 158 20620523906699450549228128223599327082997312994811928747817601755074031 29144696790227859698616493566053156289662581133737707453620255755075584 79766443076872509863361 9695374689316898819827763523923063129257010657638371859475677630765085 13703277223523221219433362313025801636536040755174924956117940937101787 m
    (by decide) (by decide +kernel) (by decide +kernel)

/-- Uniformly in P, the right arm reaches the smaller rank or the left arm.
    The small rank itself does not need to be assumed here. -/
theorem rowZero (m : ℕ) :
    Link (limit m) (144*scale m-17) (small (indexS m)) ∨
    Link (limit m) (144*scale m-17) (144*scale m-23) := by
  rcases transfer (sizes m).1 with a|a
  · exact .inl fun P i e => (rightArm m P i).trans (a P i e)
  exact .inr fun P i e => ((rightArm m P i).trans (a P i e)).trans (leftArm m P i).symm

end RowZero

open B09BottomDescent B09RankInterval AdjacentSmoothTransport

/- The common source identities are included so this file can be checked
   with just the public rank interval and shortcut imports. -/
abbrev v0 (k : ℕ) := 70314343944428558717+984770902183611232881*k
abbrev H0 (k : ℕ) := 48554658198721470672658+680020773533228910772224*k
abbrev V0 (k : ℕ) := 6713+118098*(5145036718444980+72057594037927936*k)
abbrev trip (k : ℕ) := 750019668740571292981+10504222956625186484064*k

private theorem cross0 (k : ℕ) : EqLabel (48554658198721470672658+680020773533228910772224*k) (40967992855171240880059+573767527668661893464064*k) := by
  intro P inv
  exact (jump inv 15 48554658198721470672658 680020773533228910772224 20752587082923245568 9721896741998644076030 136157723851059414171648 k (by decide) (by decide +kernel) (by decide +kernel)).trans
    (jump inv 10 40967992855171240880059 573767527668661893464064 560319851238927630336 9721896741998644076030 136157723851059414171648 k (by decide) (by decide +kernel) (by decide +kernel)).symm

private theorem cross1 (k : ℕ) : EqLabel (368711935696541167920530+5163907749017957041176576*k) (10125265527997712455231+141807009914440017534864*k) := by
  intro P inv
  exact jump inv 67 368711935696541167920530 5163907749017957041176576 34992 10125265527997712455231 141807009914440017534864 k (by decide) (by decide +kernel) (by decide +kernel)

private theorem cross2 (k : ℕ) : EqLabel (436991923788493236053921+6120186961799060196950016*k) (2250059006221713878943+31512668869875559452192*k) := by
  intro P inv
  exact (jump inv 72 436991923788493236053921 6120186961799060196950016 1296 3375088509332570818415 47269003304813339178288 k (by decide) (by decide +kernel) (by decide +kernel)).trans
    (jump inv 1 2250059006221713878943 31512668869875559452192 15756334434937779726096 3375088509332570818415 47269003304813339178288 k (by decide) (by decide +kernel) (by decide +kernel)).symm

private theorem cross3 (k : ℕ) : EqLabel (2250059006221713878943+31512668869875559452192*k) (3240632247332881358674+45385907950353138057216*k) := by
  intro P inv
  exact (jump inv 1 2250059006221713878943 31512668869875559452192 15756334434937779726096 3375088509332570818415 47269003304813339178288 k (by decide) (by decide +kernel) (by decide +kernel)).trans
    (jump inv 57 3240632247332881358674 45385907950353138057216 314928 3375088509332570818415 47269003304813339178288 k (by decide) (by decide +kernel) (by decide +kernel)).symm

private theorem cross4 (k : ℕ) : EqLabel (29165690225995932228065+408473171553178242514944*k) (10125265527997712455225+141807009914440017534864*k) := by
  intro P inv
  exact jump inv 57 29165690225995932228065 408473171553178242514944 2834352 10125265527997712455225 141807009914440017534864 k (by decide) (by decide +kernel) (by decide +kernel)


theorem original {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (k : ℕ)
    (paid : Paid P (H0 k)) :
    (P (H0 k) ↔ P (144*v0 k-17)) ∧
    (P (9*H0 k-1) ↔ P (3*trip k)) ∧
    (P (3*trip k) ↔ P (144*v0 k-23)) := by
  have e := paid (40967992855171240880059+573767527668661893464064*k) (by omega) (.inl (by omega)) (by unfold H0;omega)
  have f := paid (3240632247332881358674+45385907950353138057216*k) (by omega) (.inr (.inr (by omega))) (by unfold H0;omega)
  rw [show 9*(40967992855171240880059+573767527668661893464064*k)-1=(368711935696541167920530+5163907749017957041176576*k) by omega] at e
  rw [show 9*(3240632247332881358674+45385907950353138057216*k)-1=(29165690225995932228065+408473171553178242514944*k) by omega] at f
  rw [show 144*v0 k-17=(10125265527997712455231+141807009914440017534864*k) by unfold v0;omega,
      show 144*v0 k-23=(10125265527997712455225+141807009914440017534864*k) by unfold v0;omega,
      show 9*H0 k-1=(436991923788493236053921+6120186961799060196950016*k) by unfold H0;omega,
      show 3*trip k=(2250059006221713878943+31512668869875559452192*k) by unfold trip;omega]
  exact ⟨((cross0 k P inv).trans e).trans (cross1 k P inv),cross2 k P inv,
    ((cross3 k P inv).trans f).trans (cross4 k P inv)⟩


/-- One unresolved test is allowed. The quantified witness precedes P. -/
def OneTest (k : ℕ) :=
  ∃ b : ℕ, b%8=5 ∧ 14*b < H0 k ∧ ∀ P : ℕ → Prop,
    (∀ n, P n ↔ P (shortcutStep n)) → Paid P (H0 k) → Through P (V0 k) →
      (Q P (H0 k) ↔ (P (3*b) ↔ P b))

theorem toOneTest {k e : ℕ} (pos : 0<e) (size : 25*e<288*v0 k)
    (route : Link (H0 k) (144*v0 k-17) e ∨ Link (H0 k) (144*v0 k-17) (144*v0 k-23)) :
    OneTest k := by
  have earlier {P : ℕ → Prop} (p : Paid P (H0 k)) : Earlier P (H0 k) :=
    fun c bit fee => p _ (by omega) (.inl bit) fee
  rcases route with l|r
  · refine ⟨trip k,by unfold trip;omega,by unfold trip H0;omega,?_⟩
    intro P inv paid thr
    obtain ⟨a,b,_⟩ := original inv k paid
    have t0 : P (trip k) ↔ P 1 :=
      interval inv thr (by unfold trip;omega) (.inl (by unfold V0 trip;omega))
    have t1 : P e ↔ P 1 := interval inv thr pos (.inl (by unfold v0 at size;unfold V0;omega))
    exact (iff_congr (((a.trans (l P inv (earlier paid))).trans t1).trans t0.symm) b).trans iff_comm
  · refine ⟨5,by decide,by unfold H0;omega,?_⟩
    intro P inv paid thr
    obtain ⟨a,b,c⟩ := original inv k paid
    exact iff_of_true ((a.trans (r P inv (earlier paid))).trans (b.trans c).symm)
      (thr 5 (by decide) (by unfold V0;omega))

/-- Every r = 26102966856065227459 modulo 2^65 in Q161 reduces to one test. -/
theorem fullParent (m : ℕ) : OneTest (idx m) := by
  have eq : limit m = H0 (idx m) := by unfold limit H0;omega
  have eq' : scale m = v0 (idx m) := by unfold scale v0;norm_num
  have z := rowZero m
  obtain ⟨_,a,b⟩ := sizes m
  rw [eq,eq'] at z
  rw [eq'] at b
  exact toOneTest a b z

/-! ## A rank bound for actual adjacent pairs

Both alternatives are uniform over all invariant labels satisfying Through.
Having one endpoint of rank one is enough for the B09 one-test reduction.
It does not show that the other endpoint is also of rank one.
-/

def AtOne (V x : ℕ) := ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
    Through P V → (P x ↔ P 1)
def Good (V x y : ℕ) := AtOne V x ∨ AtOne V y ∨ EqLabel x y
def Window (V a : ℕ) := Good V a (a+1)

theorem rank {V n : ℕ} (p : 0<n)
    (b : 3*n+3<4*(V+1) ∨ (n%3=1 ∧ 2*n+1<3*(V+1))) : AtOne V n :=
  fun _ i t => interval i t p b

theorem across {V x y : ℕ} (e : EqLabel x y) (g : AtOne V y) : AtOne V x :=
  fun P i t => (e P i).trans (g P i t)

theorem pull {V a b x y : ℕ} (u : EqLabel a x) (v : EqLabel b y)
    (g : Good V x y) : Good V a b := by
  rcases g with l|r|m
  · exact .inl (across u l)
  · exact .inr (.inl (across v r))
  · exact .inr (.inr fun P i => ((u P i).trans (m P i)).trans (v P i).symm)

theorem half (n : ℕ) : EqLabel (2*n) n := fun _ i => double_label i n

theorem reduceOdd (m : ℕ) : EqLabel (4*m+1) (3*m+1) := by
  intro P i
  exact (odd_label i (y:=2*(3*m+1)) (by omega) (by omega)).trans (double_label i _)

theorem cheapOdd {p V : ℕ} (res : p%9=5) (bounds : 2*p≤9*V+1)
    (bit : p%4=3) : AtOne V p := by
  let c := (2*p-1)/9
  have h : c%8=5 ∧ 2*p=9*c+1 ∧ 0<c ∧ c≤V := by unfold c;omega
  intro P i t
  have l := odd_label i (x:=3*c) (y:=p) (by omega) (by omega)
  exact (l.symm.trans (t c h.1 h.2.2.2)).trans (interval i t (by omega) (.inl (by omega)))

theorem pRank {p V : ℕ} (res : p%9=5) (b : p≤3*V) (skip : p%8≠1) : AtOne V p := by
  by_cases a : p%2=0
  · obtain ⟨m,rfl⟩ : ∃ m,p=2*m := ⟨p/2,by omega⟩
    exact across (half m) (rank (by omega) (.inr ⟨by omega,by omega⟩))
  by_cases t : p%4=3
  · exact cheapOdd res (by omega) t
  obtain ⟨m,rfl⟩ : ∃ m,p=4*m+1 := ⟨p/4,by omega⟩
  have e : EqLabel (3*m+1) m := by
    intro P i
    have l := odd_label i (x:=m) (y:=(3*m+1)/2) (by omega) (by omega)
    exact ((i _).trans (by rw [shortcutStep_of_mod_two_eq_zero (by omega : (3*m+1)%2=0)];exact l.symm))
  exact across (reduceOdd _) (across e (rank (by omega) (.inl (by omega))))

theorem cRank {V R : ℕ} (res : R%3=2) (b : R≤2*V)
    (smallR : 2*R≤3*V+2 ∨ R%4≠0 ∨ R%16=4) :
    Good V (3*R-1) (9*R-1) := by
  rcases ternaryFork R (by omega) with l|m
  · left
    apply across l
    rcases smallR with s|s|s
    · exact rank (by omega) (.inr ⟨by omega,by omega⟩)
    · by_cases o : R%2=1
      · rw [show R-1=2*((R-1)/2) by omega]
        exact across (half _) (rank (by omega) (.inl (by omega)))
      rw [show R-1=4*((R-2)/4)+1 by omega]
      exact across (reduceOdd _) (rank (by omega) (.inr ⟨by omega,by omega⟩))
    · obtain ⟨m,rfl⟩ : ∃ m,R=4*m := ⟨R/4,by omega⟩
      have h : EqLabel (4*m-1) (2*m-1) := by
        intro P i
        have x := oddRun (u:=2*m) (by omega) P i
        rw [show 2*(2*m)=4*m by omega,show 3*(2*m)=2*(3*m) by omega] at x
        exact (x.trans (base (u:=3*m) (by omega) P i).symm).trans (oddRun (u:=m) (by omega) P i).symm
      exact across h (rank (by omega) (.inl (by omega)))
  · exact .inr (.inr m)

theorem windowBound {V a : ℕ} (modulus : a%9=1) (le : a<12*V)
    (cut : a≤9*V+4 ∨ a%24≠22 ∨ a%96=22) : Window V a := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases one : a=1
    · subst a
      exact .inl fun _ _ _ => Iff.rfl
    by_cases even : a%2=0
    · obtain ⟨R,eq⟩ : ∃ R, a=6*R-2 ∧ R%3=2 := ⟨(a+2)/6,by omega⟩
      have l : EqLabel a (3*R-1) := by rw [show a=2*(3*R-1) by omega];exact half _
      have r : EqLabel (a+1) (9*R-1) := by
        rw [show a+1=2*(3*R)-1 by omega,show 9*R=3*(3*R) by omega]
        exact oddRun (by omega)
      exact pull l r (cRank eq.2 (by omega) (by omega))
    by_cases rem : a%4=1
    · obtain ⟨u,rfl⟩ : ∃ u, a=4*u+1 := ⟨a/4,by omega⟩
      have r : EqLabel (4*u+1+1) (3*u+1+1) := by
        rw [show 4*u+1+1=2*(2*u+1) by omega]
        exact fun P i => (double_label i _).trans (odd_label i (by omega) (by omega))
      exact pull (reduceOdd u) r (ih (3*u+1) (by omega) (by omega) (by omega) (.inl (by omega)))
    obtain ⟨p,h⟩ : ∃ p, a+1=4*p := ⟨(a+1)/4,by omega⟩
    by_cases skip : p%8=1
    · obtain ⟨m,rfl⟩ : ∃ m, a=3+32*m := ⟨a/32,by omega⟩
      have e : EqLabel (3+32*m) (9*m+1) := by
        intro P i
        rw [add_comm (9*m)]
        exact jump i 5 3 32 1 1 9 m rfl (by decide +kernel) (by decide +kernel)
      have f : EqLabel (3+32*m+1) (9*m+1+1) := by
        intro P i
        rw [show 3+32*m+1=4+32*m by omega,show 9*m+1+1=2+9*m by omega]
        exact jump i 5 4 32 1 2 9 m rfl (by decide +kernel) (by decide +kernel)
      exact pull e f (ih (9*m+1) (by omega) (by omega) (by omega) (.inl (by omega)))
    right
    left
    rw [h,show 4*p=2*(2*p) by omega]
    exact across (half _) (across (half _) (pRank (by omega) (by omega) skip))

theorem windowNine {V a : ℕ} (res : a%9=1) (le : a≤9*V) : Window V a :=
  windowBound res (by omega) (.inl (by omega))

end CollatzConjecture.B09ForkTransfer

/-! ## Bounds for the actual type P and type C comparisons under Through -/

namespace CollatzConjecture.B09ForkTransfer
open B09BottomDescent B09RankInterval AdjacentSmoothTransport
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

theorem pOne {V p : ℕ} (s : p%8=1) (size : p≤8*V) : Good V p (9*p-1) := by
    obtain ⟨m,rfl⟩ : ∃ m,p=1+8*m := ⟨p/8,by omega⟩
    have h := windowNine (V:=V) (a:=1+9*m) (by omega) (by omega)
    have x : EqLabel (1+8*m) (1+9*m+1) := by
      rw [show 1+9*m+1=2+9*m by omega]
      exact fun _ i => jump i 3 1 8 1 2 9 m rfl (by decide +kernel) (by decide +kernel)
    have y : EqLabel (9*(1+8*m)-1) (1+9*m) := by
      rw [show 9*(1+8*m)-1=8+72*m by omega]
      exact fun _ i => jump i 3 8 72 9 1 9 m rfl (by decide +kernel) (by decide +kernel)
    rcases pull y x h with a|a|a
    · exact .inr (.inl a)
    · exact .inl a
    · exact .inr (.inr fun P i => (a P i).symm)

theorem pThree {V p : ℕ} (res : p%9=5) (size : p≤3*V) :
    Good V p (9*p-1) := by
  by_cases s : p%8=1
  · exact pOne s (by omega)
  exact .inl (pRank res size s)

theorem pLong {V p : ℕ} (res : p%9=5) (size : 2*p≤9*V+1)
    (cut : p%32≠14 ∧ p%32≠18 ∧ p%32≠22 ∧ p%32≠30) :
    Good V p (9*p-1) := by
  by_cases s : p%8=1
  · exact pOne s (by omega)
  left
  by_cases w : p%4=3
  · exact cheapOdd res size w
  by_cases u : p%4=0
  · obtain ⟨m,rfl⟩ : ∃ m,p=4*m := ⟨p/4,by omega⟩
    rw [show 4*m=2*(2*m) by omega]
    exact across (half _) (across (half _) (rank (by omega) (.inl (by omega))))
  by_cases t : p%8=5
  · obtain ⟨m,rfl⟩ : ∃ m,p=4*m+1 := ⟨p/4,by omega⟩
    have e : EqLabel (3*m+1) m := by
      intro P i
      have l := odd_label i (x:=m) (y:=(3*m+1)/2) (by omega) (by omega)
      exact ((i _).trans (by rw [shortcutStep_of_mod_two_eq_zero (by omega : (3*m+1)%2=0)];exact l.symm))
    exact across (reduceOdd _) (across e (rank (by omega) (.inl (by omega))))
  by_cases a : p%16=10
  · obtain ⟨m,rfl⟩ : ∃ m,p=10+16*m := ⟨p/16,by omega⟩
    have e : EqLabel (10+16*m) (2+3*m) :=
      fun _ i => jump i 4 10 16 1 2 3 m rfl (by decide +kernel) (by decide +kernel)
    exact across e (rank (by omega) (.inl (by omega)))
  by_cases b : p%32=2
  · obtain ⟨m,rfl⟩ : ∃ m,p=2+32*m := ⟨p/32,by omega⟩
    have e : EqLabel (2+32*m) (1+9*m) :=
      fun _ i => jump i 5 2 32 1 1 9 m rfl (by decide +kernel) (by decide +kernel)
    exact across e (rank (by omega) (.inl (by omega)))
  have h4 := Nat.mod_mod_of_dvd p (by decide : 4 ∣ 32)
  have h16 := Nat.mod_mod_of_dvd p (by decide : 16 ∣ 32)
  have l : p%32=6 := by
    have h : p%32%4=2 := by rw [h4];omega
    have a' : p%32%16≠10 := by rw [h16];exact a
    have h' : p%32%16=2 ∨ p%32%16=6 ∨ p%32%16=14 := by
      have q := Nat.mod_mod_of_dvd (p%32) (by decide : 4 ∣ 16)
      omega
    omega
  obtain ⟨m,rfl⟩ : ∃ m,p=6+32*m := ⟨p/32,by omega⟩
  have e : EqLabel (6+32*m) (2+9*m) :=
    fun _ i => jump i 5 6 32 1 2 9 m rfl (by decide +kernel) (by decide +kernel)
  exact across e (rank (by omega) (.inl (by omega)))

theorem typeP {k p : ℕ} (res : p%9=5) (small : 19*p<H0 k)
    (bad : ¬ Good (V0 k) p (9*p-1)) :
    3*V0 k < p ∧ (p%32=14 ∨ p%32=18 ∨ p%32=22 ∨ p%32=30) := by
  have b : 2*p≤9*V0 k+1 := by unfold H0 at small;unfold V0;omega
  constructor
  · by_contra! h
    exact bad (pThree res h)
  · by_contra! h
    exact bad (pLong res b h)

theorem typeC {V K : ℕ} (res : K%9=6) (small : K≤6*V)
    (bad : ¬Good V (K-1) (3*K-1)) :
    9*V+6<2*K ∧ K%12=0 ∧ K%48≠12 := by
  obtain ⟨R,rfl⟩ : ∃ R,K=3*R := ⟨K/3,by omega⟩
  rw [show 3*(3*R)=9*R by omega] at bad
  have z : ¬ (2*R≤3*V+2 ∨ R%4≠0 ∨ R%16=4) :=
    fun a => bad (cRank (by omega) (by omega) a)
  omega

end CollatzConjecture.B09ForkTransfer

namespace CollatzConjecture.B09ForkTransfer
/-- The exceptional P residue 18 mod 32 has a stronger lower bound.
    The same rank bound works for all p equal to 2 mod 8. -/
theorem evenPrice {V p : ℕ} (r : p%8=2) (b : p≤4*V+1) :
    AtOne V p := by
  obtain ⟨m,rfl⟩ : ∃ m,p=8*m+2 := ⟨p/8,by omega⟩
  rw [show 8*m+2=2*(4*m+1) by omega]
  exact across (half _) (across (reduceOdd _) (rank (by omega) (.inr ⟨by omega,by omega⟩)))
end CollatzConjecture.B09ForkTransfer
