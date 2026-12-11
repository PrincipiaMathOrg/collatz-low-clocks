import Collatz.Community.Ledger.OriginalSparseTowerZero
import Collatz.Community.Ledger.Profile214SameCofactorTariff
import Collatz.Community.Ledger.Profile214MersenneStepExact
import Collatz.Community.Ledger.TowerJumpIsCollatz
import Collatz.Community.Ledger.AdjacentMergeRow18717
import Mathlib.Tactic.Primality.Lucas

/-! Transport from the first pure wall family to the original sparse tower.
The pure wall premise and the original sparse Below remain separate. -/
namespace CollatzConjecture.OriginalSparseWallTransfer

open Function

set_option maxRecDepth 30000
set_option maxHeartbeats 1200000
open TowerJumpIsCollatz (ss_even ss_odd)
open AdjacentMergeRow18717 (odd_run)
open TriplingOneFamilySparseRequests (Q)
open OriginalSparseTowerZero (node)
open OneFamilyChainEndToEnd (label_iterate V)

def RankFreeF1 (P : ℕ → Prop) : Prop :=
  ∀ b : ℕ, b%1458=897 → (P b ↔ P (2*b+1))

private theorem extend {a b x y z : ℕ} (h : shortcutStep^[a] x=y)
    (g : shortcutStep^[b] y=z) : shortcutStep^[a+b] x=z := by
  rw [Nat.add_comm a b,iterate_add_apply,h,g]

private theorem sibling_two (x : ℕ) : shortcutStep^[2] (4*x+1)=3*x+1 := by
  have h : shortcutStep (4*x+1)=2*(3*x+1) := by rw [ss_odd _ (by omega)]; omega
  change shortcutStep (shortcutStep (4*x+1))=_
  rw [h,AdjacentMergeRow18717.step_even]

private theorem sibling_odd (x : ℕ) (odd : x%2=1) :
    shortcutStep^[3] (4*x+1)=shortcutStep x := by
  rw [iterate_succ_apply',sibling_two,ss_even _ (by omega),ss_odd _ odd]

private theorem sibling_even (x : ℕ) (even : x%2=0) :
    shortcutStep^[3] (4*x+1)=9*(x/2)+2 := by
  rw [iterate_succ_apply',sibling_two,ss_odd _ (by omega)]
  omega

private theorem sibling_lifts {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (x : ℕ) (odd : x%2=1) (k : ℕ) :
    ∃ b, b%2=1 ∧ 3*b+1=4^k*(3*x+1) ∧ (P x ↔ P b) := by
  induction k with
  | zero => exact ⟨x,odd,by simp,Iff.rfl⟩
  | succ k ih =>
    obtain ⟨b,ob,mass,label⟩ := ih
    refine ⟨4*b+1,by omega,?_,?_⟩
    · rw [show 3*(4*b+1)+1=4*(3*b+1) by ring,mass,pow_succ]
      ring
    · have agree := label_iterate hp 3 (4*b+1)
      rw [sibling_odd b ob] at agree
      exact label.trans ((hp b).trans agree.symm)

private theorem pairs_on_one (k u : ℕ) : shortcutStep^[2*k] (1+4^k*u)=1+3^k*u := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have s : shortcutStep^[2] (1+4^(k+1)*u)=1+4^k*(3*u) := by
      have f : (4:ℕ)^(k+1)*u=4*(4^k*u) := by rw [pow_succ]; ring
      have one : shortcutStep (1+4^(k+1)*u)=2*(1+3*(4^k*u)) := by
        rw [f,ss_odd _ (by omega)]
        omega
      change shortcutStep (shortcutStep (1+4^(k+1)*u))=_
      rw [one,AdjacentMergeRow18717.step_even]
      ring
    have result := extend s (ih (3*u))
    rwa [show 2+2*k=2*(k+1) by omega,
      show (3:ℕ)^k*(3*u)=3^(k+1)*u by rw [pow_succ]; ring] at result

/-- The complete F1 domain in coordinates at an arbitrary positive odd start. -/
theorem rankFreeF1_iff_lift {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n)) :
    RankFreeF1 P ↔ (∀ x k : ℕ, 0<x → x%2=1 →
      4^k*(3*x+1) ≡ 2692 [MOD 2187] → (P x ↔ P (1+3^k*(3*x+1)))) := by
  constructor
  · intro wall x k xpos odd mod
    obtain ⟨b,ob,mass,left⟩ := sibling_lifts hp x odd k
    rw [←mass] at mod
    change (3*b+1)%2187=2692%2187 at mod
    have here : b%1458=897 := by omega
    have step : shortcutStep (2*b+1)=1+4^k*(3*x+1) := by
      rw [←mass,ss_odd _ (by omega)]
      omega
    have r := hp (2*b+1)
    rw [step] at r
    have trail := label_iterate hp (2*k) (1+4^k*(3*x+1))
    rw [pairs_on_one] at trail
    exact left.trans ((wall b here).trans (r.trans trail))
  · intro h b shape
    have odd : b%2=1 := by omega
    have mod : 4^0*(3*b+1) ≡ 2692 [MOD 2187] := by
      change (4^0*(3*b+1))%2187=2692%2187
      omega
    have L := h b 0 (by omega) odd mod
    have R := hp (2*b+1)
    rw [ss_odd _ (by omega),show (3*(2*b+1)+1)/2=1+3^0*(3*b+1) by omega] at R
    exact L.trans R.symm

private theorem pow4_mod3 (k : ℕ) : (4:ℕ)^k%3=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ,Nat.mul_mod,ih]

private theorem pow3_mod2 (k : ℕ) : (3:ℕ)^k%2=1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ,Nat.mul_mod,ih]

private theorem shifted_transport {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (wall : RankFreeF1 P) {u k : ℕ} (up : 0<u)
    (hex : 4^k*u ≡ 673 [MOD 2187]) :
    P u ↔ P (1+4*(3^k*u)) := by
  have h3 := hex.of_dvd (by decide : 3∣2187)
  change (4^k*u)%3=673%3 at h3
  rw [Nat.mul_mod,pow4_mod3] at h3
  have um : u%3=1 := by omega
  obtain ⟨x,xm⟩ : ∃ x, 3*x+1=4*u := ⟨(4*u-1)/3,by omega⟩
  have odd : x%2=1 := by omega
  have nx : 0<x := by omega
  have cond : 4^k*(3*x+1) ≡ 2692 [MOD 2187] := by
    rw [xm,show 4^k*(4*u)=4*(4^k*u) by ring]
    exact hex.mul_left _
  have X := hp x
  rw [ss_odd _ odd,xm,show (4*u)/2=2*u by omega] at X
  have two := hp (2*u)
  rw [AdjacentMergeRow18717.step_even] at two
  have L := (rankFreeF1_iff_lift hp).mp wall x k nx odd cond
  rw [xm,show 3^k*(4*u)=4*(3^k*u) by ring] at L
  exact (X.trans two).symm.trans L

theorem cofactor_transport_odd {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (wall : RankFreeF1 P) {u k : ℕ} (up : 0<u) (odd : u%2=1)
    (eligible : 4^k*u ≡ 673 [MOD 2187]) : P u ↔ P (3^k*u) := by
  have par : (3^k*u)%2=1 := by rw [Nat.mul_mod,pow3_mod2,odd]
  have L := shifted_transport hp wall up eligible
  have R := label_iterate hp 3 (4*(3^k*u)+1)
  rw [sibling_odd _ par] at R
  rw [Nat.add_comm 1] at L
  exact L.trans (R.trans (hp _).symm)

theorem cofactor_transport_even {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (wall : RankFreeF1 P) {u k : ℕ} (up : 0<u) (even : u%2=0)
    (eligible : 4^k*u ≡ 673 [MOD 2187]) : P u ↔ P (9*3^k*(u/2)+2) := by
  have half : u=2*(u/2) := by omega
  have parity : (3^k*u)%2=0 := by rw [Nat.mul_mod,even]; simp
  have part : (3^k*u)/2=3^k*(u/2) := by
    conv_lhs => rw [half,show 3^k*(2*(u/2))=2*(3^k*(u/2)) by ring]
    omega
  have L := shifted_transport hp wall up eligible
  have R := label_iterate hp 3 (4*(3^k*u)+1)
  rw [sibling_even _ parity,part,show 9*(3^k*(u/2))=9*3^k*(u/2) by ring] at R
  rw [Nat.add_comm 1] at L
  exact L.trans R

/-- On every original cofactor the eligible wall transport supplies the
indicated successor comparison, without modifying the original rank. -/
theorem transport_profile {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (wall : RankFreeF1 P) {w k : ℕ} (wp : 0<w)
    (eligible : 2*4^k*w ≡ 673 [MOD 2187]) : P w ↔ P (9*3^k*w+2) := by
  have e : 4^k*(2*w) ≡ 673 [MOD 2187] := by
    rw [show 4^k*(2*w)=2*4^k*w by ring]
    exact eligible
  have L := cofactor_transport_even hp wall (k:=k) (u:=2*w) (by omega) (by omega) e
  have h : (2*w)/2=w := by omega
  rw [h] at L
  have H := hp (2*w)
  rw [AdjacentMergeRow18717.step_even] at H
  exact H.symm.trans L

theorem original_gate {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (wall : RankFreeF1 P) (i k : ℕ) (eligible : 2*4^k*(5+72*i) ≡ 673 [MOD 2187]) :
    Q P (10+144*i) ↔ (P (27*(5+72*i)-1) ↔ P (9*3^k*(5+72*i)+2)) := by
  let w := 5+72*i
  have orig : Q P (10+144*i) ↔ (P (27*w-1) ↔ P w) := by
    simpa only [OriginalSparseTowerZero.comparison,node,show (3:ℕ)^(1+2)=27 by decide] using
      (OriginalSparseTowerZero.gate_iff_zero hp (B:=10+144*i) (a:=1) (w:=w)
        (odd:=by dsimp [w]; omega) (form:=by dsimp [w]; norm_num; omega))
  have next := transport_profile hp wall (w:=w) (k:=k) (by dsimp [w]; omega) eligible
  exact orig.trans ⟨fun h => h.trans next, fun h => h.trans next.symm⟩


private theorem pow4_mod9 (k : ℕ) : 4^k ≡ 4^(k%3) [MOD 9] := by
  have C : (4:ℕ)^3 ≡ 1 [MOD 9] := by decide
  conv_lhs => rw [←Nat.mod_add_div k 3,pow_add,pow_mul]
  simpa using (C.pow (k/3)).mul_left (4^(k%3))

theorem exponent_class {w k : ℕ} (hw : w%9=5) (h : 2*4^k*w ≡ 673 [MOD 2187]) :
    k%3=2 := by
  have H := h.of_dvd (by decide : 9∣2187)
  have e := ((pow4_mod9 k).mul_left 2).mul_right w
  have g := e.symm.trans H
  change (2*4^(k%3)*w)%9=673%9 at g
  rw [Nat.mul_mod _ w 9,hw] at g
  have cases : k%3=0 ∨ k%3=1 ∨ k%3=2 := by omega
  rcases cases with a|b|c
  · rw [a] at g
    norm_num at g
  · rw [b] at g
    norm_num at g
  · exact c

private theorem mass_eq (i : ℕ) : 27*(5+72*i)+1=8*(17+243*i) := by omega

theorem t_class_two (i : ℕ) (h : 2*4^2*(5+72*i) ≡ 673 [MOD 2187]) :
    (17+243*i) ≡ 51047 [MOD 59049] := by
  change 32*(5+72*i) ≡ 673 [MOD 2187] at h
  have m := h.mul_left' 27
  have cmp : (27*673+32) ≡ 256*51047 [MOD 59049] := by decide
  have eq : 27*(32*(5+72*i))+32=256*(17+243*i) := by
    calc
      _ = 32*(27*(5+72*i)+1) := by ring
      _ = _ := by rw [mass_eq]; ring
  have add := (m.add_right 32).trans cmp
  rw [eq] at add
  exact Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 59049 256=1) add

/-- With the two available initial arms, the shortest wall transport
lands exactly two levels above the original sparse endpoint. -/
theorem two_tower_exits {i d q : ℕ} (qp : 0<q) (phase : 17+243*i=2^d*q) :
    shortcutStep^[d+3] (27*(5+72*i)-1)=node (d+2) q ∧
      shortcutStep^[d+3] (81*(5+72*i)+2)=node (d+4) q := by
  let t := 17+243*i
  have F : 27*(5+72*i)-1=2*(4*t-1) := by
    have h := mass_eq i
    change 27*(5+72*i)+1=8*t at h
    have : 0<t := by dsimp [t]; omega
    omega
  have low : shortcutStep (27*(5+72*i)-1)=2^(d+2)*q-1 := by
    rw [F,AdjacentMergeRow18717.step_even]
    change 4*(17+243*i)-1=_
    rw [phase,pow_add]
    ring
  have up : 81*(5+72*i)+2=2^(d+3)*(3*q)-1 := by
    have M : 81*(5+72*i)+2=24*(17+243*i)-1 := by omega
    rw [M,phase,pow_add]
    ring
  have l := extend (a:=1) (b:=d+2) low (odd_run (d+2) q qp)
  rw [show 1+(d+2)=d+3 by omega] at l
  have r := odd_run (d+3) (3*q) (by positivity)
  rw [←up,show (3:ℕ)^(d+3)*(3*q)=3^(d+4)*q by
    rw [show d+4=(d+3)+1 by omega,pow_succ]; ring] at r
  exact ⟨l,r⟩

private theorem offset_gt {k : ℕ} (large : 5 ≤ k) : 2^(k+1)<3^(k-1)-2 := by
  obtain ⟨r,rfl⟩ : ∃ r, k=5+r := ⟨k-5,by omega⟩
  induction r with
  | zero => decide
  | succ r ih =>
    have two : (2:ℕ)^(5+(r+1)+1)=2*2^(5+r+1) := by
      rw [show 5+(r+1)+1=(5+r+1)+1 by omega,pow_succ]
      ring
    have three : (3:ℕ)^(5+(r+1)-1)=3*3^(5+r-1) := by
      rw [show 5+(r+1)-1=(5+r-1)+1 by omega,pow_succ]
      ring
    rw [two,three]
    omega

/-- Every longer exponent in the eligible class drops to a lower grade
if this signed prefix and all-odd landing grammar applies. -/
theorem signed_far_exit {i d q k l odds : ℕ} (qp : 0<q)
    (phase : 17+243*i=2^d*q) (large : 5 ≤ k) (room : l ≤ d+3)
    (cert : TriplingSignedClock (3^(k-1)-2) 1 l odds) :
    ∃ g ≤ d, shortcutStep^[d+3] (9*3^k*(5+72*i)+2)=node g q := by
  have power : 3^k=3^(k-1)*3 := by
    conv_lhs => rw [show k=(k-1)+1 by omega,pow_succ]
  have upper : (9:ℕ)*3^k*(5+72*i)+2=
      2^(d+3)*3^(k-1)*q-(3^(k-1)-2) := by
    have L : 9*3^k*(5+72*i)=3^(k-1)*(27*(5+72*i)) := by rw [power]; ring
    have R : 2^(d+3)*3^(k-1)*q=3^(k-1)*(8*(17+243*i)) := by
      rw [phase,pow_add]
      ring
    have exactMass := congrArg (3^(k-1)*·) (mass_eq i)
    rw [Nat.mul_add,mul_one,←L,←R] at exactMass
    have z : 2 ≤ (3:ℕ)^(k-1) := by
      have b : 3^1 ≤ (3:ℕ)^(k-1) := Nat.pow_le_pow_right (by decide : 0<(3:ℕ)) (by omega)
      omega
    omega
  have q1 : 3^(k-1) ≤ 2^(d+3)*3^(k-1)*q := calc
    _ ≤ 2^(d+3)*3^(k-1) := Nat.le_mul_of_pos_left _ (by positivity)
    _ ≤ _ := Nat.le_mul_of_pos_right _ qp
  have lift : 3^(k-1)-2<2^(d+3)*3^(k-1)*q := by
    have : 0<(3:ℕ)^(k-1) := by positivity
    omega
  have budget := TriplingSignedEvenBudget.offset_le cert
  have atLeast : k+2 ≤ l-odds := by
    by_contra! few
    have compare : (2:ℕ)^(l-odds) ≤ 2^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact (not_lt_of_ge (budget.trans compare)) (offset_gt large)
  have bound : odds ≤ l := by
    have eq := (TriplingSignedEvenBudget.of_signed_clock cert).2
    omega
  have e : k-1+odds+(d+3-l) ≤ d := by omega
  refine ⟨_,e,?_⟩
  rw [upper]
  exact Profile214SameCofactorTariff.signed_tower_exit qp room lift cert


/-- Shifted raw upper grade, so 1 means an upper grade of V and 0
means V−1. The lower-offset test below uses cuts from eleven levels
below the raw upper grade up to, but excluding, that grade. -/
structure Raw224 where
  height : ℕ
  exponent : ℕ
  theta : ℕ
  gradeShift : ℕ

def raw224 : Fin 18 → Raw224 := ![
  ⟨3,3,17,3⟩, ⟨4,5,77,1⟩, ⟨5,4,13,2⟩, ⟨6,4,7,1⟩,
  ⟨7,6,31,0⟩, ⟨8,5,5,3⟩, ⟨9,7,23,1⟩, ⟨10,7,13,0⟩,
  ⟨11,8,19,0⟩, ⟨12,6,1,4⟩, ⟨13,8,5,1⟩, ⟨14,9,7,2⟩,
  ⟨15,10,11,1⟩, ⟨16,10,7,0⟩, ⟨17,9,1,3⟩, ⟨18,11,5,1⟩,
  ⟨19,10,1,2⟩, ⟨21,11,1,2⟩]

/-- An arithmetic enlargement of the documented raw wall table. Row 303
starts at four, and its height five has no documented crossing. -/
inductive DocumentedRaw : ℕ → ℕ → Prop where
  | row224 (row : Fin 18) (n k : ℕ)
      (physical : 2^(raw224 row).height*n=56+72*k) :
      DocumentedRaw (3^(raw224 row).exponent*n+(raw224 row).theta) (raw224 row).gradeShift
  | row303 (a n k : ℕ) (four : 4 ≤ a) (excluded : a≠5)
      (physical : 2^a*n=272+432*k) :
      DocumentedRaw (3^(a/2)*n+1) (2-a%2)
  | row314 (a n k : ℕ) (one : 1 ≤ a)
      (physical : 2^a*n=46+162*k) :
      DocumentedRaw (3^(a/2+1+a%2)*n+1) (1+a%2)

/-- The lower-offset enlargement, using only offsets strictly below the
raw upper grade. Multiplication by 2^12 removes the negative offsets and
preserves congruence information modulo 243. For both orders of the
tower grades see `OriginalSparseTwoSidedWallCuts`. -/
def DocumentedCut (mass : ℕ) : Prop :=
  ∃ X g, DocumentedRaw X g ∧ ∃ j : Fin 11,
    2^12*mass ≡ 2^(g+j.val)*X [MOD 243]

private abbrev RejectsCuts (X g : ℕ) : Prop :=
  ∀ j : Fin 11, ∀ a : Fin 4,
    (2^(g+j.val)*X)%243 ≠ (2^12*(17*2^a.val))%243

private theorem reduced {n e θ m : ℕ} (bound : 5 ≤ e+m) :
    3^e*(n%3^m)+θ ≡ 3^e*n+θ [MOD 243] := by
  have dv : 243∣3^e*3^m := by
    rw [←pow_add]
    exact Nat.pow_dvd_pow 3 bound
  exact ((((Nat.mod_modEq n (3^m)).mul_left' (3^e)).of_dvd dv).add_right θ)

private theorem reduce_shell {a n m β s k : ℕ} (h : 2^a*n=β+s*k) (dv : 3^m∣s) :
    (2^a*(n%3^m))%(3^m)=β%(3^m) := by
  have mul := (Nat.mod_modEq n (3^m)).mul_left (2^a)
  rw [h] at mul
  change (2^a*(n%3^m))%(3^m)=(β+s*k)%(3^m) at mul
  have zero : (s*k)%(3^m)=0 := Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd dv _)
  rw [Nat.add_mod,zero,add_zero,Nat.mod_mod] at mul
  exact mul

private theorem rejects_of_mod {X Y g : ℕ} (mod : X ≡ Y [MOD 243])
    (test : RejectsCuts X g) : RejectsCuts Y g := by
  intro j a hit
  have same := mod.mul_left (2^(g+j.val))
  rw [Nat.ModEq,hit] at same
  exact test j a same

private theorem check224 : ∀ (r : Fin 18) (n : Fin 9),
    (2^(raw224 r).height*n.val)%9=56%9 →
    RejectsCuts (3^(raw224 r).exponent*n.val+(raw224 r).theta) (raw224 r).gradeShift := by
  decide +kernel

private theorem check303 : ∀ (a : Fin 10) (n : Fin 27),
    4 ≤ a.val → a.val≠5 → (2^a.val*n.val)%27=272%27 →
    RejectsCuts (3^(a.val/2)*n.val+1) (2-a.val%2) := by
  decide +kernel

private theorem check314 : ∀ (a : Fin 7) (n : Fin 81),
    1 ≤ a.val → (2^a.val*n.val)%81=46%81 →
    RejectsCuts (3^(a.val/2+1+a.val%2)*n.val+1) (1+a.val%2) := by
  decide +kernel

private theorem checks_one : RejectsCuts 1 1 ∧ RejectsCuts 1 2 := by decide +kernel

private theorem rejects_one {g : ℕ} (h : g=1 ∨ g=2) : RejectsCuts 1 g := by
  rcases h with rfl|rfl
  · exact checks_one.1
  · exact checks_one.2

private theorem all_documented_raw {X g : ℕ} (raw : DocumentedRaw X g) :
    RejectsCuts X g := by
  cases raw with
  | row224 row n k h =>
    let s := raw224 row
    let nr : Fin 9 := ⟨n%9,Nat.mod_lt _ (by decide)⟩
    have m := reduce_shell (m:=2) h (by decide)
    have range : 3 ≤ s.exponent := (show ∀ a : Fin 18, 3 ≤ (raw224 a).exponent by decide +kernel) row
    exact rejects_of_mod (reduced (e:=s.exponent) (m:=2) (n:=n) (θ:=s.theta) (by omega))
      (check224 row nr m)
  | row303 a n k lower excluded h =>
    by_cases small : a<10
    · let age : Fin 10 := ⟨a,small⟩
      let nr : Fin 27 := ⟨n%27,Nat.mod_lt _ (by decide)⟩
      have m := reduce_shell (m:=3) h (by decide)
      exact rejects_of_mod (reduced (e:=a/2) (m:=3) (n:=n) (θ:=1) (by omega))
        (check303 age nr lower excluded m)
    · have d : 243∣3^(a/2)*n :=
        Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (by omega : 5 ≤ a/2)) _
      exact rejects_of_mod (d.zero_modEq_nat.add_right 1) (rejects_one (by omega))
  | row314 a n k lower h =>
    by_cases small : a<7
    · let age : Fin 7 := ⟨a,small⟩
      let nr : Fin 81 := ⟨n%81,Nat.mod_lt _ (by decide)⟩
      have m := reduce_shell (m:=4) h (by decide)
      exact rejects_of_mod (reduced (e:=a/2+1+a%2) (m:=4) (n:=n) (θ:=1) (by omega))
        (check314 age nr lower m)
    · have d : 243∣3^(a/2+1+a%2)*n :=
        Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 3 (by omega : 5 ≤ a/2+1+a%2)) _
      exact rejects_of_mod (d.zero_modEq_nat.add_right 1) (rejects_one (by omega))

/-- Every cut in the lower-offset enlargement misses all four bottom mass
classes of the original same-column transfer. The offsets at or above
the raw upper grade are covered separately by `OriginalSparseTwoSidedWallCuts`. -/
theorem no_documented_cut {mass : ℕ} (cut : DocumentedCut mass) (a : Fin 4) :
    mass % 243 ≠ 17*2^a.val := by
  rintro eq
  obtain ⟨X,g,raw,j,hm⟩ := cut
  have target : mass ≡ (17*2^a.val) [MOD 243] := by
    have range : ∀ a : Fin 4, 17*2^a.val<243 := by decide +kernel
    change mass%243=(17*2^a.val)%243
    rw [Nat.mod_eq_of_lt (range a)]
    exact eq
  exact all_documented_raw raw j a (hm.symm.trans (target.mul_left (2^12)))

theorem original_cut_missing (i : ℕ) (a : Fin 4) :
    ¬ DocumentedCut (2^a.val*(17+243*i)) := by
  intro h
  apply no_documented_cut h a
  have small : ∀ a : Fin 4, 17*2^a.val<243 := by decide +kernel
  have fold : 2^a.val*(17+243*i)=17*2^a.val+243*(2^a.val*i) := by ring
  rw [fold,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (small a)]


section Mersenne

open TriplingOneFamilySparseRequests
open TriplingMersenneSupport
open TriplingProfile214MersenneTower

abbrev rayIndex (s : ℕ) : ℕ := 231+243*s

private abbrev row12172 : RequestRay := ⟨507903,497664,150490,147456⟩

private theorem row12172_mem : row12172 ∈ paperRequests := by
  change row12172 ∈ initialRequests ++ chunks.flatMap OneFamilyPaperRequestBounds.decodeChunk
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  have ix : 190<chunks.length := by decide +kernel
  refine ⟨chunks[190]!, ?_, ?_⟩
  · rw [getElem!_pos chunks 190 ix]
    exact List.getElem_mem ix
  · have check :
        (OneFamilyPaperRequestBounds.decodeChunk (chunks[190]!))[10]? = some row12172 := by
      decide +kernel
    exact List.mem_of_getElem? check

private theorem drops_stays (n y fuel : ℕ) (h : ∀ j ≤ fuel, n ≤ shortcutStep^[j] y) :
    drops n fuel y=false := by
  induction fuel generalizing y with
  | zero =>
    have start : n ≤ y := by simpa using h 0 (by omega)
    simp [drops,show ¬(0<y ∧ y<n) by omega]
  | succ f ih =>
    have start : n ≤ y := by simpa using h 0 (by omega)
    have rest : ∀ j ≤ f, n ≤ shortcutStep^[j] (shortcutStep y) := by
      intro j bound
      rw [←iterate_succ_apply]
      exact h (j+1) (by omega)
    simp [drops,show ¬(0<y ∧ y<n) by omega,ih _ rest]

private theorem full_odd_survival (a : ℕ) :
    drops (2^a-1) (Nat.size (2^a-1)) (2^a-1)=false := by
  apply drops_stays
  have size : Nat.size (2^a-1) ≤ a := Nat.size_le.mpr (Nat.sub_lt (by positivity) (by decide))
  intro j hj
  have cap : j ≤ a := hj.trans size
  have shape : (2:ℕ)^a=2^j*2^(a-j) := by
    conv_lhs => rw [show a=j+(a-j) by omega,pow_add]
  rw [shape,odd_run _ _ (by positivity)]
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _)) _

/-- Row 12172 certifies the genuine sparse parents on the whole selected
Mersenne subray, including the last bit-length iterate. -/
theorem mersenne_genuine (s : ℕ) : S (Bt (rayIndex s)) := by
  let j := rayIndex s
  let i := kt j
  let d := 33+162*j
  have phase : 17+243*i=2^d := by dsimp [d,i]; rw [Nat.add_comm,kt_spec]
  have dv : 1024∣17+243*i := by
    rw [phase]
    exact Nat.pow_dvd_pow 2 (by dsimp [d]; omega : 10 ≤ d)
  have m : 17+243*1045 ≡ 17+243*i [MOD 1024] :=
    (show 1024∣17+243*1045 by decide).modEq_zero_nat.trans dv.zero_modEq_nat
  have iMod := Nat.ModEq.cancel_left_of_coprime (by decide : Nat.gcd 1024 243=1)
    (Nat.ModEq.add_left_cancel' 17 m)
  have bound : 1045 ≤ i := by
    have lt : (2:ℕ)^18 ≤ 2^d := Nat.pow_le_pow_right (by decide) (by dsimp [d]; omega)
    rw [←phase] at lt
    norm_num at lt
    omega
  obtain ⟨v,hv⟩ := (Nat.modEq_iff_dvd' bound).mp iMod
  have eq : i=1045+1024*v := by omega
  have parentEq : parent row12172 v=Bt j := by
    rw [Bt_eq]
    change parent row12172 v=10+144*i
    dsimp [parent,row12172]
    omega
  have sourceEq : source row12172 v=2^(d+1)-1 := by
    rw [pow_succ,←phase]
    dsimp [source,row12172]
    omega
  change S (Bt j)
  rw [←parentEq]
  apply sparse_of_request row12172_mem (by decide)
  · rw [parentEq,Bt_eq]
    omega
  · rw [sourceEq]
    exact full_odd_survival _

private theorem mersenne_t_class (s : ℕ) :
    (17+243*kt (rayIndex s)) ≡ 51047 [MOD 59049] := by
  rw [Nat.add_comm,kt_spec,show 33+162*rayIndex s=37455+39366*s by dsimp [rayIndex]; omega,
    pow_add,pow_mul]
  have base : 2^37455 ≡ 51047 [MOD 59049] := by
    change (2:ℕ)^37455%59049=51047%59049
    rw [←Mathlib.Tactic.Primality.powMod_def]
    decide +kernel
  have period : 2^39366 ≡ 1 [MOD 59049] := by
    change (2:ℕ)^39366%59049=1%59049
    rw [←Mathlib.Tactic.Primality.powMod_def]
    decide +kernel
  simpa using base.mul (period.pow s)

private theorem t_class_two_rev (i : ℕ) (h : (17+243*i) ≡ 51047 [MOD 59049]) :
    2*4^2*(5+72*i) ≡ 673 [MOD 2187] := by
  change 32*(5+72*i) ≡ 673 [MOD 2187]
  have eq : 27*(32*(5+72*i))+32=256*(17+243*i) := by
    calc
      _ = 32*(27*(5+72*i)+1) := by ring
      _ = _ := by rw [mass_eq]; ring
  have C : 256*51047 ≡ 27*673+32 [MOD 59049] := by decide
  have add := (h.mul_left 256).trans C
  rw [←eq,Nat.add_comm _ 32,Nat.add_comm (27*673) 32] at add
  exact Nat.ModEq.mul_left_cancel' (by decide : 27≠0) (Nat.ModEq.add_left_cancel' 32 add)

/-- F1 anchors the displaced higher grade on the original Mersenne subray,
with the actual sparse rank and the original Below. -/
theorem mersenne_high_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    (wall : RankFreeF1 P) (s : ℕ)
    (below : TriplingAgreementBelowWith V P (Bt (rayIndex s))) :
    P (node (37+162*rayIndex s) 1) ↔ P 1 := by
  let j := rayIndex s
  let i := kt j
  let d := 33+162*j
  let w := 5+72*i
  have index : 17+243*i=2^d*1 := by dsimp [d,i]; rw [Nat.add_comm,kt_spec,mul_one]
  have eligible := t_class_two_rev i (mersenne_t_class s)
  have paid := paid_one j (by dsimp [j,rayIndex]; omega)
  have lo := label_iterate hp (7+2*(15+81*j)) (Bt j)
  rw [parent_exit] at lo
  have wallet := OriginalSparseSourceWallet.label_of_sourceWallet hp (mersenne_genuine s) below
    (by positivity : 0<1+3^(15+81*j)) (OriginalSparseSourceWallet.sourceWallet_of_fee paid)
  have bw := hp (Bt j)
  have Bform : Bt j=2*w := by rw [Bt_eq]; dsimp [w,i]; omega
  rw [Bform,AdjacentMergeRow18717.step_even,←Bform] at bw
  have phi := transport_profile hp wall (w:=w) (k:=2) (by dsimp [w]; omega) eligible
  change (P w ↔ P (81*w+2)) at phi
  have upper := label_iterate hp (d+3) (81*w+2)
  have exits := (two_tower_exits (i:=i) (d:=d) (q:=1) (by decide) index).2
  change shortcutStep^[d+3] (81*w+2)=node (d+4) 1 at exits
  rw [exits] at upper
  rw [show d+4=37+162*j by dsimp [d]; omega] at upper
  exact upper.symm.trans (phi.symm.trans (bw.symm.trans (lo.trans wallet)))

theorem mersenne_cut_missing (s : ℕ) :
    (3:ℕ)^(36+162*rayIndex s)%4=1 ∧
      ¬DocumentedCut (2^(36+162*rayIndex s)) := by
  let j := rayIndex s
  let i := kt j
  let d := 33+162*j
  have H : 36+162*j=d+3 := by dsimp [d]; omega
  have eq : 2^(d+3)=2^(3:ℕ)*(17+243*i) := by
    rw [pow_add,show 17+243*i=2^d by dsimp [d,i]; rw [Nat.add_comm,kt_spec],Nat.mul_comm]
  change (3:ℕ)^(36+162*j)%4=1 ∧ ¬DocumentedCut (2^(36+162*j))
  rw [H,eq]
  constructor
  · have even : d+3=2*(18+81*j) := by dsimp [d]; omega
    rw [even,pow_mul,Nat.pow_mod]
    norm_num
  · exact original_cut_missing i ⟨3,by decide⟩

end Mersenne

#print axioms rankFreeF1_iff_lift
#print axioms original_gate
#print axioms two_tower_exits
#print axioms signed_far_exit
#print axioms no_documented_cut
#print axioms mersenne_genuine
#print axioms mersenne_high_label
#print axioms mersenne_cut_missing

end CollatzConjecture.OriginalSparseWallTransfer
