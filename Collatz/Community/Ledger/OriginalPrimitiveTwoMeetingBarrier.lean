import Collatz.Community.Ledger.OriginalPrimitiveTwoContacts

/-! # Independent meeting clocks on the two successive funded returns

The odd upper tower forces the common lower orbit to follow the ordinary
cycle through one. Every lower state stays below the row-zero source for
longer than the binary horizon of its own parent.
-/
namespace CollatzConjecture.OriginalPrimitiveTwoMeetingBarrier

open Function OriginalPrimitiveTwoContacts
open OriginalRowZeroInheritedCallback (rowSource source_upper upper_floor)
open OriginalSinglePairReduction (upper)
open OriginalRowZeroPrimitiveChains (RowLive)
local notation "T" => shortcutStep
set_option Elab.async false
set_option maxRecDepth 16000

/-- The upper value at the clock of the shared lower contact. -/
def high (v : ℕ) := T^[45] (upper (B v))

theorem high_balance (v : ℕ) : high v+1082764=3^14*common v := by
  have shape : upper (B v)=5696898441209+2^45*(9*3^16*v) := by
    unfold upper B b₀
    omega
  rw [high,shape,shortcutIterate_add_pow,show T^[45] 5696898441209=11112328190564 by decide +kernel,
    show shortcutSlope 45 5696898441209=3^29 by decide +kernel,common]
  omega

/-- The 31-step trace at the positive rational center cancels the exact
ternary multiplier between the two arms. -/
theorem lift (v : ℕ) (near : 2^31 ∣ high v+1) :
    T^[31] (common v)=1+(high v+1)/2^31 := by
  obtain ⟨z,hz⟩:=near
  have balance:=high_balance v
  have mass : 3^14*common v=1082763+2^31*z := by omega
  have eqn : 3^14*common v ≡ 1082763 [MOD 2^31] := by
    rw [mass];exact Nat.add_modulus_mul_modEq_iff.mpr Nat.ModEq.rfl
  have seed : 3^14*286934051 ≡ 1082763 [MOD 2^31] := by decide +kernel
  have ph:=(Nat.ModEq.cancel_left_of_coprime (by decide +kernel : (2^31).gcd (3^14)=1) (eqn.trans seed.symm))
  let b:=common v/2^31
  have repr : common v=286934051+2^31*b := by
    have div:=Nat.mod_add_div (common v) (2^31)
    change common v%2147483648=286934051 at ph
    dsimp only [b]
    omega
  rw [repr,shortcutIterate_add_pow,show T^[31] 286934051=639073 by decide +kernel,
    show shortcutSlope 31 286934051=3^14 by decide +kernel]
  omega

theorem lift_tail {v H w : ℕ} (near : high v+1=2^(31+H)*w) :
    T^[31] (common v)=1+2^H*w := by
  rw [pow_add, Nat.mul_assoc] at near
  rw [lift v ⟨2^H*w,near⟩,near,Nat.mul_div_cancel_left _ (by decide : 0<(2:ℕ)^31)]

private theorem growth {j K x : ℕ} (hj : j≤K) :
    2^K*(T^[j] x+1)≤3^K*(x+1) := by
  have base : 2^j*(T^[j] x+1)≤3^j*(x+1) := calc
    _ ≤ shortcutSlope j x*x+3^j := (shortcutIterate_add_one_bounds j x).2
    _ ≤ 3^j*x+3^j := Nat.add_le_add_right (Nat.mul_le_mul_right _ (shortcutSlope_le_three_pow j x)) _
    _ = _ := by ring
  calc
    _ = 2^(K-j)*(2^j*(T^[j] x+1)) := by rw [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel hj]
    _ ≤ 3^(K-j)*(3^j*(x+1)) := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) base
    _ = _ := by rw [←Nat.mul_assoc,←pow_add,Nat.sub_add_cancel hj]

private theorem one_even (k z : ℕ) : T^[2*k] (1+2^(2*k)*z)=1+3^k*z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have two (a : ℕ) : T^[2] (1+2^2*a)=1+3*a := by
      rw [shortcutIterate_add_pow,show T^[2] 1=1 by decide,show shortcutSlope 2 1=3 by decide]
    rw [Nat.mul_succ,iterate_add_apply,pow_add]
    rw [show 1+2^(2*k)*2^2*z=1+2^2*(2^(2*k)*z) by ring,two,
      show 1+3*(2^(2*k)*z)=1+2^(2*k)*(3*z) by ring,ih,pow_succ]
    ring

/-- Six clocks near one pay for two arbitrary clocks. The exact
comparison of slopes is 3^5 ≤ 2^8. -/
theorem one_reserve (q w : ℕ) (positive : 0<w) {i : ℕ} (clock : i≤8*q) :
    T^[i] (1+2^(6*q)*w)≤3*(1+2^(6*q)*w) := by
  by_cases early : i≤6*q
  · let k:=i/2
    have near : 2*k≤6*q := by dsimp only [k];omega
    let v:=2^(6*q-2*k)*w
    have mass : 2^(6*q)*w=2^(2*k)*v := by
      dsimp only [v];rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le near]
    have slope : 3^k≤2^(2*k) := by rw [pow_mul];exact Nat.pow_le_pow_left (by decide) _
    have low : T^[2*k] (1+2^(6*q)*w)≤1+2^(6*q)*w := by
      rw [mass,one_even];exact Nat.add_le_add_left (Nat.mul_le_mul_right _ slope) _
    have rem : i-2*k≤1 := by dsimp only [k];omega
    have order : i=(i-2*k)+2*k := by dsimp only [k];omega
    have bound := growth (x:=T^[2*k] (1+2^(6*q)*w)) rem
    rw [←iterate_add_apply,←order] at bound
    omega
  · have rem : i-6*q≤2*q := by omega
    have order : i=(i-6*q)+6*q := by omega
    have point : T^[6*q] (1+2^(6*q)*w)=1+3^(3*q)*w := by
      rw [show 6*q=2*(3*q) by omega,one_even]
    have bound:=growth (x:=T^[6*q] (1+2^(6*q)*w)) rem
    rw [←iterate_add_apply,←order,point] at bound
    have rates : 3^(2*q)*3^(3*q)≤2^(2*q)*2^(6*q) := by
      rw [←pow_add,←pow_add,show 2*q+3*q=5*q by omega,show 2*q+6*q=8*q by omega,pow_mul,pow_mul]
      exact Nat.pow_le_pow_left (by decide) _
    have pos : 0<3^(3*q)*w := by positivity
    have cap : 2^(2*q)*(T^[i] (1+2^(6*q)*w)+1)≤2^(2*q)*(3*(2^(6*q)*w)) := calc
      _ ≤ 3^(2*q)*(1+3^(3*q)*w+1) := bound
      _ ≤ 3^(2*q)*(3*(3^(3*q)*w)) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ _ := by
        calc
          _ = (3^(2*q)*3^(3*q))*(3*w) := by ring
          _ ≤ (2^(2*q)*2^(6*q))*(3*w) := Nat.mul_le_mul_right _ rates
          _ = _ := by ring
    have compare := Nat.le_of_mul_le_mul_left cap (by positivity : 0<(2:ℕ)^(2*q))
    omega

/-- The two indices may be chosen independently through the parent's
own inclusive bit horizon. -/
def Separated (P : ℕ) : Prop :=
  ∀ i≤P.log2+1, ∀ j≤P.log2+1, T^[i] P<T^[j] (upper P)

private theorem head_bound {b k : ℕ} (tab : ∀ i : Fin (k+1), T^[i.val] b≤b ∧ shortcutSlope i.val b≤2^i.val)
    (w : ℕ) (i : ℕ) (small : i≤k) : T^[i] (b+2^k*w)≤b+2^k*w := by
  have shape : 2^k*w=2^i*(2^(k-i)*w) := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le small]
  have rate:=tab ⟨i,by omega⟩
  rw [shape,shortcutIterate_add_pow]
  exact Nat.add_le_add rate.1 (Nat.mul_le_mul_right _ rate.2)

set_option maxHeartbeats 800000 in
private theorem lower {p P m v : ℕ} (at_common : T^[p] P=common v)
    (old : ∀ i≤p, T^[i] P≤P) (wallet : 196609*common v<P)
    (near : 2^(1000*m+64) ∣ high v+1) {i : ℕ} (clock : i≤1251*m) :
    T^[i] P≤3*P := by
  by_cases first : i≤p
  · exact (old i first).trans (by omega)
  obtain ⟨w,hw⟩:=near
  have wp : 0<w := by
    by_contra! h
    have z : w=0 := by omega
    simp [z] at hw
  have nz:=(smallest_wallet v).1
  by_cases next : i≤p+31
  · have rem : i-p≤31 := by omega
    have bound:=growth (x:=T^[p] P) rem
    have elapsed : i-p+p=i := by omega
    rw [←iterate_add_apply,elapsed,at_common] at bound
    omega
  let q:=160*m
  let y:=2^(1000*m+33-6*q)*w
  have sufficient : 6*q≤1000*m+33 := by dsimp only [q];omega
  have mass : 2^(1000*m+64)*w=2^(31+6*q)*y := by
    have ex : 31+6*q+(1000*m+33-6*q)=1000*m+64 := by omega
    calc
      _ = 2^(31+6*q+(1000*m+33-6*q))*w := by rw [ex]
      _ = _ := by rw [pow_add,Nat.mul_assoc]
  have yp : 0<y := by dsimp only [y];positivity
  have point:=lift_tail (H:=6*q) (hw.trans mass)
  have idx : i=(i-(31+p))+(31+p) := by omega
  have lim : i-(31+p)≤8*q := by dsimp only [q];omega
  have upto:=one_reserve q y yp lim
  have price : 1+2^(6*q)*y≤P := by
    have scalar:=high_balance v
    have exactm := hw.trans mass
    rw [pow_add,Nat.mul_assoc] at exactm
    omega
  rw [idx,iterate_add_apply,iterate_add_apply,at_common,point]
  exact upto.trans (Nat.mul_le_mul_left 3 price)

private theorem between {m v p P : ℕ} (cap : P.log2+1≤1251*m) (at_common : T^[p] P=common v)
    (old : ∀ i≤p, T^[i] P≤P) (wallet : 196609*common v<P) (lo : 154≤P)
    (phase : P%144=10) (live : RowLive P) (near : 2^(1000*m+64) ∣ high v+1) : Separated P := by
  intro i hi j hj
  have low:=lower at_common old wallet near (hi.trans cap)
  have highp:=upper_floor lo phase live hj
  unfold rowSource at highp
  omega

/-- None of the three original pairs has any meeting inside its own
binary clock square. The proof bounds each lower state by three times
its parent, while its upper state is at least the raw row-zero source. -/
theorem triple {v m : ℕ} (cap : (B v).log2+1≤1251*m)
    (first : Edge (B v) (C v) 45) (next : Edge (C v) (D v) 56)
    (tail : 2^(1000*m+64) ∣ T^[47] (rowSource (B v))+1) :
    Separated (B v) ∧ Separated (C v) ∧ Separated (D v) := by
  have near : 2^(1000*m+64) ∣ high v+1 := by
    rwa [show 47=45+2 by decide,iterate_add_apply,source_upper] at tail
  obtain ⟨a,b,d⟩:=clocks v
  have cheap:=(smallest_wallet v).2
  have mono {P Q : ℕ} (hp : 0<P) (hst : P≤Q) : P.log2≤Q.log2 :=
    (Nat.le_log2 (by omega : Q≠0)).mpr (((Nat.le_log2 hp.ne').mp (le_refl P.log2)).trans hst)
  have cm : (C v).log2+1≤1251*m := (Nat.add_le_add_right (mono (by have h:=first.large;omega) first.smaller.le) 1).trans cap
  have dm : (D v).log2+1≤1251*m := (Nat.add_le_add_right (mono (by have h:=next.large;omega) next.smaller.le) 1).trans cm
  have bp : ∀ i≤45, T^[i] (B v)≤B v := by
    intro i hi
    simpa only [B,Nat.mul_assoc] using head_bound (b:=b₀) (k:=45) (by decide +kernel) (3^16*v) i hi
  have cp : ∀ i≤56, T^[i] (C v)≤C v := by
    intro i hi
    simpa only [C,Nat.mul_assoc] using head_bound (b:=c₀) (k:=56) (by decide +kernel) (3^9*v) i hi
  have dp : ∀ i≤67, T^[i] (D v)≤D v := by
    intro i hi
    simpa only [D,Nat.mul_assoc] using head_bound (b:=d₀) (k:=67) (by decide +kernel) (9*v) i hi
  exact ⟨between cap a bp (cheap.trans (next.smaller.trans first.smaller)) (by have:=first.large;have:=first.smaller;omega)
      first.parent_profile first.parent_live near,
    between cm b cp (cheap.trans next.smaller) first.large first.child_profile first.child_live near,
    between dm d dp cheap next.large next.child_profile next.child_live near⟩

#print axioms lift
#print axioms one_reserve
#print axioms triple
end CollatzConjecture.OriginalPrimitiveTwoMeetingBarrier
