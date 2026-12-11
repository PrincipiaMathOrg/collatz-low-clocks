import Collatz.Community.Ledger.SharpRow18717Residual4Deletion

import Collatz.Community.Ledger.TriplingFullHorizonResidual
import Collatz.Community.Ledger.ThreeRowsTowerZero
import Collatz.Community.Ledger.TriplingSparsePivotWallet
import Collatz.Community.Ledger.TriplingPhysicalBitHorizonWords

/-! # The multiplicative obstruction at the four physical callbacks

After their four or five common-prefix steps, both shifted values have
canonical factorizations into powers of two and three times an odd ternary
unit. Their unit factors differ at every index of all four rows. This
obstructs arbitrary multiplicative moves between these endpoints, even
when the move exponents and the two clocks depend on the parent. The
remaining comparison retains the original sparse or Three induction rank.
-/
namespace CollatzConjecture.NativeTowerCores
open Function
open TriplingPhysicalBitHorizonWords (Route route_iff itinerary odds offset)

inductive Row where
  | sparse | row224 | row303 | row314
  deriving DecidableEq

def parent : Row → ℕ → ℕ
  | .sparse, k => 10+144*k
  | .row224, k => 244+288*k
  | .row303, k => 91+144*k
  | .row314, k => 82+288*k

def left : Row → ℕ → ℕ
  | .sparse, k => 9*k+1
  | .row224, k => 9*k+8
  | .row303, k => 81*k+52
  | .row314, k => 27*k+8

def right : Row → ℕ → ℕ
  | .sparse, k => 243*k+17
  | .row224, k => 243*k+206
  | .row303, k => 243*k+154
  | .row314, k => 729*k+208

def leftGrade : Row → ℕ
  | .row314 => 2
  | _ => 1

def rightGrade : Row → ℕ
  | .sparse | .row224 => 2
  | _ => 1

def clock : Row → ℕ
  | .sparse | .row303 => 4
  | _ => 5

private def lowerWord : Row → List Bool
  | .sparse => [false,true,false,false]
  | .row224 => [false,false,true,false,false]
  | .row303 => [true,true,false,true]
  | .row314 => [false,true,false,true,true]

private def upperWord : Row → List Bool
  | .sparse => [true,false,true,true]
  | .row224 => [true,true,false,false,true]
  | .row303 => [false,true,false,true]
  | .row314 => [true,false,true,false,true]

theorem prefix_pair (r : Row) (k : ℕ) :
    shortcutStep^[clock r] (parent r k)+1 = 3^(leftGrade r)*left r k ∧
    shortcutStep^[clock r] (9*parent r k-1)+1 = 3^(rightGrade r)*right r k := by
  have low : Route (lowerWord r) (parent r k) (3^(leftGrade r)*left r k-1) := by
    apply (route_iff ..).mpr
    cases r <;> norm_num [lowerWord,parent,leftGrade,left,odds,offset] <;> omega
  have high : Route (upperWord r) (9*parent r k-1) (3^(rightGrade r)*right r k-1) := by
    apply (route_iff ..).mpr
    cases r <;> norm_num [upperWord,parent,rightGrade,right,odds,offset] <;> omega
  have len₁ : (lowerWord r).length=clock r := by cases r <;> rfl
  have len₂ : (upperWord r).length=clock r := by cases r <;> rfl
  have e₁ := (itinerary low).1
  have e₂ := (itinerary high).1
  rw [len₁] at e₁
  rw [len₂] at e₂
  rw [e₁,e₂]
  cases r <;> norm_num [leftGrade,left,rightGrade,right] <;> omega

structure Pair (r : Row) (k : ℕ) where
  h : ℕ
  g : ℕ
  u : ℕ
  w : ℕ
  ou : u%2=1
  ow : w%2=1
  hl : left r k=2^h*u
  hr : right r k=2^g*w

theorem exists_pair (r : Row) (k : ℕ) : Nonempty (Pair r k) := by
  have pl : left r k≠0 := by cases r <;> simp [left]
  have pr : right r k≠0 := by cases r <;> simp [right]
  obtain ⟨h,u,ou,hl⟩ := Nat.exists_eq_two_pow_mul_odd pl
  obtain ⟨g,w,ow,hr⟩ := Nat.exists_eq_two_pow_mul_odd pr
  exact ⟨⟨h,g,u,w,Nat.odd_iff.mp ou,Nat.odd_iff.mp ow,hl,hr⟩⟩

theorem unit_cores {r k} (p : Pair r k) : p.u%3≠0 ∧ p.w%3≠0 := by
  have units : left r k%3≠0 ∧ right r k%3≠0 := by cases r <;> simp [left,right] <;> omega
  rw [p.hl,p.hr] at units
  constructor
  · intro bad
    exact units.1 (by rw [Nat.mul_mod,bad]; simp)
  · intro bad
    exact units.2 (by rw [Nat.mul_mod,bad]; simp)


/-- Every shifted value of an ordinary odd run, including both endpoints. -/
theorem run_prefix {z h v : Nat} (hz : z+1=2^h*v) (i : Nat) (hi : i≤h) :
    (shortcutStep^[i] z)+1 = 2^(h-i)*3^i*v := by
  induction i with
  | zero => simpa using hz
  | succ i ih =>
    have rem : h-i = (h-(i+1))+1 := by omega
    let m := 2^(h-(i+1))*3^i*v
    have double : (shortcutStep^[i] z)+1 = 2*m := by
      rw [ih (by omega), rem, Nat.pow_succ]
      dsimp only [m]
      ring
    have oddStep (x : Nat) (hx : x+1=2*m) : shortcutStep x+1=3*m := by
      simp only [shortcutStep, Nat.even_iff]
      split <;> omega
    rw [Function.iterate_succ_apply', oddStep _ double, Nat.pow_succ 3]
    dsimp only [m]
    ring

private theorem strip_prime_power (p : Nat) (hp : 0<p) {a b u v : Nat}
    (hu : u%p≠0) (hv : v%p≠0) (eq : p^a*u=p^b*v) : u=v := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa using eq
    | succ b =>
      have factor : p^(b+1)*v = p*(p^b*v) := by rw [Nat.pow_succ]; ac_rfl
      have impossible := congrArg (·%p) eq
      simp only [Nat.pow_zero, Nat.one_mul, factor, Nat.mul_mod_right] at impossible
      exact (hu impossible).elim
  | succ a ih =>
    have lo : p^(a+1)*u = p*(p^a*u) := by rw [Nat.pow_succ]; ac_rfl
    cases b with
    | zero =>
      have impossible := congrArg (·%p) eq
      simp only [Nat.pow_zero, Nat.one_mul, lo, Nat.mul_mod_right] at impossible
      exact (hv impossible.symm).elim
    | succ b =>
      have hi : p^(b+1)*v = p*(p^b*v) := by rw [Nat.pow_succ]; ac_rfl
      rw [lo,hi] at eq
      exact ih (Nat.eq_of_mul_eq_mul_left hp eq)

/-- Two factorizations into a 2-power, a 3-power and a unit have the same unit. -/
theorem smooth_core_unique {a b c d u v : Nat} (uodd : u%2=1) (vodd : v%2=1)
    (uunit : u%3≠0) (vunit : v%3≠0) (eq : 2^a*3^b*u=2^c*3^d*v) : u=v := by
  have oddProduct (j x : Nat) (hx : x%2=1) : (3^j*x)%2≠0 := by
    have h3 : (3:Nat)^j%2=1 := by rw [Nat.pow_mod, show (3:Nat)%2=1 by decide]; simp
    rw [Nat.mul_mod,h3,hx]
    decide
  rw [Nat.mul_assoc,Nat.mul_assoc] at eq
  have h := strip_prime_power 2 (by decide) (oddProduct b u uodd) (oddProduct d v vodd) eq
  exact strip_prime_power 3 (by decide) uunit vunit h



/-- The two arguments lie strictly between consecutive dyadic multiples. -/
private theorem core_band (r : Row) (k : Nat) :
    ∃ d : Nat, 2^d * left r k < right r k ∧ right r k < 2^(d+1) * left r k := by
  cases r with
  | sparse => exact ⟨4, by simp [left, right]; omega, by simp [left, right]; omega⟩
  | row224 => exact ⟨4, by simp [left, right]; omega, by simp [left, right]; omega⟩
  | row303 => exact ⟨1, by simp [left, right]; omega, by simp [left, right]; omega⟩
  | row314 => exact ⟨4, by simp [left, right]; omega, by simp [left, right]; omega⟩

/-- No original physical row has equal odd cofactors at the two exits. -/
theorem distinct_core (r : Row) (k h g u w : Nat) (_ou : u%2=1) (_ow : w%2=1)
    (hl : left r k=2^h*u) (hr : right r k=2^g*w) : u ≠ w := by
  rintro rfl
  obtain ⟨d, lo, hi⟩ := core_band r k
  rw [hl, hr, ← Nat.mul_assoc, ← Nat.pow_add] at lo hi
  have a := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_right lo)
  have b := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (Nat.lt_of_mul_lt_mul_right hi)
  omega

/-- Every common divisor of the two odd cores divides the row's fixed offset. -/
theorem gcd_core_dvd_offset (r : Row) (k h g u w : Nat)
    (hl : left r k=2^h*u) (hr : right r k=2^g*w) :
    Nat.gcd u w ∣ (match r with | .sparse | .row224 => 10 | .row303 => 2 | .row314 => 8) := by
  have dl : Nat.gcd u w ∣ left r k := hl ▸ Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_left u w) _
  have dr : Nat.gcd u w ∣ right r k := hr ▸ Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right u w) _
  have difference (m n : Nat) (e : m * left r k - right r k = n) : Nat.gcd u w ∣ n :=
    e ▸ Nat.dvd_sub (Nat.dvd_mul_left_of_dvd dl m) dr
  cases r with
  | sparse => exact difference 27 10 (by simp [left, right]; omega)
  | row224 => exact difference 27 10 (by simp [left, right]; omega)
  | row303 => exact difference 3 2 (by simp [left, right]; omega)
  | row314 => exact difference 27 8 (by simp [left, right]; omega)

/-- Coordinates are shifted by one. Clearing denominators gives this test for
a sequence of exact multiplications and divisions by two and three. -/
def Smooth (x y : ℕ) : Prop :=
  ∃ a b c d : ℕ, 2^a*3^b*x=2^c*3^d*y

private theorem shifted_forms {r k} (p : Pair r k) :
    shortcutStep^[clock r] (parent r k)+1=2^p.h*3^(leftGrade r)*p.u ∧
    shortcutStep^[clock r] (9*parent r k-1)+1=2^p.g*3^(rightGrade r)*p.w := by
  obtain ⟨lo,hi⟩ := prefix_pair r k
  rw [p.hl] at lo
  rw [p.hr] at hi
  exact ⟨lo.trans (by ring), hi.trans (by ring)⟩

/-- Neither arm can reach the other's multiplicative component, with
arbitrary exponents on both sides. -/
theorem no_smooth_word (r : Row) (k : ℕ) :
    ¬ Smooth (shortcutStep^[clock r] (parent r k)+1)
      (shortcutStep^[clock r] (9*parent r k-1)+1) := by
  obtain ⟨p⟩ := exists_pair r k
  obtain ⟨lo,hi⟩ := shifted_forms p
  obtain ⟨ul,ur⟩ := unit_cores p
  rintro ⟨a,b,c,d,meet⟩
  rw [lo,hi] at meet
  have eq : 2^(a+p.h)*3^(b+leftGrade r)*p.u=2^(c+p.g)*3^(d+rightGrade r)*p.w := by
    simpa only [pow_add, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using meet
  exact distinct_core r k p.h p.g p.u p.w p.ou p.ow p.hl p.hr
    (smooth_core_unique p.ou p.ow ul ur eq)

private theorem prefixes {r k} (p : Pair r k) {i j : ℕ} (hi : i ≤ p.h) (hj : j ≤ p.g) :
    (shortcutStep^[i] (shortcutStep^[clock r] (parent r k)))+1 =
      2^(p.h-i)*3^(leftGrade r+i)*p.u ∧
    (shortcutStep^[j] (shortcutStep^[clock r] (9*parent r k-1)))+1 =
      2^(p.g-j)*3^(rightGrade r+j)*p.w := by
  obtain ⟨lo,up⟩ := shifted_forms p
  rw [Nat.mul_assoc] at lo up
  exact ⟨(run_prefix lo i hi).trans (by rw [pow_add]; ring),
    (run_prefix up j hj).trans (by rw [pow_add]; ring)⟩

/-- Independent clocks throughout both maximal odd runs, including their
terminal even values, cannot give an ordinary meeting. -/
theorem no_odd_run_meeting {r k} (p : Pair r k) {i j : ℕ} (hi : i≤p.h) (hj : j≤p.g) :
    shortcutStep^[i] (shortcutStep^[clock r] (parent r k)) ≠
      shortcutStep^[j] (shortcutStep^[clock r] (9*parent r k-1)) := by
  intro m
  obtain ⟨a,b⟩ := prefixes p hi hj
  rw [m] at a
  obtain ⟨ul,ur⟩ := unit_cores p
  exact distinct_core r k p.h p.g p.u p.w p.ou p.ow p.hl p.hr
    (smooth_core_unique p.ou p.ow ul ur (a.symm.trans b))

def shortBound : Row → ℕ
  | .row314 => 3
  | _ => 1

/-- One arm has at most one more odd step on the first three rows, and at
most three on row 314. -/
theorem short_clock {r k} (p : Pair r k) : p.h ≤ shortBound r ∨ p.g ≤ shortBound r := by
  by_cases hsmall : p.h ≤ shortBound r
  · exact Or.inl hsmall
  by_cases gsmall : p.g ≤ shortBound r
  · exact Or.inr gsmall
  have bad : shortBound r < p.h ∧ shortBound r < p.g := by omega
  have divides (t v : ℕ) (ht : shortBound r<t) :
      2^(shortBound r+1) ∣ 2^t*v := by
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 ht) v
  have l := divides p.h p.u bad.1
  have h := divides p.g p.w bad.2
  rw [← p.hl] at l
  rw [← p.hr] at h
  cases r <;> simp [shortBound,left,right] at l h <;> omega

def TowerTest {r k} (P : ℕ → Prop) (p : Pair r k) : Prop :=
  P (3^(leftGrade r+p.h)*p.u-1) ↔ P (3^(rightGrade r+p.g)*p.w-1)

/-- Full odd-run exits preserve the exact original callback for any
shortcut-invariant label. The parameter is the original parent index. -/
theorem gate_iff {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {r k} (p : Pair r k) : TriplingOneFamilySparseRequests.Q P (parent r k) ↔ TowerTest P p := by
  obtain ⟨lo,up⟩ := prefixes p (le_refl p.h) (le_refl p.g)
  simp only [Nat.sub_self,pow_zero,one_mul] at lo up
  have l := (OneFamilyChainEndToEnd.label_iterate hp (clock r) (parent r k)).trans
    (OneFamilyChainEndToEnd.label_iterate hp p.h _)
  have h := (OneFamilyChainEndToEnd.label_iterate hp (clock r) (9*parent r k-1)).trans
    (OneFamilyChainEndToEnd.label_iterate hp p.g _)
  have a : shortcutStep^[p.h] (shortcutStep^[clock r] (parent r k))=
      3^(leftGrade r+p.h)*p.u-1 := by omega
  have b : shortcutStep^[p.g] (shortcutStep^[clock r] (9*parent r k-1))=
      3^(rightGrade r+p.g)*p.w-1 := by omega
  rw [a] at l
  rw [b] at h
  exact iff_congr l h

/-- The two ranks and all of the guards are the original ones. -/
def Funded (P : ℕ → Prop) (r : Row) (k : ℕ) : Prop :=
  let B := parent r k
  match r with
  | .sparse => 0<B ∧ TriplingMersenneSupport.S B ∧ TriplingFullHorizonResidual.Residual4 B ∧
      TriplingAgreementBelowWith OneFamilyChainEndToEnd.V P B
  | _ => 0<B ∧ B%9=1 ∧ TriplingNineStackedThree.Free B ∧ TriplingNineStackedThree.Bottom B ∧
      TriplingAgreementBelowWith TriplingNineStackedThree.rank P B

/-- Each original problem requires only towers with unequal odd ternary-unit
cofactors and at least one bounded remaining odd-run length. -/
def OnRows (choose : Row → Prop) : Prop :=
  ∀ (P : ℕ → Prop), (∀ n, P n ↔ P (shortcutStep n)) →
    ∀ r, choose r → ∀ k, Funded P r k → ∀ p : Pair r k,
      p.u≠p.w → (p.h ≤ shortBound r ∨ p.g ≤ shortBound r) → TowerTest P p

private theorem of_collatz (hc : ∀ n, 0<n → ReachesOne n) (choose : Row → Prop) :
    OnRows choose := by
  intro P hp r _ k _ p _ _
  apply (gate_iff hp p).mp
  have pos : 0<parent r k := by cases r <;> simp [parent] <;> omega
  obtain ⟨i,hi⟩ := (reachesOne_iff_shortcut _).mp (hc _ pos)
  obtain ⟨j,hj⟩ := (reachesOne_iff_shortcut _).mp (hc (9*parent r k-1) (by omega))
  have a := OneFamilyChainEndToEnd.label_iterate hp i (parent r k)
  have b := OneFamilyChainEndToEnd.label_iterate hp j (9*parent r k-1)
  rw [hi] at a
  rw [hj] at b
  exact a.trans b.symm

private theorem original_of_rows {choose} (tests : OnRows choose)
    {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {r k} (sel : choose r) (wallet : Funded P r k) :
    TriplingOneFamilySparseRequests.Q P (parent r k) := by
  obtain ⟨p⟩ := exists_pair r k
  exact (gate_iff hp p).mpr (tests P hp r sel k wallet p
    (distinct_core r k p.h p.g p.u p.w p.ou p.ow p.hl p.hr) (short_clock p))

theorem sparse_iff : (∀ n, 0<n → ReachesOne n) ↔ OnRows (· = .sparse) := by
  refine ⟨fun hc => of_collatz hc _, fun tests => TriplingFullHorizonResidual.r4_iff_collatz.mpr ?_⟩
  intro P hp B pos sp r4 below
  have eq := TriplingSparsePivotWallet.sparse_index sp
  change B=10+144*(B/144) at eq
  let k := B/144
  have form : parent .sparse k=B := eq.symm
  have wallet : Funded P .sparse k := by
    change 0 < parent .sparse k ∧ _
    rw [form]
    exact ⟨pos,sp,r4,below⟩
  simpa only [form] using original_of_rows tests hp (r:=.sparse) (k:=k) rfl wallet

theorem three_iff : (∀ n, 0<n → ReachesOne n) ↔ OnRows (· ≠ .sparse) := by
  refine ⟨fun hc => of_collatz hc _, fun tests => ?_⟩
  apply ThreeRowsTowerZero.collatz_iff_bottom_zero.mpr
  apply ThreeRowsTowerZero.bottom_callbacks_iff_zero.mp
  intro P hp B pos nine free bottom below
  have row : ∃ r k, r ≠ Row.sparse ∧ parent r k=B := by
    rcases bottom with a|a|a
    · exact ⟨.row224,B/288,by decide,by simp [parent]; omega⟩
    · exact ⟨.row303,B/144,by decide,by simp [parent]; omega⟩
    · exact ⟨.row314,B/288,by decide,by simp [parent]; omega⟩
  obtain ⟨r,k,sel,form⟩ := row
  have wallet : Funded P r k := by
    cases r <;> simp only [Funded,form] <;> first | exact ⟨pos,nine,free,bottom,below⟩ | contradiction
  simpa only [form] using original_of_rows tests hp sel wallet

#print axioms no_smooth_word
#print axioms no_odd_run_meeting
#print axioms short_clock
#print axioms sparse_iff
#print axioms three_iff

/-- One ordinary even move, in either direction, between two unrestricted
multiplicative portions of a path. All arguments here are already shifted by one. -/
def OneEven (x y : Nat) : Prop :=
  ∃ p q : Nat, Smooth x p ∧ Smooth y q ∧ (p+1=2*q ∨ q+1=2*p)

private theorem five_residue (a b z : Nat) :
    (2^a*3^b*z)%5=0 ↔ z%5=0 := by
  induction a with
  | zero =>
    simp only [Nat.pow_zero,Nat.one_mul]
    induction b with
    | zero => simp
    | succ b ih =>
      have he : 3^(b+1)*z=3*(3^b*z) := by rw [Nat.pow_succ]; ring
      rw [he]; omega
  | succ a ih =>
    have he : 2^(a+1)*3^b*z=2*(2^a*3^b*z) := by rw [Nat.pow_succ]; ring
    rw [he]; omega

private theorem smooth_five {x p : Nat} (hp : Smooth x p) (hx : 5∣x) : p%5=0 := by
  obtain ⟨a,b,c,d,e⟩ := hp
  exact (five_residue c d p).mp (e ▸ (five_residue a b x).mpr (Nat.mod_eq_zero_of_dvd hx))

theorem no_one_even_of_five {x y : Nat} (hx : 5∣x) (hy : 5∣y) : ¬ OneEven x y := by
  rintro ⟨p,q,hp,hq,he⟩
  have := smooth_five hp hx
  have := smooth_five hq hy
  omega

/-- The obstructions occur on whole progressions even with arbitrary
multiplicative run lengths on both sides of the even move. -/
theorem sparse_no_single_even {k : Nat} (hk : k%5=1) :
    ¬ OneEven (shortcutStep^[clock .sparse] (parent .sparse k)+1)
      (shortcutStep^[clock .sparse] (9*parent .sparse k-1)+1) := by
  obtain ⟨low,high⟩ := prefix_pair .sparse k
  rw [low,high]
  apply no_one_even_of_five <;> apply Nat.dvd_of_mod_eq_zero
  · change (3*(9*k+1))%5=0; omega
  · change (9*(243*k+17))%5=0; omega

theorem row224_no_single_even {k : Nat} (hk : k%5=3) :
    ¬ OneEven (shortcutStep^[clock .row224] (parent .row224 k)+1)
      (shortcutStep^[clock .row224] (9*parent .row224 k-1)+1) := by
  obtain ⟨low,high⟩ := prefix_pair .row224 k
  rw [low,high]
  apply no_one_even_of_five <;> apply Nat.dvd_of_mod_eq_zero
  · change (3*(9*k+8))%5=0; omega
  · change (9*(243*k+206))%5=0; omega

open SharpRow18717Residual4Deletion in
/-- A funded native sparse Residual4 witness that one even move cannot solve. -/
theorem sharp_no_single_even :
    TriplingMersenneSupport.S sharpParent ∧ TriplingFullHorizonResidual.Residual4 sharpParent ∧
    ¬ OneEven (shortcutStep^[4] sharpParent+1) (shortcutStep^[4] (9*sharpParent-1)+1) :=
  ⟨sharp_sparse,sharp_residual4,sparse_no_single_even (k := sharpIndex) (by decide)⟩

/-- The undirected graph generated by exact multiplication by two or three,
in the shifted coordinate. Every individual edge is allowed. -/
inductive MulPath (x : ℕ) : ℕ → Prop where
  | refl : MulPath x x
  | twice {y} : MulPath x y → MulPath x (2*y)
  | half {y} : MulPath x (2*y) → MulPath x y
  | thrice {y} : MulPath x y → MulPath x (3*y)
  | third {y} : MulPath x (3*y) → MulPath x y

private theorem path_smooth {x y} (path : MulPath x y) : Smooth x y := by
  induction path with
  | refl => exact ⟨0,0,0,0,rfl⟩
  | twice _ ih =>
    obtain ⟨a,b,c,d,h⟩ := ih
    exact ⟨a+1,b,c,d,by rw [pow_succ]; calc
      _ = 2*(2^a*3^b*x) := by ring
      _ = _ := by rw [h]; ring⟩
  | half _ ih =>
    obtain ⟨a,b,c,d,h⟩ := ih
    exact ⟨a,b,c+1,d,by rw [h,pow_succ]; ring⟩
  | thrice _ ih =>
    obtain ⟨a,b,c,d,h⟩ := ih
    exact ⟨a,b+1,c,d,by rw [pow_succ]; calc
      _ = 3*(2^a*3^b*x) := by ring
      _ = _ := by rw [h]; ring⟩
  | third _ ih =>
    obtain ⟨a,b,c,d,h⟩ := ih
    exact ⟨a,b,c,d+1,by rw [h,pow_succ]; ring⟩

theorem no_multiplicative_path (r : Row) (k : ℕ) :
    ¬ MulPath (shortcutStep^[clock r] (parent r k)+1)
      (shortcutStep^[clock r] (9*parent r k-1)+1) :=
  fun w => no_smooth_word r k (path_smooth w)

#print axioms no_multiplicative_path

/-- A single family covering both original ranks has exactly the strength
of Collatz. Each of its two restrictions already suffices. -/
theorem all_rows_iff : (∀ n, 0<n → ReachesOne n) ↔ OnRows (fun _ => True) := by
  refine ⟨fun h => of_collatz h _, fun all => sparse_iff.mpr ?_⟩
  intro P hp r _ k wallet p diff bound
  exact all P hp r trivial k wallet p diff bound

#print axioms all_rows_iff
#print axioms sharp_no_single_even

end CollatzConjecture.NativeTowerCores
