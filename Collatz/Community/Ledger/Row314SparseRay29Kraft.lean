import Collatz.Community.Ledger.Row314SparseKraftDual700
import Collatz.Community.Ledger.Row314UnitContacts

namespace CollatzConjecture.Row314SparseRay29Kraft
open Function
open Row314CommonRank (Below)
open Row314CriticalTransfer (Inv)
open Row314CriticalOriginal (old L)
open ThreeLowPairRank (Q)
open OneFamilyChainEndToEnd (V label_iterate)

private abbrev Form := ℕ × ℕ
private def eval (f : Form) (j : ℕ) := f.1+f.2*j

/-- A short fixed parity word, or a consecutive block of odd steps. -/
private inductive Segment where
  | word (clock residue endpoint slope : ℕ)
  | odds (clock : ℕ)

private def clock : Segment → ℕ
  | .word h _ _ _ => h
  | .odds h => h

private def out (f : Form) : Segment → Form
  | .word h _ a m => (a+m*(f.1/2^h), m*(f.2/2^h))
  | .odds h => (3^h*((f.1+1)/2^h)-1, 3^h*(f.2/2^h))

private def valid (f : Form) : Segment → Bool
  | .word h r a m => decide (f.1 % 2^h=r ∧ f.2 % 2^h=0 ∧
      shortcutStep^[h] r=a ∧ shortcutSlope h r=m)
  | .odds h => decide ((f.1+1) % 2^h=0 ∧ f.2 % 2^h=0 ∧ 0<(f.1+1)/2^h)

private theorem odd_run (k z : ℕ) (pos : 0<z) :
    shortcutStep^[k] (2^k*z-1)=3^k*z-1 := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have positive : 0<2^k*z := by positivity
    have num : 2^(k+1)*z=2*(2^k*z) := by rw [pow_succ]; ring
    have odd : ¬Even (2*(2^k*z)-1) := by rw [Nat.even_iff]; omega
    have move : shortcutStep (2^(k+1)*z-1)=2^k*(3*z)-1 := by
      rw [num,shortcutStep,ite_eq_right odd]
      have three : 2^k*(3*z)=3*(2^k*z) := by ring
      omega
    rw [iterate_succ_apply,move,ih _ (by omega),pow_succ,Nat.mul_assoc]

private theorem combine {u v r m p q : ℕ} (base : u=r+m*p) (stride : v=m*q) (j : ℕ) :
    u+v*j=r+m*(p+q*j) := by rw [base,stride]; ring

private theorem decompose {u m r : ℕ} (h : u%m=r) : u=r+m*(u/m) := by
  rw [← h, Nat.mod_add_div]

private theorem segment_sound {f : Form} {s : Segment} (ok : valid f s=true) (j : ℕ) :
    shortcutStep^[clock s] (eval f j)=eval (out f s) j := by
  cases s with
  | word h r a m =>
    obtain ⟨hr,hs,ha,hm⟩ := of_decide_eq_true ok
    have stride := decompose hs
    rw [Nat.zero_add] at stride
    change shortcutStep^[h] (f.1+f.2*j)=(a+m*(f.1/2^h))+(m*(f.2/2^h))*j
    rw [combine (decompose hr) stride j,shortcutIterate_add_pow,ha,hm]
    ring
  | odds h =>
    obtain ⟨hr,hs,hp⟩ := of_decide_eq_true ok
    have stride := decompose hs
    rw [Nat.zero_add] at stride
    have total := combine (decompose hr) stride j
    rw [Nat.zero_add] at total
    have shape : f.1+f.2*j=2^h*((f.1+1)/2^h+f.2/2^h*j)-1 := by omega
    change shortcutStep^[h] (f.1+f.2*j)=3^h*((f.1+1)/2^h)-1+(3^h*(f.2/2^h))*j
    have pos : 0<3^h*((f.1+1)/2^h) := Nat.mul_pos (by positivity) hp
    rw [shape,odd_run h _ (by omega),Nat.mul_add,←Nat.mul_assoc]
    omega

private def length : List Segment → ℕ
  | [] => 0
  | p::ps => length ps+clock p

private def result (f : Form) : List Segment → Form
  | [] => f
  | p::ps => result (out f p) ps

private def valid_path (f : Form) : List Segment → Bool
  | [] => true
  | p::ps => valid f p && valid_path (out f p) ps

private theorem run {ps : List Segment} {f : Form} (ok : valid_path f ps=true) (j : ℕ) :
    shortcutStep^[length ps] (eval f j)=eval (result f ps) j := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    rw [length,iterate_add_apply,segment_sound first j,ih rest,result]

private theorem meeting (f g : Form) (ps qs : List Segment) (h k : ℕ) (j : ℕ)
    (hp : valid_path f ps=true) (hq : valid_path g qs=true)
    (clocks : length ps=h ∧ length qs=k) (same : result f ps=result g qs) :
    shortcutStep^[h] (eval f j)=shortcutStep^[k] (eval g j) := by
  rw [← clocks.1,← clocks.2,run hp,run hq,same]

def oldIndex (j : ℕ) := 1580077496565096159742822567095365936356975259442657782837773206079610085673 + 4315545689449721012193709926516589657791022242945728766580310903439591576336 * j

def rayIndex (j : ℕ) := 935359213194048397702619008056332390388005439183538769388775288950311419996028461495337394307121176594029598130121306404059848719470523360293353141849450086520164776267650664214830832984690512585452637047249882955510039086927398006257797070063179621176335998288687363690087071620838875838354329 + 2554675596204441358920157072687153364566337613357385653123260470319631221592274004204746195830573697394358331960566393912284720625143799885746139901804584218009607261377389665942448283448784623593796296633016222711463437382554714097777734743613496521609114760800967733302218873894840332707692544 * j

abbrev buyer (j : ℕ) := Row314SparseKraftDual700.buyer (oldIndex j)
abbrev donor (j : ℕ) := Row314Ray29Transfer.B (rayIndex j)
private abbrev mid (j : ℕ) := Row314SparseKraftDual700.donor (oldIndex j)

private def lo (f : ℕ → ℕ) : Form := (f 0, f 1 - f 0)
private def hi (f : ℕ → ℕ) : Form := (9 * f 0 - 1, 9 * (f 1 - f 0))

private def lowerPath : List Segment := [.word 16 15762 4738 19683, .word 16 58788 218 243, .word 16 60416 76 81, .word 5 21 2 3, .odds 125, .word 16 60108 223 243, .word 13 7005 208 243]

private theorem lower_mid (j : ℕ) : shortcutStep^[207] (donor j) = mid j := by
  have h := meeting (lo donor) (lo mid) lowerPath [] 207 0 j
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have a : donor j = eval (lo donor) j := by
    unfold eval lo donor Row314Ray29Transfer.B rayIndex
    dsimp only
    omega
  have b : mid j = eval (lo mid) j := by
    unfold eval lo mid Row314SparseKraftDual700.donor oldIndex
    dsimp only
    omega
  rw [a, b]
  exact h

private def upperPath : List Segment := [.word 16 10785 40 243, .word 16 57504 215 243, .word 16 28560 106 243, .word 2 0 0 1, .odds 128, .word 16 49254 548 729, .word 13 5700 170 243]

private theorem upper_mid (j : ℕ) : shortcutStep^[207] (9 * donor j - 1) = 9 * mid j - 1 := by
  have h := meeting (hi donor) (hi mid) upperPath [] 207 0 j
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have a : 9 * donor j - 1 = eval (hi donor) j := by
    unfold eval hi donor Row314Ray29Transfer.B rayIndex
    dsimp only
    omega
  have b : 9 * mid j - 1 = eval (hi mid) j := by
    unfold eval hi mid Row314SparseKraftDual700.donor oldIndex
    dsimp only
    omega
  rw [a, b]
  exact h

theorem contacts (j : ℕ) :
    shortcutStep^[7] (buyer j) = shortcutStep^[998] (donor j) ∧
    shortcutStep^[3] (9 * buyer j - 1) = shortcutStep^[994] (9 * donor j - 1) := by
  obtain ⟨low, high⟩ := Row314SparseKraftDual700.contacts (oldIndex j)
  constructor
  · change shortcutStep^[7] (buyer j) = shortcutStep^[791+207] (donor j)
    rw [iterate_add_apply, lower_mid j]
    exact low
  · change shortcutStep^[3] (9 * buyer j - 1) = shortcutStep^[787+207] (9 * donor j - 1)
    rw [iterate_add_apply, upper_mid j]
    exact high

theorem price (j : ℕ) : 1769481 * old (donor j) < buyer j ∧ V (donor j) < V (buyer j) := by
  have ratio : 2^429 * donor j < buyer j := by
    unfold buyer donor Row314SparseKraftDual700.buyer oldIndex Row314Ray29Transfer.B rayIndex
    omega
  have rate : 1769481 * L ≤ 2^429 := by decide +kernel
  have small : 1769481 * donor j < buyer j :=
    (Nat.mul_le_mul_right _ (show 1769481 ≤ 2^429 by decide +kernel)).trans_lt ratio
  have bound (x : ℕ) : x ≤ V x ∧ V x ≤ 1769481 * x := by
    unfold OneFamilyChainEndToEnd.V TriplingOneFamilySparseRequests.rank
    split <;> constructor <;> omega
  constructor
  · rw [Row314UnitContacts.price29 (rayIndex j), ← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ rate).trans_lt ratio
  · exact (bound _).2.trans_lt (small.trans_le (bound _).1)

theorem transfer {P : ℕ → Prop} (inv : Inv P) (j : ℕ) (paid : Q P (donor j)) :
    Q P (buyer j) := by
  obtain ⟨lo, hi⟩ := contacts j
  have a := label_iterate inv 7 (buyer j)
  have b := label_iterate inv 3 (9 * buyer j - 1)
  rw [lo] at a
  rw [hi] at b
  exact (a.trans (label_iterate inv 998 (donor j)).symm).trans
    (paid.trans ((label_iterate inv 994 (9 * donor j - 1)).trans b.symm))

private theorem physical (j : ℕ) : 0 < donor j ∧ donor j % 9 = 1 := by
  unfold donor Row314Ray29Transfer.B rayIndex
  omega

theorem from_sparse {P : ℕ → Prop} (inv : Inv P) (j : ℕ)
    (below : Below V P (buyer j)) : Q P (buyer j) :=
  transfer inv j (below _ (physical j).1 (physical j).2 (price j).2)

theorem from_height_one {P : ℕ → Prop} (inv : Inv P) (h j : ℕ)
    (near : buyer j ≤ 1769481 * (82 + 576*h))
    (below : Below old P (82 + 576*h)) : Q P (buyer j) := by
  have sm := Nat.lt_of_mul_lt_mul_left ((price j).1.trans_le near)
  exact transfer inv j (below _ (physical j).1 (physical j).2
    (sm.trans_le (Row314H1TernaryDonor858.height_one_floor h)))

end CollatzConjecture.Row314SparseRay29Kraft
