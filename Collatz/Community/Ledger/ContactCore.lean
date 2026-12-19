import Collatz.Community.Ledger.RiseSpacing
import Collatz.Community.Ledger.FitsSlotCount

namespace CollatzConjecture.ReferenceCancel

open RiseShadow

/-- Expose the first inverse odd step of a run constructed from the right. -/
private theorem front {mq y : ℕ} {v : List Bool} (path : Run mq v y) :
    (v = [] → y = mq) ∧ (v.head? = some true →
      ∃ x u, v = true :: u ∧ 2*mq+2 = 3*(x+1) ∧ Run x u y) := by
  induction path with
  | nil => simp
  | @double v x _ ih =>
    refine ⟨by simp, fun h => ?_⟩
    cases v with
    | nil => simp at h
    | cons b vs =>
      obtain ⟨z,u,e,edge,rest⟩ := ih.2 h
      exact ⟨z,u ++ [false],by rw [e]; rfl,edge,.double rest⟩
  | @inverseOdd v x y _ edge ih =>
    refine ⟨by simp, fun h => ?_⟩
    cases v with
    | nil =>
      rw [ih.1 rfl] at edge
      exact ⟨y,[],rfl,edge,.nil⟩
    | cons b vs =>
      obtain ⟨z,u,e,first,rest⟩ := ih.2 h
      exact ⟨z,u ++ [true],by rw [e]; rfl,first,.inverseOdd rest edge⟩

/-- Cancel leading odd steps against the rise. The projected prefix
then starts with a double or is empty, and all doubles are retained. -/
theorem cancel {m mq q y : ℕ} {v : List Bool}
    (rise : 2^q*(mq+1) = 3^q*(m+1)) (path : Run mq v y) (pos : q < v.count true) :
    ∃ q' mq' x w t, q' ≤ q ∧ 2^q'*(mq'+1) = 3^q'*(m+1) ∧
      w.head? ≠ some true ∧ w.count true = q' ∧ Run mq' w x ∧ Run x t y ∧
      t.count true = v.count true-q ∧ w.count false+t.count false = v.count false := by
  induction q generalizing mq v with
  | zero => exact ⟨0,mq,mq,[],v,le_rfl,rise,by simp,rfl,.nil,path,by simp,by simp⟩
  | succ q ih =>
    by_cases head : v.head? = some true
    · obtain ⟨z,u,rfl,edge,rest⟩ := (front path).2 head
      have step : 2^q*(z+1) = 3^q*(m+1) := by
        apply Nat.mul_left_cancel (by decide : 0 < (3 : ℕ))
        calc
          _ = 2^q*(3*(z+1)) := by ring
          _ = 2^(q+1)*(mq+1) := by rw [← edge, pow_succ]; ring
          _ = 3^(q+1)*(m+1) := rise
          _ = _ := by rw [pow_succ]; ring
      obtain ⟨q',mq',x,w,t,le,eq,hh,cnt,run,tail,odd,dbl⟩ :=
        ih step rest (by simpa using pos)
      exact ⟨q',mq',x,w,t,le.step,eq,hh,cnt,run,tail,by simp [odd],by simp [dbl]⟩
    · obtain ⟨w,t,x,rfl,cnt,run,tail⟩ := RiseCount.split_run path pos.le
      have hh : w.head? ≠ some true := by
        cases w with
        | nil => simp
        | cons => exact head
      exact ⟨q+1,mq,x,w,t,le_rfl,rise,hh,cnt,run,tail,
        by rw [List.count_append,cnt]; omega, (List.count_append).symm⟩

#print axioms cancel

end CollatzConjecture.ReferenceCancel

/-!
# A positive proportion of occupied addresses through excess N+5

Direct payments up to 63 odd departures transport in both directions
within the same residue class of k modulo 3^58. The factor 972 supplies
the remaining five trits. The level-55 example therefore gives a fixed
occupied cylinder at every N ≥ 58.
-/
namespace CollatzConjecture.PositiveCells
open Finset SparseCylinderFitsCount FitsShiftedInverse RiseProjection

variable {N d k b a j y : ℕ}

set_option exponentiation.threshold 512 in
private theorem height (hn : 55 ≤ N) :
    (4*3^63+3)*3^63 < 2^(4*N+102)-1 :=
  lt_of_lt_of_le (by decide +kernel : (4*3^63+3)*3^63 < 2^322-1)
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) (by omega)) 1)

/-- The word, clock, odd count and price transfer to every buyer in the cylinder. -/
theorem transport (hn : 55 ≤ N) (fit : Fits N b)
    (same : k ≡ b [MOD 3^58]) (hit : shortcutStep^[j] y = 972*b+67)
    (cash : 196609*y ≤ 10+144*b) (cap : shortcutOddCount j y ≤ 63) :
    ∃ z, 0 < z ∧ shortcutStep^[j] z = 972*k+67 ∧
      196609*z ≤ 10+144*k ∧ shortcutOddCount j z = shortcutOddCount j y := by
  have fee := (FitsFirst55.exact_price fit (height hn) hit cap).mp cash
  obtain ⟨w,len,cnt,path⟩ := FitsEarlySlot.word j y
  rw [hit] at path
  have legal := (congr_iff w (972*b+67)).mpr ⟨y,path⟩
  have tgt : 972*k+68 ≡ 972*b+68 [MOD 3^63] :=
    ((same.mul_left' 972).of_dvd (by decide +kernel : 3^63 ∣ 972*3^58)).add_right 68
  have eq := (tgt.of_dvd (Nat.pow_dvd_pow 3 (cnt.le.trans cap))).mul_left (2^w.length)
  have gain : 5308443*2^w.length ≤ 4*3^w.count true := by rw [len,cnt]; exact fee
  obtain ⟨z,pos,reach,count,pay⟩ := paid_path (w := w) (k := k) (eq.trans legal) gain
  rw [len] at reach count
  exact ⟨z,pos,reach,pay,count.trans cnt⟩

set_option exponentiation.threshold 512 in
/-- Minimality here concerns direct paths to 972k+67. -/
theorem first (seed : FitsSlotCount.First 55 63 b) (hn : 55 ≤ N)
    (fit : Fits N k) (same : k ≡ b [MOD 3^58]) : FitsSlotCount.First N 63 k := by
  obtain ⟨fb,addr,⟨j,y,_,hit,pay,cnt⟩,least⟩ := seed
  obtain ⟨z,pos,reach,cash,count⟩ := transport le_rfl fb same hit pay cnt.le
  have low : k % 3^11 = 1 :=
    Eq.trans (same.of_dvd (Nat.pow_dvd_pow 3 (by decide : 11 ≤ 58))) addr
  refine ⟨fit,low,⟨j,z,pos,reach,cash,count.trans cnt⟩,?_⟩
  intro l t _ target paid
  by_contra! early
  obtain ⟨u,pu,hu,fee,cu⟩ := transport hn fit same.symm target paid early.le
  exact early.not_ge ((least l u pu hu fee).trans_eq cu)

/-- Height zero already witnesses occupancy through excess N+5. -/
theorem paid (hn : 58 ≤ N) (h : FitsSlotCount.First N 63 k) : AnyHeight N k := by
  obtain ⟨fit,_,⟨j,y,pos,hit,cash,cnt⟩,_⟩ := h
  exact ⟨fit,0,972*k+67,j,y,by omega,by simp,pos,cash,hit,by omega⟩

/-- The CRT construction in impose inverts the binary width modulo the
ternary address modulus. Its full progression stays in the Fits window. -/
theorem lift_address (ha : a < 3^d) (room : d ≤ N) :
    ∃ k, k % 3^d = a ∧ Fits N k := by
  obtain ⟨r,prog⟩ := SparseReverseBlocks.impose ha room
  refine ⟨_,?_,prog 0 (by positivity)⟩
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

def Occupied (N d a : ℕ) : Prop :=
  ∃ k, k % 3^d = a ∧ k % 3^11 = 1 ∧ AnyHeight N k

theorem extension (seed : FitsSlotCount.First 55 63 b)
    (hd : 58 ≤ d) (room : d ≤ N) (ha : a < 3^d) (ext : a ≡ b [MOD 3^58]) :
    ∃ k, k % 3^d = a ∧ FitsSlotCount.First N 63 k ∧ AnyHeight N k := by
  obtain ⟨k,mod,fit⟩ := lift_address ha room
  have same : k ≡ a [MOD 3^d] := mod.trans (Nat.mod_eq_of_lt ha).symm
  have h := first seed (by omega) fit ((same.of_dvd (Nat.pow_dvd_pow 3 hd)).trans ext)
  exact ⟨k,mod,h,paid (hd.trans room) h⟩

/-- Concrete residue of the level-55 buyer used by FitsSlotCount.first_55. -/
def residue : ℕ := 3298444749671079742402071430

set_option exponentiation.threshold 512 in
theorem concrete : ∃ b, FitsSlotCount.First 55 63 b ∧ b % 3^58 = residue := by
  obtain ⟨b,y,fit,addr,rep,pos,hit,cnt,cash,least⟩ := FitsFirst55.first_55
  refine ⟨b,⟨fit,addr,⟨79,y,pos,hit,cash,cnt⟩,least⟩,?_⟩
  have eq : b = (2^322*28020046573010506066652372618-68)/972 := by omega
  rw [eq]
  decide +kernel

theorem every (hd : 58 ≤ d) (room : d ≤ N) (ha : a < 3^d) (ext : a % 3^58 = residue) :
    ∃ k, k % 3^d = a ∧ FitsSlotCount.First N 63 k ∧ AnyHeight N k := by
  obtain ⟨b,seed,eq⟩ := concrete
  exact extension seed hd room ha (ext.trans eq.symm)

open Classical in
noncomputable def cells (N d : ℕ) : Finset ℕ :=
  (range (3^d)).filter fun a => a % 3^11 = 1 ∧ Occupied N d a

theorem lower_of_seed (seed : FitsSlotCount.First 55 63 b)
    (hd : 58 ≤ d) (room : d ≤ N) : 3^(d-58) ≤ (cells N d).card := by
  classical
  let f : ℕ → ℕ := fun i => b % 3^58 + 3^58*i
  have inj : Function.Injective f := by
    intro i j eq
    exact Nat.eq_of_mul_eq_mul_left (by positivity) (Nat.add_left_cancel eq)
  have sub : (range (3^(d-58))).image f ⊆ cells N d := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    have bound : f i < 3^d := by
      calc
        f i < 3^58*(i+1) := by
          have := Nat.mod_lt b (show 0 < 3^58 by positivity)
          unfold f
          rw [Nat.mul_add,Nat.mul_one]
          omega
        _ ≤ 3^58*3^(d-58) := Nat.mul_le_mul_left _ (mem_range.mp hi)
        _ = 3^d := by rw [← pow_add, Nat.add_sub_of_le hd]
    have same : f i ≡ b [MOD 3^58] := by
      unfold Nat.ModEq f
      rw [Nat.add_mul_mod_self_left, Nat.mod_mod]
    obtain ⟨k,hk,h,pay⟩ := extension seed hd room bound same
    have low : f i % 3^11 = 1 :=
      Eq.trans (same.of_dvd (Nat.pow_dvd_pow 3 (by decide : 11 ≤ 58))) seed.2.1
    exact mem_filter.mpr ⟨mem_range.mpr bound,low,k,hk,h.2.1,pay⟩
  have := card_le_card sub
  rwa [card_image_of_injective _ inj,card_range] at this

theorem lower (hd : 58 ≤ d) (room : d ≤ N) : 3^(d-58) ≤ (cells N d).card := by
  obtain ⟨_,seed⟩ := FitsSlotCount.first_55
  exact lower_of_seed seed hd room

/-- The occupied fraction among the 3^(d-11) addresses is at least 3^(-47). -/
theorem fraction (hd : 58 ≤ d) (room : d ≤ N) :
    3^(d-11) ≤ 3^47 * (cells N d).card := by
  calc
    _ = 3^47 * 3^(d-58) := by rw [← pow_add, show 47+(d-58) = d-11 by omega]
    _ ≤ _ := Nat.mul_le_mul_left _ (lower hd room)

#print axioms first
#print axioms every
#print axioms lower
#print axioms fraction
end CollatzConjecture.PositiveCells

/-!
# An exponential bound on shallow payments of large excess

Stop the projected tail at the r-th inverse odd step. For each possible
number of doubles before the tail, collect all displacement codes and
all positions of the inverse odd steps. The original price reserves at
least twenty powers of two before the binomial estimate is applied.
-/
namespace CollatzConjecture.ShallowTail
open Finset Real RiseResidue

/-- The odd count is fixed, while the rise height, displacement and
number of doubles may depend on the projected address. -/
def Paid (l r u : ℕ) : Prop :=
  ∃ (a d : ℕ) (t : List Bool), d < 2^a ∧ Witness l a d t u ∧
    t.count true = r ∧ 5308443*2^(a+t.length) ≤ 4*3^r

noncomputable def theta : ℝ := (3:ℝ)^((10:ℝ)/17)/2

theorem theta_pos : 0 < theta := by unfold theta; positivity

theorem theta_le : theta ≤ 21/22 := by
  rw [theta, div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply (rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0:ℝ) < ↑(17:ℕ))).mp
  rw [← rpow_mul (by norm_num : (0:ℝ) ≤ 3),
      show (10:ℝ)/17*(↑(17:ℕ):ℝ) = ↑(10:ℕ) by norm_num,
      rpow_natCast, rpow_natCast]
  norm_num

theorem theta_lt : theta < 1 := theta_le.trans_lt (by norm_num)

theorem budget {r a : ℕ} {t : List Bool} (cnt : t.count true = r)
    (fee : 5308443*2^(a+t.length) ≤ 4*3^r) :
    a + t.count false + 20 ≤ 10*r/17 := by
  have len : r+(a+t.count false+20) = a+t.length+20 := by
    have := List.count_true_add_count_false t
    omega
  have low : 2^(r+(a+t.count false+20)) ≤ 3^r := by
    rw [len, pow_add]
    change 2^(a+t.length)*1048576 ≤ 3^r
    omega
  have hi : 2^((r+(a+t.count false+20))*17) ≤ 2^(27*r) := by
    calc
      _ = ((2:ℕ)^(r+(a+t.count false+20)))^17 := pow_mul ..
      _ ≤ (3^r)^17 := Nat.pow_le_pow_left low _
      _ = (3^17)^r := by rw [← pow_mul, ← pow_mul, Nat.mul_comm r]
      _ ≤ (2^27)^r := Nat.pow_le_pow_left (by decide) _
      _ = _ := (pow_mul ..).symm
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hi
  omega

private theorem binomial (r b : ℕ) :
    ((r+b).choose r:ℝ) ≤ (3/2:ℝ)^r * 3^b := by
  have pos : 0 < ((r+b).choose r:ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  apply (log_le_log_iff pos (by positivity)).mp
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow]
  have h := RiseBinomial.tangent r b (μ := (3/2:ℝ)) (by norm_num)
  rwa [show (3/2:ℝ)/(3/2-1) = 3 by norm_num] at h

/-- Summing the displacement factors costs a geometric factor of three. -/
theorem codes (r b : ℕ) :
    ((RisePrefixes.Codes r b).card:ℝ) ≤ 3*(3/2:ℝ)^r*3^b := by
  rw [RisePrefixes.card_eq]
  induction b with
  | zero =>
    have h := binomial r 0
    simp at h ⊢
    linarith
  | succ b ih =>
    rw [sum_range_succ']
    simp only [Nat.succ_sub_succ_eq_sub, pow_succ', mul_assoc, ← Finset.mul_sum,
      pow_zero, one_mul, Nat.sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have h := binomial r (b+1)
    rw [pow_succ] at h
    linarith only [h, ih]

theorem count {l r : ℕ} {U : Finset ℕ} (le : r ≤ l) (paid : ∀ u ∈ U, Paid l r u) :
    U.card ≤ (RisePrefixes.Codes r (10*r/17-20)).card * 3^(l-r) := by
  classical
  let C := RisePrefixes.Codes r (10*r/17-20)
  let F := fun p => U.filter (RiseProjection.long l p)
  have sub : U ⊆ C.biUnion F := by
    intro u hu
    obtain ⟨a,d,t,hd,⟨lt,X,x,y,ex,eq,path⟩,cnt,fee⟩ := paid u hu
    have hb := budget cnt fee
    obtain ⟨p,z,mem,run⟩ := RisePrefixes.grab (l := r) (b := 10*r/17-20)
      path cnt.ge (by omega) hd
    exact mem_biUnion.mpr ⟨(a,d,p),mem,mem_filter.mpr ⟨hu,lt,X,x,z,ex,eq,run⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  refine (sum_le_card_nsmul C (fun p => (F p).card) (3^(l-r)) ?_).trans_eq (by simp [C])
  rintro ⟨a,d,t⟩ hp
  have h := RiseResidue.card_of_mem (a := a) (D := {d})
    (U := F (a,d,t)) (RisePrefixes.odds hp) le
    (fun u hu => ⟨d,mem_singleton_self _,(mem_filter.mp hu).2⟩)
  simpa only [card_singleton,one_mul] using h

/-- At a fixed excess r the estimate counts all projected addresses
with at least one payment of that excess. -/
theorem fixed {l r : ℕ} {U : Finset ℕ} (le : r ≤ l) (paid : ∀ u ∈ U, Paid l r u) :
    (U.card:ℝ) ≤ (3/3^20:ℝ)*3^l*theta^r := by
  rcases U.eq_empty_or_nonempty with he | ⟨u,hu⟩
  · rw [he, card_empty, Nat.cast_zero]
    unfold theta
    positivity
  let b := 10*r/17-20
  have room : 17*(b+20) ≤ 10*r := by
    obtain ⟨a,d,t,_,_,cnt,fee⟩ := paid u hu
    have := budget cnt fee
    unfold b
    omega
  have scale : (3:ℝ)^(b+20) ≤ ((3:ℝ)^((10:ℝ)/17))^r := by
    rw [← rpow_natCast, ← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 3)]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    have h : (17:ℝ)*((b+20:ℕ):ℝ) ≤ 10*r := by exact_mod_cast room
    linarith only [h]
  calc
    _ ≤ ((RisePrefixes.Codes r b).card:ℝ)*3^(l-r) := by exact_mod_cast count le paid
    _ ≤ 3*(3/2:ℝ)^r*3^b*3^(l-r) := mul_le_mul_of_nonneg_right (codes r b) (by positivity)
    _ = (3/3^20:ℝ)*(3/2)^r*3^(b+20)*3^(l-r) := by rw [pow_add]; ring
    _ ≤ (3/3^20:ℝ)*(3/2)^r*((3:ℝ)^((10:ℝ)/17))^r*3^(l-r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left scale (by positivity)) (by positivity)
    _ = _ := by
      rw [theta, div_pow, div_pow, show (3:ℝ)^l = 3^r*3^(l-r) by
        rw [← pow_add, Nat.add_sub_of_le le]]
      ring

/-- All excesses strictly above L but no larger than the address depth.
The union may overlap across excesses and clocks. -/
theorem tail {l L : ℕ} {U : Finset ℕ}
    (paid : ∀ u ∈ U, ∃ r, L < r ∧ r ≤ l ∧ Paid l r u) :
    (U.card:ℝ) ≤ (63/3^20:ℝ)*3^l*theta^L := by
  classical
  have pos := theta_pos
  suffices ∀ n L : ℕ, l ≤ L+n → ∀ U : Finset ℕ,
      (∀ u ∈ U, ∃ r, L < r ∧ r ≤ l ∧ Paid l r u) →
      (U.card:ℝ) ≤ (63/3^20:ℝ)*3^l*theta^L from this l L (by omega) U paid
  intro n
  induction n with
  | zero =>
    intro L h U all
    have he : U = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu => by
      obtain ⟨r,lo,hi,_⟩ := all u hu
      omega
    rw [he, card_empty, Nat.cast_zero]
    positivity
  | succ n ih =>
    intro L h U all
    by_cases large : L+1 ≤ l
    · let P := Paid l (L+1)
      have low := fixed large (U := U.filter P) (fun _ hu => (mem_filter.mp hu).2)
      have high := ih (L+1) (by omega) (U.filter fun u => ¬ P u) (by
        intro u hu
        obtain ⟨mem,ne⟩ := mem_filter.mp hu
        obtain ⟨r,lo,hi,q⟩ := all u mem
        have diff : r ≠ L+1 := fun eq => ne (by unfold P; rw [← eq]; exact q)
        exact ⟨r,by omega,hi,q⟩)
      have sum := add_le_add low high
      rw [← Nat.cast_add, card_filter_add_card_filter_not, pow_succ theta L] at sum
      have decay := mul_le_mul_of_nonneg_left theta_le
        (show 0 ≤ (3:ℝ)^l*theta^L by positivity)
      linarith only [sum, decay]
    · exact ih L (by omega) U all

open RiseShadow RiseCount RiseProjection SparseCylinderFitsCount

/-- Definitionally the conjunction of Fits and a paid visit of excess r.
No hypothesis that this is the first payment is needed. -/
def Contact (N k r : ℕ) : Prop :=
  Fits N k ∧ ∃ q j y mq : ℕ, q ≤ 4*N+102 ∧
    (2^q*(mq+1) = 3^q*(972*k+68) ∧ 0 < y ∧ 196609*y ≤ 10+144*k ∧
      shortcutStep^[j] y = mq) ∧ shortcutOddCount j y = q+r

/-- Keep the precise excess when projecting from a genuine path. -/
theorem project {N k r : ℕ} (l : ℕ) (bound : r ≤ N+5) (h : Contact N k r) :
    Paid l r ((972*k+68) % 3^l) := by
  obtain ⟨fit,q,j,y,mq,_,⟨rise,_,cash,hit⟩,counted⟩ := h
  change 2^q*(mq+1) = 3^q*(972*k+67+1) at rise
  obtain ⟨w, path, cnt⟩ := reversePath j y
  rw [hit] at path
  obtain ⟨height, hu, _⟩ := RiseCount.data fit
  have pay : 5308443*y ≤ 4*(972*k+67)+2 := by omega
  have fee := (RisePrice.excessPrice height hu rise path (cnt.trans counted) bound).mp pay
  obtain ⟨v,t,x,rfl,cv,p,s⟩ := split_run path (q := q) (by omega)
  rw [List.count_append, cv] at cnt
  have cop := (show Nat.Coprime 2 3 by decide).pow_left q
  obtain ⟨z,hz⟩ := (cop.pow_right q).dvd_of_dvd_mul_left
    (show 2^q ∣ 3^q*(972*k+67+1) from ⟨mq+1,rise.symm⟩)
  have hq : mq+1 = 3^v.count true * z := by
    apply Nat.mul_left_cancel (by positivity : 0 < 2^q)
    rw [cv,rise,hz,mul_left_comm]
  obtain ⟨v',pv,hd,hx⟩ := normalize p hq
  have start : x+1+dist v' = 2^v'.count false * (972*k+67+1) := by
    rw [hx,hd,hz,← mul_assoc,← pow_add,← cv,List.count_false_add_count_true]
  refine ⟨_,_,t,pv.bound,⟨Nat.mod_lt _ (by positivity),_,x,y,rfl,start,s⟩,by omega,?_⟩
  rw [hd]
  rw [List.count_append, show r+(v.count false+t.count false) = v.count false+t.length by
    have := List.count_true_add_count_false t; omega] at fee
  exact fee

/-- The estimate on distinct depth-d addresses, one arbitrary paid lift
per address. Restricting to first payments or to a cylinder is allowed. -/
theorem addresses {N d L : ℕ} {U : Finset ℕ} (hn : d ≤ N)
    (paid : ∀ a ∈ U, ∃ k r, k % 3^d = a ∧ L < r ∧ r ≤ d+5 ∧ Contact N k r) :
    (U.card:ℝ) ≤ (63/3^20:ℝ)*3^(d+5)*theta^L := by
  classical
  choose! k r addr lo hi ok using paid
  let f (a : ℕ) := (972*k a+68) % 3^(d+5)
  have inj : Set.InjOn f (↑U) := by
    intro a ha b hb eq
    have ht : 972*k a+67 ≡ 972*k b+67 [MOD 3^(d+5)] :=
      Nat.ModEq.add_right_cancel' 1 eq
    have hk := (FitsInverseCount.target_mod_iff d (k a) (k b)).mp ht
    unfold Nat.ModEq at hk
    rwa [addr a ha, addr b hb] at hk
  rw [← card_image_of_injOn inj]
  apply tail
  intro u hu
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
  exact ⟨r a,lo a ha,hi a ha,project _ ((hi a ha).trans (by omega)) (ok a ha)⟩

#print axioms fixed
#print axioms tail
#print axioms project
#print axioms addresses
end CollatzConjecture.ShallowTail
