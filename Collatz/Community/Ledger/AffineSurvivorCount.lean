import Collatz.Community.Ledger.ShortcutBasics

/-!
# Intercept counts for binary columns and their all-prefix survivors

For the shortcut map, count distinct depth k outputs on the first 2^k inputs
at odd count t. Both the unrestricted and all-prefix sets of outputs are
supermultiplicative under concatenation of layers. When 2^k ≤ 3^t the
survivors already achieve the binomial count up to a polynomial factor.
A kernel-checked depth-34 example shows why fibres must be considered.
-/

namespace CollatzConjecture.LayerCount
open Finset
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount

/-- The output of a dyadic residue lies inside its ternary block. -/
theorem cap (k r : ℕ) (h : r < 2^k) : T^[k] r < 3^O k r := by
  induction k generalizing r with
  | zero => simpa [shortcutOddCount] using h
  | succ k ih =>
    have mid : T^[k] r < 2*3^O k r := by
      by_cases low : r < 2^k
      · have := ih r low
        omega
      rw [pow_succ] at h
      let x := r-2^k
      have old := ih x (by unfold x;omega)
      have eq : r=x+2^k*1 := by unfold x;omega
      rw [eq,shortcutIterate_add_two_pow_mul,shortcutOddCount_add_pow,mul_one]
      omega
    rw [Function.iterate_succ_apply',shortcutOddCount_succ_last]
    by_cases even : T^[k] r%2=0
    · rw [shortcutStep_of_mod_two_eq_zero even,even,Nat.add_zero]
      omega
    have odd : T^[k] r%2=1 := by omega
    rw [shortcutStep_of_mod_two_eq_one odd,odd,pow_succ]
    omega

theorem unit (k r : ℕ) (h : 0 < O k r) : T^[k] r%3 ≠ 0 := by
  induction k with
  | zero => simp [shortcutOddCount] at h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    rw [shortcutOddCount_succ_last] at h
    by_cases even : T^[k] r%2=0
    · exact shortcutStep_mod_three_ne_zero (ih (by omega))
    have odd : T^[k] r%2=1 := by omega
    have := two_mul_shortcutStep_of_mod_two_eq_one odd
    omega

/-- The quotient is preserved when the input block and output block
are scaled by their respective base powers. -/
theorem quotient (k n : ℕ) : T^[k] n / 3^O k n = n / 2^k := by
  have h := cap k (n%2^k) (Nat.mod_lt _ (Nat.two_pow_pos _))
  have z := shortcutIterate_add_two_pow_mul k (n%2^k) (n/2^k)
  rw [Nat.mod_add_div,shortcutOddCount_mod_pow] at z
  rw [shortcutOddCount_mod_pow] at h
  rw [z,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt h,Nat.zero_add]

/-- Any positive odd-count layer has at most this many distinct outputs. -/
theorem layer_card (k t : ℕ) (p : 0 < t) :
    (((range (2^k)).filter (fun r => O k r=t)).image (T^[k])).card ≤ 2*3^(t-1) := by
  let S := ((range (2^k)).filter (fun r => O k r=t)).image (T^[k])
  have valid {x : ℕ} (hx : x ∈ S) : x < 3*3^(t-1) ∧ x%3≠0 := by
    obtain ⟨r,m,rfl⟩ := mem_image.mp hx
    obtain ⟨l,e⟩ := mem_filter.mp m
    have b := cap k r (mem_range.mp l)
    rw [e] at b
    rw [←pow_succ',Nat.sub_add_cancel p]
    exact ⟨b,unit k r (e.symm ▸ p)⟩
  suffices S.card ≤ (range (2*3^(t-1))).card by simpa only [card_range] using this
  apply card_le_card_of_injOn (fun x : ℕ => x - x/3 - 1)
  · intro x hx
    have := valid hx
    exact mem_range.mpr (show x-x/3-1 < 2*3^(t-1) by omega)
  intro x hx y hy e
  have u := valid hx
  have v := valid hy
  change x-x/3-1=y-y/3-1 at e
  omega

#print axioms layer_card
#print axioms cap
#print axioms unit
#print axioms quotient
end CollatzConjecture.LayerCount

namespace CollatzConjecture.PairedLayer
open Function

/-- Distinct normalized intercepts at fixed dyadic depth and odd count. -/
def Y (k t : ℕ) : Finset ℕ :=
  ((Finset.range (2^k)).filter (fun r => shortcutOddCount k r = t)).image (shortcutStep^[k])

theorem mem_Y {k t y : ℕ} : y ∈ Y k t ↔
    ∃ r : ℕ, r < 2^k ∧ shortcutOddCount k r = t ∧ shortcutStep^[k] r = y := by
  simp [Y, and_assoc]

theorem translate (b t v x : ℕ) (hx : x < 2^b) :
    ∃ h q : ℕ, h < 2^b ∧ v + 3^t*h = x + 2^b*q := by
  let perm (h : Fin (2^b)) : Fin (2^b) :=
    ⟨(v + 3^t*h.val) % (2^b), Nat.mod_lt _ (by positivity)⟩
  have inj : Injective perm := by
    intro i j e
    have ee : Nat.ModEq (2^b) (v+3^t*i.val) (v+3^t*j.val) := congrArg Fin.val e
    have cop : Nat.Coprime (2^b) (3^t) := ((by decide : Nat.Coprime 2 3).pow_left b).pow_right t
    have eq := Nat.ModEq.cancel_left_of_coprime cop (ee.add_left_cancel' v)
    exact Fin.ext (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt i.isLt,Nat.mod_eq_of_lt j.isLt] using eq)
  obtain ⟨h,hh⟩ := Finite.surjective_of_injective inj ⟨x,hx⟩
  have e : (v+3^t*h.val) % (2^b) = x := congrArg Fin.val hh
  refine ⟨h.val,(v+3^t*h.val)/(2^b),h.isLt,?_⟩
  rw [← e, Nat.mod_add_div]

/-- Concatenation of binary blocks gives supermultiplicative layer sizes. -/
theorem card_mul_le (a t b u : ℕ) : (Y a t).card * (Y b u).card ≤ (Y (a+b) (t+u)).card := by
  classical
  let rep (y : ℕ) := if hy : y ∈ Y b u then (mem_Y.mp hy).choose else 0
  let decode (z : ℕ) : ℕ × ℕ :=
    ((rep (z % 3^u)+2^b*(z / 3^u)) % 3^t, z % 3^u)
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_surjOn decode
  intro ⟨v,y⟩ hy
  obtain ⟨hv,hy⟩ := Finset.mem_product.mp hy
  obtain ⟨r,hr,ot,rv⟩ := mem_Y.mp hv
  have rhs : rep y < 2^b ∧ shortcutOddCount b (rep y) = u ∧ shortcutStep^[b] (rep y) = y := by
    simpa only [rep,dite_eq_left hy] using (mem_Y.mp hy).choose_spec
  obtain ⟨hx,ou,xy⟩ := rhs
  obtain ⟨h,q,hh,glue⟩ := translate b t v (rep y) hx
  have early : shortcutStep^[a] (r+2^a*h) = rep y+2^b*q := by
    rwa [shortcutIterate_add_two_pow_mul,ot,rv]
  have late : shortcutStep^[b] (rep y+2^b*q) = y+3^u*q := by
    rw [shortcutIterate_add_two_pow_mul,ou,xy]
  have high : y < 3^u := by simpa only [ou,xy] using LayerCount.cap b (rep y) hx
  have low : v < 3^t := by simpa only [ot,rv] using LayerCount.cap a r hr
  refine ⟨y+3^u*q, mem_Y.mpr ⟨r+2^a*h,?_,?_,?_⟩,?_⟩
  · calc
      r+2^a*h < 2^a+2^a*h := Nat.add_lt_add_right hr _
      _ = 2^a*(h+1) := by ring
      _ ≤ 2^a*2^b := Nat.mul_le_mul_left _ hh
      _ = 2^(a+b) := (pow_add _ _ _).symm
  · rw [shortcutOddCount_iterate_add,shortcutOddCount_add_pow,early,
      shortcutOddCount_add_pow,ot,ou]
  · rw [Nat.add_comm a b,Function.iterate_add_apply,early,late]
  · have rem : (y+3^u*q) % (3^u) = y := by
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt high]
    have quot : (y+3^u*q) / (3^u) = q := by
      rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt high,Nat.zero_add]
    simp only [decode,rem,quot,←glue,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low]

#print axioms card_mul_le
end CollatzConjecture.PairedLayer

/-!
# Odd positions parameterize a complete dyadic block

A new high input bit leaves the earlier parities fixed and flips the
last one, because the shortcut slope is odd. The resulting bijection
with subsets gives the cardinality of every odd-count layer.
-/
namespace CollatzConjecture.PairedLayer
open Finset
local notation "T" => shortcutStep
set_option maxHeartbeats 1300000

def word (k r : ℕ) := (range k).filter fun j => T^[j] r % 2 = 1

theorem mem_word {k r j : ℕ} : j ∈ word k r ↔ j < k ∧ T^[j] r % 2 = 1 := by
  simp only [word,mem_filter,mem_range]

theorem word_sub (k r : ℕ) : word k r ⊆ range k := filter_subset _ _

theorem word_card (k r : ℕ) : (word k r).card = shortcutOddCount k r := by
  induction k with
  | zero => simp [word,shortcutOddCount]
  | succ k ih =>
    have absent : k ∉ word k r := by simp [mem_word]
    rw [shortcutOddCount_succ_last,←ih]
    unfold word at *
    rw [range_add_one,filter_insert]
    split
    · rw [card_insert_of_notMem absent]
      omega
    omega

theorem word_add (k r q : ℕ) : word k (r+2^k*q) = word k r := by
  ext j
  rw [mem_word,mem_word]
  apply and_congr_right
  intro h
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (show j+1 ≤ k from h)
  have u : r+2^k*q = r+2^j*(2*(2^m*q)) := by rw [e,pow_add,pow_succ];ring
  rw [u,shortcutIterate_add_pow,Nat.mul_left_comm (shortcutSlope j r) 2]
  omega

private theorem restrict_word {k r s : ℕ} (eq : word (k+1) r=word (k+1) s) :
    word k r=word k s := by
  ext j
  have h : j ∈ word (k+1) r ↔ j ∈ word (k+1) s := by rw [eq]
  simp only [mem_word] at h ⊢
  omega

private theorem split_bit {k r : ℕ} (h : r < 2^(k+1)) :
    ∃ x e, x < 2^k ∧ e < 2 ∧ r=x+2^k*e := by
  rw [pow_succ] at h
  by_cases b : r < 2^k
  · exact ⟨r,0,b,by decide,by simp⟩
  exact ⟨r-2^k,1,by omega,by decide,by omega⟩

theorem word_inj {k r s : ℕ} (hr : r < 2^k) (hs : s < 2^k) (eq : word k r = word k s) :
    r=s := by
  induction k generalizing r s with
  | zero => simp only [pow_zero] at hr hs;omega
  | succ k ih =>
    obtain ⟨x,i,b,o,rfl⟩ := split_bit hr
    obtain ⟨y,j,c,p,rfl⟩ := split_bit hs
    have old := restrict_word eq
    rw [word_add,word_add] at old
    obtain rfl := ih b c old
    have last : k ∈ word (k+1) (x+2^k*i) ↔ k ∈ word (k+1) (x+2^k*j) := by rw [eq]
    simp only [mem_word,Nat.lt_succ_self,true_and,shortcutIterate_add_pow] at last
    have odd := shortcutSlope_mod_two k x
    have e : i=j := by
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;>
        rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;>
        simp only [mul_zero,mul_one] at last <;> omega
    rw [e]

theorem word_image (k : ℕ) : (range (2^k)).image (word k) = (range k).powerset := by
  have inj : Set.InjOn (word k) (range (2^k)) :=
    fun _ hr _ hs => word_inj (mem_range.mp hr) (mem_range.mp hs)
  apply eq_of_subset_of_card_le
  · intro s h
    obtain ⟨r,_,rfl⟩ := mem_image.mp h
    exact mem_powerset.mpr (word_sub _ _)
  rw [card_image_of_injOn inj,card_powerset,card_range,card_range]

theorem realizes {k : ℕ} (l : Finset ℕ) (sub : l ⊆ range k) :
    ∃ r < 2^k, word k r = l := by
  have h := mem_powerset.mpr sub
  rw [←word_image] at h
  simpa only [mem_image,mem_range] using h

theorem binom (k t : ℕ) :
    ((range (2^k)).filter (fun r => shortcutOddCount k r=t)).card = k.choose t := by
  suffices ((range (2^k)).filter (fun r => shortcutOddCount k r=t)).card =
      (powersetCard t (range k)).card by simpa only [card_powersetCard,card_range] using this
  apply card_bij (fun r _ => word k r)
  · intro r h
    exact mem_powersetCard.mpr ⟨word_sub _ _,(word_card k r).trans (mem_filter.mp h).2⟩
  · intro r hr s hs
    exact word_inj (mem_range.mp (mem_filter.mp hr).1) (mem_range.mp (mem_filter.mp hs).1)
  intro l h
  obtain ⟨sub,o⟩ := mem_powersetCard.mp h
  obtain ⟨r,b,e⟩ := realizes l sub
  exact ⟨r,mem_filter.mpr ⟨mem_range.mpr b,by rw [←word_card,e,o]⟩,e⟩

#print axioms word_inj
#print axioms word_card
#print axioms realizes
#print axioms binom
end CollatzConjecture.PairedLayer

namespace CollatzConjecture.PairedLayer

private theorem periodic_lift (k r : ℕ) :
    ∃ h : ℕ, shortcutStep^[k] (r + 2^k*h) % 2^k = r % 2^k := by
  obtain ⟨h,q,_,e⟩ := translate k (shortcutOddCount k r) (shortcutStep^[k] r)
    (r % 2^k) (Nat.mod_lt _ (by positivity))
  exact ⟨h,by rw [shortcutIterate_add_two_pow_mul,e,Nat.add_mul_mod_self_left,Nat.mod_mod]⟩

private def periodic (k r : ℕ) := r + 2^k*Nat.find (periodic_lift k r)

private theorem periodic_return (k r : ℕ) :
    shortcutStep^[k] (periodic k r) % 2^k = r % 2^k :=
  Nat.find_spec (periodic_lift k r)

/-- Start reading the length-k parity word at position j, wrapping past its end. -/
def rot (k j r : ℕ) := shortcutStep^[j] (periodic k r) % 2^k

theorem rot_lt (k j r : ℕ) : rot k j r < 2^k := Nat.mod_lt _ (by positivity)

private theorem block_count {k l : ℕ} (h : l ≤ k) (x : ℕ) :
    shortcutOddCount l (x % 2^k) = shortcutOddCount l x := by
  have eq : 2^k = (2:ℕ)^l * 2^(k-l) := by rw [←pow_add,Nat.add_sub_of_le h]
  conv_rhs => rw [← Nat.mod_add_div x (2^k)]
  rw [show 2^k*(x/2^k) = 2^l*(2^(k-l)*(x/2^k)) by rw [← mul_assoc,←eq],
    shortcutOddCount_add_pow]

private theorem periodic_count {k l : ℕ} (h : l ≤ k) (r : ℕ) :
    shortcutOddCount l (periodic k r) = shortcutOddCount l r := by
  rw [← block_count h,periodic,Nat.add_mul_mod_self_left,block_count h]

private theorem rot_count_eq {k j l : ℕ} (hj : j ≤ k) (hl : l ≤ k) (r : ℕ) :
    shortcutOddCount l (rot k j r)+shortcutOddCount j r =
      shortcutOddCount (j+l) (periodic k r) := by
  rw [rot, block_count hl,shortcutOddCount_iterate_add, periodic_count hj,Nat.add_comm]

theorem rot_count_le {k j l : ℕ} (h : j+l ≤ k) (r : ℕ) :
    shortcutOddCount l (rot k j r)+shortcutOddCount j r =
      shortcutOddCount (j+l) r := by
  rw [rot_count_eq (by omega) (by omega),periodic_count h]

theorem rot_count_ge {k j l : ℕ} (hj : j < k) (hl : l ≤ k) (h : k ≤ j+l) (r : ℕ) :
    shortcutOddCount l (rot k j r)+shortcutOddCount j r =
      shortcutOddCount k r+shortcutOddCount (j+l-k) r := by
  have hs : j+l-k ≤ k := by omega
  rw [rot_count_eq hj.le hl, ←Nat.add_sub_of_le h, shortcutOddCount_iterate_add,
    periodic_count (le_refl k), ←block_count hs (shortcutStep^[k] _),
    periodic_return, block_count hs]
  rw [Nat.add_sub_cancel_left]

theorem rot_count {k j : ℕ} (hj : j < k) (r : ℕ) :
    shortcutOddCount k (rot k j r) = shortcutOddCount k r := by
  have h := rot_count_ge hj (le_refl k) (by omega) r
  rw [Nat.add_sub_cancel] at h
  omega

theorem rot_parity {k j l : ℕ} (hj : j < k) (hl : l < k) (r : ℕ) :
    shortcutStep^[l] (rot k j r) % 2 = shortcutStep^[(j+l)%k] r % 2 := by
  by_cases h : j+l < k
  · have hp := rot_count_le h.le r
    have hs := rot_count_le (k:=k) (j:=j) (l:=l+1) (by omega) r
    rw [←Nat.add_assoc,shortcutOddCount_succ_last,shortcutOddCount_succ_last] at hs
    rw [Nat.mod_eq_of_lt h]
    omega
  · have hp := rot_count_ge hj hl.le (by omega) r
    have hs := rot_count_ge hj (show l+1 ≤ k by omega) (by omega) r
    rw [shortcutOddCount_succ_last,show j+(l+1)-k=j+l-k+1 by omega,
      shortcutOddCount_succ_last] at hs
    rw [Nat.mod_eq_sub_mod (by omega : k ≤ j+l), Nat.mod_eq_of_lt (by omega : j+l-k < k)]
    omega

#print axioms rot_parity
#print axioms rot_count
end CollatzConjecture.PairedLayer

namespace CollatzConjecture.PairedLayer

/-- The multiplicative slope is at least one through every prefix. -/
def Gain (k r : ℕ) : Prop := ∀ j ≤ k, 2^j ≤ 3^shortcutOddCount j r

private theorem gain_bounds_aux (k r : ℕ) (hg : Gain k r) :
    let t := shortcutOddCount k r
    let y := shortcutStep^[k] r
    3^t*(3*r) ≤ 3*2^k*y ∧ 3*2^k*y ≤ 3^t*(3*r+t) := by
  induction k with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    let t := shortcutOddCount k r
    let y := shortcutStep^[k] r
    obtain ⟨lo,hi⟩ := ih (fun j hj => hg j (Nat.le_succ_of_le hj))
    change 3^t*(3*r) ≤ 3*2^k*y at lo
    change 3*2^k*y ≤ 3^t*(3*r+t) at hi
    have cut : 2^k ≤ 3^t := hg k (Nat.le_succ k)
    dsimp only
    rw [shortcutOddCount_succ_last, Function.iterate_succ_apply']
    change 3^(t+y%2)*(3*r) ≤ 3*2^(k+1)*shortcutStep y ∧
      3*2^(k+1)*shortcutStep y ≤ 3^(t+y%2)*(3*r+(t+y%2))
    rw [show 3*2^(k+1)*shortcutStep y = 3*2^k*(2*shortcutStep y) by rw [pow_succ]; ring]
    rcases Nat.mod_two_eq_zero_or_one y with h | h
    · simpa only [h,Nat.add_zero,two_mul_shortcutStep_of_mod_two_eq_zero h] using And.intro lo hi
    · rw [h,two_mul_shortcutStep_of_mod_two_eq_one h,pow_succ]
      constructor <;> nlinarith only [lo,hi,cut,Nat.zero_le (2^k)]

theorem gain_bounds (k r : ℕ) (hg : Gain k r) :
    let t := shortcutOddCount k r
    let y := shortcutStep^[k] r
    3^(t+1)*r ≤ 3*2^k*y ∧ 3*2^k*y ≤ 3^t*(3*r+t) := by
  simpa only [pow_succ,Nat.mul_assoc] using gain_bounds_aux k r hg

/-- Any two starts in one gain fibre are at most a third of the odd count apart. -/
theorem gain_width {k t y r s : ℕ} (hr : Gain k r) (hs : Gain k s)
    (cr : shortcutOddCount k r = t) (cs : shortcutOddCount k s = t)
    (er : shortcutStep^[k] r = y) (es : shortcutStep^[k] s = y) : s ≤ r + t/3 := by
  have ⟨_,upper⟩ := gain_bounds_aux k r hr
  have ⟨lower,_⟩ := gain_bounds_aux k s hs
  simp only [cr,er] at upper
  simp only [cs,es] at lower
  have le : 3*s ≤ 3*r+t := Nat.le_of_mul_le_mul_left (lower.trans upper) (by positivity : 0 < 3^t)
  omega

/-- The bound holds for any finite set of starts with the stated count and endpoint. -/
theorem gain_fibre_card (S : Finset ℕ) {k t y : ℕ}
    (good : ∀ r ∈ S, Gain k r ∧ shortcutOddCount k r = t ∧ shortcutStep^[k] r = y) :
    S.card ≤ t/3+1 := by
  obtain empty | nonempty := S.eq_empty_or_nonempty
  · simp [empty]
  let r := S.min' nonempty
  obtain ⟨hr,cr,er⟩ := good r (S.min'_mem nonempty)
  have inside : S ⊆ Finset.Icc r (r+t/3) := by
    intro s mem
    obtain ⟨hs,cs,es⟩ := good s mem
    exact Finset.mem_Icc.mpr ⟨S.min'_le s mem, gain_width hr hs cr cs er es⟩
  have size := Finset.card_le_card inside
  rwa [Nat.card_Icc,show r+t/3+1-r = t/3+1 by omega] at size

#print axioms gain_bounds
#print axioms gain_width
#print axioms gain_fibre_card
end CollatzConjecture.PairedLayer

namespace CollatzConjecture.PairedLayer

local notation "O" => shortcutOddCount
/-- Cut after the smallest proper-prefix slope. -/
theorem cut {k r : ℕ} (pos : 0 < k) (ok : 2^k ≤ 3^O k r) :
    ∃ j < k, ∀ l ≤ k, ∀ v : ℕ,
      (j+l ≤ k → v + O j r = O (j+l) r) →
      (k ≤ j+l → v + O j r = O k r + O (j+l-k) r) →
      2^l ≤ 3^v := by
  let S (j : ℕ) := (3:ℚ)^(O j r) / 2^j
  obtain ⟨j,low,mb⟩ := (Finset.range k).exists_min_image S (Finset.nonempty_range_iff.mpr pos.ne')
  have small := Finset.mem_range.mp low
  have best (i : ℕ) (hi : i < k) :
      3^(O j r)*2^i ≤ 3^(O i r)*2^j := by
    have q : (3:ℚ)^(O j r)*2^i ≤ 3^(O i r)*2^j :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mp (mb i (Finset.mem_range.mpr hi))
    exact_mod_cast q
  refine ⟨j,small,fun l hl v first wrap => ?_⟩
  have flip : 2^l * (3^(O j r)*2^j) ≤ 3^v * (3^(O j r)*2^j) := by
    rw [show 2^l*(3^(O j r)*2^j)=3^(O j r)*2^(j+l) by rw [pow_add];ring,
        ←mul_assoc (3^v),←pow_add]
    by_cases lt : j+l < k
    · rw [first lt.le]
      exact best _ lt
    have g := best (j+l-k) (by omega)
    have ge : k ≤ j+l := by omega
    rw [wrap ge,pow_add (3:ℕ),mul_assoc]
    calc
      _ = 2^k*(3^O j r*2^(j+l-k)) := by
        rw [mul_left_comm (2^k),←pow_add,Nat.add_sub_of_le ge]
      _ ≤ _ := Nat.mul_le_mul ok g
  exact Nat.le_of_mul_le_mul_right flip (by positivity)

#print axioms cut
end CollatzConjecture.PairedLayer

/-!
# A polynomial loss bound for the surviving layer of binary columns
-/
namespace CollatzConjecture.PairedLayer
open Finset Function
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount

theorem rotate_back {k j r : ℕ} (small : j < k) (hr : r < 2^k) :
    rot k ((k-j)%k) (rot k j r) = r := by
  have pk : 0 < k := by omega
  apply word_inj (rot_lt _ _ _) hr
  ext l
  rw [mem_word,mem_word]
  by_cases hl : l < k
  · have hb := Nat.mod_lt (k-j) pk
    rw [rot_parity hb hl,rot_parity small (Nat.mod_lt _ pk)]
    have res : (j+((k-j)%k+l)%k)%k=l := by
      rw [Nat.add_mod_mod, ←Nat.add_assoc, Nat.add_comm j, Nat.add_assoc, Nat.mod_add_mod,
        ←Nat.add_assoc, Nat.sub_add_cancel small.le,
        Nat.add_mod_left,Nat.mod_eq_of_lt hl]
    rw [res]
  · simp [hl]

open scoped Classical
noncomputable def survivors (k t : ℕ) : Finset ℕ :=
  (range (2^k)).filter (fun r => O k r=t ∧ Gain k r)

noncomputable def outputs (k t : ℕ) : Finset ℕ :=
  (survivors k t).image (T^[k])

theorem survive_count {k t : ℕ} (pos : 0 < k) (slope : 2^k ≤ 3^t) :
    k.choose t ≤ k * (survivors k t).card := by
  rw [←binom]
  conv => rhs; lhs; rw [←card_range k]
  rw [←card_product]
  apply card_le_card_of_surjOn (fun z : ℕ × ℕ => rot k z.1 z.2)
  intro r hr
  obtain ⟨h,hc⟩ := mem_filter.mp hr
  obtain ⟨j,lt,good⟩ := cut (r:=r) pos (by rw [hc]; exact slope)
  refine ⟨⟨(k-j)%k,rot k j r⟩,mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ pos),?_⟩,
    rotate_back lt (mem_range.mp h)⟩
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (rot_lt _ _ _),(rot_count lt r).trans hc,?_⟩
  intro l hl
  exact good l hl _ (fun h => rot_count_le h r) (fun h => rot_count_ge lt hl h r)

theorem fibres (k t : ℕ) :
    (survivors k t).card ≤ (outputs k t).card * (t/3+1) := by
  have maps : ∀ r ∈ survivors k t, T^[k] r ∈ outputs k t :=
    fun r h => mem_image_of_mem _ h
  have add := sum_fiberwise_of_maps_to maps (fun _ => (1:ℕ))
  simp only [sum_const,nsmul_eq_mul,mul_one, Nat.cast_id] at add
  rw [←add,←smul_eq_mul,←sum_const]
  refine sum_le_sum fun y _ => gain_fibre_card (k:=k) (t:=t) (y:=y) _ ?_
  intro r h
  obtain ⟨a,e⟩ := mem_filter.mp h
  obtain ⟨_,c,g⟩ := mem_filter.mp a
  exact ⟨g,c,e⟩

/-- Every retained layer above the gain threshold has at least
choose(k,t)/(k*(floor(t/3)+1)) distinct normalized intercepts. -/
theorem lower {k t : ℕ} (pos : 0 < k) (slope : 2^k ≤ 3^t) :
    k.choose t ≤ k * ((outputs k t).card * (t/3+1)) :=
  (survive_count pos slope).trans (Nat.mul_le_mul_left k (fibres k t))

#print axioms rotate_back
#print axioms survive_count
#print axioms fibres
#print axioms lower
end CollatzConjecture.PairedLayer

namespace CollatzConjecture.PairedLayer
open Function Finset
theorem mem_outputs {k t y : ℕ} : y ∈ outputs k t ↔
    ∃ r : ℕ, r < 2^k ∧ shortcutOddCount k r = t ∧ Gain k r ∧ shortcutStep^[k] r = y := by
  simp [outputs,survivors,and_assoc]

private theorem prefix_add {j a : ℕ} (h : j ≤ a) (r q : ℕ) :
    shortcutOddCount j (r+2^a*q) = shortcutOddCount j r := by
  have eq : 2^a = (2:ℕ)^j * 2^(a-j) := by rw [←pow_add,Nat.add_sub_of_le h]
  rw [eq,mul_assoc,shortcutOddCount_add_pow]

/-- Concatenation of binary blocks gives supermultiplicative layer sizes. -/
theorem outputs_mul_le (a t b u : ℕ) : (outputs a t).card * (outputs b u).card ≤ (outputs (a+b) (t+u)).card := by
  classical
  let rep (y : ℕ) := if hy : y ∈ outputs b u then (mem_outputs.mp hy).choose else 0
  let decode (z : ℕ) : ℕ × ℕ :=
    ((rep (z % 3^u)+2^b*(z / 3^u)) % 3^t, z % 3^u)
  rw [← Finset.card_product]
  apply Finset.card_le_card_of_surjOn decode
  intro ⟨v,y⟩ hy
  obtain ⟨hv,hy⟩ := Finset.mem_product.mp hy
  obtain ⟨r,hr,ot,gr,rv⟩ := mem_outputs.mp hv
  have rhs : rep y < 2^b ∧ shortcutOddCount b (rep y) = u ∧ Gain b (rep y) ∧ shortcutStep^[b] (rep y) = y := by
    simpa only [rep,dite_eq_left hy] using (mem_outputs.mp hy).choose_spec
  obtain ⟨hx,ou,gx,xy⟩ := rhs
  obtain ⟨h,q,hh,glue⟩ := translate b t v (rep y) hx
  have early : shortcutStep^[a] (r+2^a*h) = rep y+2^b*q := by
    rwa [shortcutIterate_add_two_pow_mul,ot,rv]
  have late : shortcutStep^[b] (rep y+2^b*q) = y+3^u*q := by
    rw [shortcutIterate_add_two_pow_mul,ou,xy]
  have high : y < 3^u := by simpa only [ou,xy] using LayerCount.cap b (rep y) hx
  have low : v < 3^t := by simpa only [ot,rv] using LayerCount.cap a r hr
  refine ⟨y+3^u*q, mem_outputs.mpr ⟨r+2^a*h,?_,?_,?_,?_⟩,?_⟩
  · calc
      r+2^a*h < 2^a+2^a*h := Nat.add_lt_add_right hr _
      _ = 2^a*(h+1) := by ring
      _ ≤ 2^a*2^b := Nat.mul_le_mul_left _ hh
      _ = 2^(a+b) := (pow_add _ _ _).symm
  · rw [shortcutOddCount_iterate_add,shortcutOddCount_add_pow,early,
      shortcutOddCount_add_pow,ot,ou]
  · intro j hj
    by_cases top : j ≤ a
    · rw [prefix_add top]
      exact gr j top
    · have more : j-a ≤ b := by omega
      have eq : j=a+(j-a) := by omega
      rw [eq,shortcutOddCount_iterate_add,early,prefix_add more,shortcutOddCount_add_pow,pow_add,pow_add]
      exact Nat.mul_le_mul (gr a (by omega)) (gx _ more)
  · rw [Nat.add_comm a b,Function.iterate_add_apply,early,late]
  · have rem : (y+3^u*q) % (3^u) = y := by
      rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt high]
    have quot : (y+3^u*q) / (3^u) = q := by
      rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt high,Nat.zero_add]
    simp only [decode,rem,quot,←glue,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low]

#print axioms outputs_mul_le
end CollatzConjecture.PairedLayer

namespace CollatzConjecture.PairedLayer

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 6000 in
theorem gain_collision :
    ∃ r s : ℕ, r < s ∧ s < 2^34 ∧ Gain 34 r ∧ Gain 34 s ∧
      shortcutOddCount 34 r = 22 ∧ shortcutOddCount 34 s = 22 ∧
      shortcutStep^[34] r = 13581056558 ∧ shortcutStep^[34] s = 13581056558 := by
  have split (x : ℕ) (h : ∀ i : Fin 35, 2^i.val ≤ 3^shortcutOddCount i.val x) :
      Gain 34 x := fun i hi => h ⟨i,by omega⟩
  refine ⟨7435082747,7435082751,by decide,by decide,split _ ?_,split _ ?_,?_⟩ <;>
    decide +kernel

#print axioms gain_collision
end CollatzConjecture.PairedLayer
