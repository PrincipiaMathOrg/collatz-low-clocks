import Collatz.Community.Ledger.OneFamilyPaperSourceRule
import Collatz.Community.Ledger.TriplingSparseRowZero
import Collatz.Community.Ledger.ShortcutBasics

/-!
# Balanced rotations and two original source horizons

A parity word with nonnegative total multiplier in log scale has a good
rotation. Realize each good word followed by a safety margin of odd inputs
on the actual odd affine progression. Then carry both source horizons, with
their own arrival clocks, through the same state.
-/

namespace CollatzConjecture.BalancedSource
open Finset

def Good (t k : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ range t ∧ S.card = k ∧ ∀ j ≤ t, 2^j ≤ 3^(S ∩ range j).card

private def weight (S : Finset ℕ) (j : ℕ) := (S ∩ range j).card

private theorem weight_step (S : Finset ℕ) (i : ℕ) :
    weight S (i+1) = weight S i + if i ∈ S then 1 else 0 := by
  have absent : i ∉ S ∩ range i := by simp
  unfold weight
  rw [range_add_one,inter_comm S,inter_insert,inter_comm (range i)]
  split
  · rw [card_insert_of_notMem absent]
  · rw [Nat.add_zero]

private def turn (t j : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (range t).filter (fun i => (j+i)%t ∈ S)

private theorem turn_back {t j : ℕ} {S : Finset ℕ} (hj : j < t) (sub : S ⊆ range t) :
    turn t (t-j) (turn t j S) = S := by
  ext i
  simp only [turn,mem_filter,mem_range]
  by_cases hi : i < t
  · have rev : (j+((t-j+i)%t))%t=i := by
      rw [Nat.add_mod_mod,←Nat.add_assoc,Nat.add_sub_of_le hj.le,
        Nat.add_mod_left,Nat.mod_eq_of_lt hi]
    simp only [rev, hi, Nat.mod_lt _ (show 0 < t by omega),true_and]
  · exact iff_of_false (fun h => hi h.1) (fun h => hi (mem_range.mp (sub h)))

private theorem in_turn {t i : ℕ} (hi : i < t) (j : ℕ) (S : Finset ℕ) :
    i ∈ turn t j S ↔ (j+i)%t ∈ S := by
  simp [turn, hi]

private theorem before_wrap {t j l : ℕ} (le : j+l ≤ t) (S : Finset ℕ) :
    weight (turn t j S) l + weight S j = weight S (j+l) := by
  induction l with
  | zero => simp [weight]
  | succ l ih =>
    rw [weight_step, Nat.add_right_comm,ih (by omega),
      ←Nat.add_assoc j l 1, weight_step]
    simp only [in_turn (by omega : l < t),Nat.mod_eq_of_lt (by omega : j+l < t)]

private theorem after_wrap {t j l : ℕ} (hj : j < t) (hl : l ≤ t) (ge : t ≤ j+l)
    (S : Finset ℕ) :
    weight (turn t j S) l + weight S j = weight S t + weight S (j+l-t) := by
  induction l with
  | zero => omega
  | succ l ih =>
    by_cases old : t ≤ j+l
    · rw [weight_step,Nat.add_right_comm,ih (by omega) old,
        show j+l.succ-t = j+l-t+1 by omega,weight_step S (j+l-t),Nat.add_assoc]
      simp only [in_turn (by omega : l < t),Nat.mod_eq_sub_mod old,
        Nat.mod_eq_of_lt (by omega : j+l-t < t)]
    · have eq : j+l.succ=t := by omega
      rw [before_wrap eq.le,eq,Nat.sub_self]
      simp [weight]

private theorem full_weight {t : ℕ} {S : Finset ℕ} (sub : S ⊆ range t) :
    weight S t = S.card := by
  rw [weight,inter_eq_left.mpr sub]

/-- Cutting at a proper prefix of minimum ratio gives a cyclically balanced word. -/
private theorem good_turn {t k : ℕ} (ht : 0 < t) (h : 2^t ≤ 3^k)
    (S : Finset ℕ) (sub : S ⊆ range t) (size : S.card = k) :
    ∃ j < t, Good t k (turn t j S) := by
  let ratio (j : ℕ) := (3:ℚ)^(weight S j) / 2^j
  obtain ⟨j,hj,minimum⟩ := (range t).exists_min_image ratio (nonempty_range_iff.mpr ht.ne')
  have small := mem_range.mp hj
  have best (i : ℕ) (hi : i < t) :
      3^(weight S j)*2^i ≤ 3^(weight S i)*2^j := by
    have q : (3:ℚ)^(weight S j)*2^i ≤ 3^(weight S i)*2^j :=
      (div_le_div_iff₀ (by positivity) (by positivity)).mp (minimum i (mem_range.mpr hi))
    exact_mod_cast q
  have sub' : turn t j S ⊆ range t := filter_subset _ _
  have count := after_wrap small (le_refl t) (by omega) S
  rw [full_weight sub',full_weight sub,Nat.add_sub_cancel,size] at count
  refine ⟨j,small,sub',Nat.add_right_cancel count,?_⟩
  intro l hl
  let v := weight (turn t j S) l
  have flip : 2^l * (3^(weight S j)*2^j) ≤ 3^v * (3^(weight S j)*2^j) := by
    rw [show 2^l*(3^(weight S j)*2^j)=3^(weight S j)*2^(j+l) by rw [pow_add];ring,
        ←mul_assoc (3^v),←pow_add]
    by_cases lt : j+l < t
    · have first : v + weight S j = weight S (j+l) := before_wrap lt.le S
      rw [first]
      exact best _ lt
    have g := best (j+l-t) (by omega)
    have ge : t ≤ j+l := by omega
    have wrap : v + weight S j = weight S t + weight S (j+l-t) := after_wrap small hl ge S
    rw [wrap,full_weight sub,size,pow_add (3:ℕ),mul_assoc]
    calc
      _ = 2^t*(3^(weight S j)*2^(j+l-t)) := by
        rw [mul_left_comm (2^t),←pow_add,Nat.add_sub_of_le ge]
      _ ≤ _ := Nat.mul_le_mul h g
  exact Nat.le_of_mul_le_mul_right flip (by positivity)

/-- A balanced word and its cut position determine the original word. -/
theorem good_count {t k : ℕ} (ht : 0 < t) (h : 2^t ≤ 3^k) :
    ∃ G : Finset (Finset ℕ), (∀ S ∈ G, Good t k S) ∧ t.choose k ≤ t * G.card := by
  classical
  let G := (powersetCard k (range t)).filter (Good t k)
  refine ⟨G,fun _ hs => (mem_filter.mp hs).2,?_⟩
  have size : (powersetCard k (range t)).card = t.choose k := by
    rw [card_powersetCard,card_range]
  rw [←size]
  conv => rhs; lhs; rw [←card_range t]
  rw [←card_product]
  apply card_le_card_of_surjOn (fun z : ℕ × Finset ℕ => turn t (t-z.1) z.2)
  intro S hs
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hs
  obtain ⟨j,hj,good⟩ := good_turn ht h S sub sz
  exact ⟨⟨j,turn t j S⟩,mem_product.mpr ⟨mem_range.mpr hj,
    mem_filter.mpr ⟨mem_powersetCard.mpr ⟨good.1,good.2.1⟩,good⟩⟩,turn_back hj sub⟩

#print axioms good_count
end CollatzConjecture.BalancedSource

/-!
# Prescribed parity positions along an odd affine progression

Adding the new high bit to the affine parameter preserves all earlier
counts. The odd multiplier and odd shortcut slope flip the next parity.
-/
namespace CollatzConjecture.BalancedSource
open Finset
local notation "T" => shortcutStep
local notation "O" => shortcutOddCount

theorem count_shift (A β z n j q : ℕ) (h : j≤n) :
    O j (A+β*(z+2^n*q)) = O j (A+β*z) := by
  obtain ⟨v,e⟩ := pow_dvd_pow (2:ℕ) h
  rw [show A+β*(z+2^n*q) = A+β*z+2^j*(β*v*q) by rw [e];ring,
    shortcutOddCount_add_pow]

private theorem card_step (S : Finset ℕ) (n : ℕ) :
    (S ∩ range (n+1)).card = (S ∩ range n).card + if n ∈ S then 1 else 0 := by
  rw [range_add_one]
  by_cases h : n∈S
  · rw [inter_insert_of_mem h,card_insert_of_notMem (by simp),ite_eq_left h]
  rw [inter_insert_of_notMem h,ite_eq_right h,Nat.add_zero]

theorem realize (A β n : ℕ) (hb : Odd β) (S : Finset ℕ) :
    ∃! z : ℕ, z < 2^n ∧ ∀ j ≤ n, O j (A+β*z) = (S ∩ range j).card := by
  induction n with
  | zero =>
    refine ⟨0,⟨by decide,?_⟩,fun z h => ?_⟩
    · intro j h
      rw [show j=0 by omega]
      simp [shortcutOddCount]
    have := h.1
    omega
  | succ n ih =>
    obtain ⟨z,⟨b,old⟩,unique⟩ := ih
    let good (w : ℕ) := w < 2^(n+1) ∧ ∀ j ≤ n+1, O j (A+β*w) = (S ∩ range j).card
    have shift (w j : ℕ) (h : j≤n) : O j (A+β*(w+2^n)) = O j (A+β*w) := by
      simpa only [mul_one] using count_shift A β w n j 1 h
    have only (w : ℕ) (hw : good w) : w=z ∨ w=z+2^n := by
      by_cases a : w<2^n
      · exact .inl (unique w ⟨a,fun j h => hw.2 j (by omega)⟩)
      have l := hw.1
      rw [pow_succ] at l
      have q : w-2^n=z := by
        apply unique
        refine ⟨by omega,fun j h => ?_⟩
        rw [←shift _ j h,Nat.sub_add_cancel (by omega)]
        exact hw.2 j (by omega)
      exact .inr (by omega)
    have test (w : ℕ) (hw : w=z ∨ w=z+2^n) :
        good w ↔ T^[n] (A+β*w)%2 = if n∈S then 1 else 0 := by
      have pre (j : ℕ) (h : j≤n) : O j (A+β*w)=(S ∩ range j).card := by
        rcases hw with rfl|rfl
        · exact old j h
        rw [shift _ _ h,old j h]
      have last : O (n+1) (A+β*w)=(S ∩ range (n+1)).card ↔
          T^[n] (A+β*w)%2 = if n∈S then 1 else 0 := by
        rw [shortcutOddCount_succ_last,pre n le_rfl,card_step,Nat.add_left_cancel_iff]
      refine ⟨fun h => last.mp (h.2 _ le_rfl),fun h => ⟨by rw [pow_succ];omega,?_⟩⟩
      intro j l
      rcases l.eq_or_lt with rfl|l
      · exact last.mpr h
      exact pre j (by omega)
    have flip : good (z+2^n) ↔ ¬good z := by
      rw [test _ (.inr rfl),test _ (.inl rfl),
        show A+β*(z+2^n)=A+β*z+2^n*β by ring,shortcutIterate_add_pow]
      have u := Nat.odd_iff.mp ((shortcutSlope_odd n (A+β*z)).mul hb)
      split <;> omega
    by_cases h : good z
    · refine ⟨z,h,fun w p => ?_⟩
      exact (only w p).resolve_right (fun e => flip.mp (e ▸ p) h)
    refine ⟨z+2^n,flip.mpr h,fun w p => ?_⟩
    exact (only w p).resolve_left (fun e => h (e ▸ p))

#print axioms realize
end CollatzConjecture.BalancedSource

namespace CollatzConjecture.BalancedSource
open Finset Function

def pad (S : Finset ℕ) (t a : ℕ) := S ∪ Ico t (t+a)

private theorem inc (S : Finset ℕ) (n : ℕ) :
    (S ∩ range (n+1)).card = (S ∩ range n).card + if n ∈ S then 1 else 0 := by
  rw [range_add_one]
  by_cases h : n∈S
  · rw [inter_insert_of_mem h,card_insert_of_notMem (by simp),ite_eq_left h]
  rw [inter_insert_of_notMem h,ite_eq_right h,Nat.add_zero]

theorem pad_head (S : Finset ℕ) {t j : ℕ} (a : ℕ) (hj : j ≤ t) :
    pad S t a ∩ range j = S ∩ range j := by
  ext i
  simp only [pad,mem_inter,mem_union,mem_range,mem_Ico]
  by_cases h : i ∈ S <;> simp [h]
  omega

theorem pad_extra {t k a : ℕ} {S : Finset ℕ} (hg : Good t k S)
    (l : ℕ) (hl : l ≤ a) : (pad S t a ∩ range (t+l)).card = k+l := by
  induction l with
  | zero => rw [Nat.add_zero,pad_head S a le_rfl,inter_eq_left.mpr hg.1,hg.2.1,Nat.add_zero]
  | succ l ih =>
    have h : t+l ∈ pad S t a :=
      mem_union.mpr (.inr (mem_Ico.mpr ⟨by omega,by omega⟩))
    rw [← Nat.add_assoc,inc,ite_eq_left h,ih (by omega),Nat.add_assoc]

theorem safe_tail {t k a D W : ℕ} {S : Finset ℕ} (hg : Good t k S)
    (hc : ∀ j ≤ t+a, shortcutOddCount j W = (pad S t a ∩ range j).card)
    (ha : 2^(a+D) ≤ 3^a) (i : ℕ) (hi : i ≤ t+a+D) : W ≤ shortcutStep^[i] W := by
  have gain : 2^i ≤ 3^shortcutOddCount i W := by
    by_cases h : i ≤ t
    · rw [hc i (by omega),pad_head S a h]
      exact hg.2.2 i h
    have ht : 2^t ≤ 3^k := by
      have hh := hg.2.2 t le_rfl
      rwa [inter_eq_left.mpr hg.1,hg.2.1] at hh
    by_cases h' : i ≤ t+a
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h)
      rw [hc _ h',pad_extra hg l (by omega),pow_add,pow_add]
      exact Nat.mul_le_mul ht (Nat.pow_le_pow_left (by decide) _)
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h')
      rw [shortcutOddCount_iterate_add,hc _ le_rfl,pad_extra hg a le_rfl]
      calc
        _ ≤ 2^(t+(a+D)) := Nat.pow_le_pow_right (by decide) (by omega)
        _ ≤ 3^(k+a) := by rw [pow_add, pow_add (3:ℕ)]; exact Nat.mul_le_mul ht ha
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  have hh := shortcutSlope_mul_le_shortcutIterate i W
  rw [shortcutSlope_eq_three_pow] at hh
  exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right W gain).trans hh) (by positivity)

theorem choose_survivors {t k a D : ℕ} (ht : 0<t) (h : 2^t ≤ 3^k)
    (ha : 2^(a+D) ≤ 3^a) (A β : ℕ) (hb : Odd β) :
    ∃ Z : Finset ℕ, t.choose k ≤ t * Z.card ∧
      ∀ z ∈ Z, z < 2^(t+a) ∧ ∀ i ≤ t+a+D, A+β*z ≤ shortcutStep^[i] (A+β*z) := by
  classical
  obtain ⟨G,hG,cG⟩ := good_count ht h
  choose f hf using fun S => (realize A β (t+a) hb (pad S t a)).exists
  have inj : Set.InjOn f ↑G := by
    intro S hs R hr eq
    have prefEq (j : ℕ) (hj : j ≤ t) :
        (S ∩ range j).card = (R ∩ range j).card := by
      rw [← pad_head S a hj,← pad_head R a hj,← (hf S).2 j (by omega),eq,(hf R).2 j (by omega)]
    ext j
    by_cases hj : j < t
    · have hj' := prefEq (j+1) hj
      rw [inc,inc,prefEq j hj.le] at hj'
      by_cases u : j ∈ S <;> by_cases v : j ∈ R <;> simp [u,v] at hj' ⊢
    · have ns : j ∉ S := fun hjs => hj (mem_range.mp ((hG S hs).1 hjs))
      have nr : j ∉ R := fun hjr => hj (mem_range.mp ((hG R hr).1 hjr))
      simp [ns,nr]
  refine ⟨G.image f, by rwa [card_image_of_injOn inj], ?_⟩
  intro z hz
  obtain ⟨S,hS,rfl⟩ := mem_image.mp hz
  exact ⟨(hf S).1,safe_tail (hG S hS) (hf S).2 ha⟩

/-- The fixed prefix ends at W. The horizon of n is counted from its
own start, including the final permitted date. -/
def PrefixSafe (n W L : ℕ) : Prop :=
  ∃ r, shortcutStep^[r] n = W ∧ (∀ i ≤ r, n ≤ shortcutStep^[i] n) ∧
    Nat.size n ≤ r+L

theorem PrefixSafe.full {n W L : ℕ} (pre : PrefixSafe n W L)
    (tail : ∀ i ≤ L, W ≤ shortcutStep^[i] W) :
    ∀ i ≤ Nat.size n, n ≤ shortcutStep^[i] n := by
  obtain ⟨r,eq,ok,le⟩ := pre
  intro i hi
  by_cases h : i ≤ r
  · exact ok _ h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge h)
  have left := ok r le_rfl
  rw [eq] at left
  rw [Nat.add_comm,iterate_add_apply,eq]
  exact left.trans (tail j (by omega))

theorem source_label {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
    {B W L : ℕ} (pb : 0<B) (pre : PrefixSafe (4*B-1) W L) : P (9*B-1) ↔ P W := by
  obtain ⟨r,eq,_⟩ := pre
  have e : shortcutStep^[2] (4*B-1) = 9*B-1 := by
    change shortcutStep (shortcutStep (4*B-1)) = _
    rw [shortcutStep_of_mod_two_eq_one (n := 4*B-1) (by omega),
        shortcutStep_of_mod_two_eq_one (by omega)]
    omega
  rw [← e,← invariantLabel_iterate hp,← eq,← invariantLabel_iterate hp]

#print axioms choose_survivors
end CollatzConjecture.BalancedSource

namespace CollatzConjecture.BalancedSource
open Function Finset TriplingOneFamilySparseRequests TriplingMersenneSupport
open OneFamilyChainEndToEnd

private theorem survives {n f x : ℕ}
    (h : ∀ i ≤ f, n ≤ shortcutStep^[i] x) : drops n f x = false := by
  induction f generalizing x with
  | zero =>
    have hx : n ≤ x := h 0 le_rfl
    simp [drops,not_lt.mpr hx]
  | succ f ih =>
    have hx : n ≤ x := h 0 (Nat.zero_le _)
    have old : drops n f (shortcutStep x) = false := by
      apply ih
      intro i hi
      rw [← iterate_succ_apply]
      exact h (i+1) (Nat.succ_le_succ hi)
    simp [drops,not_lt.mpr hx,old]

/-- One visit to the actual interval at the original buyer's price. -/
def Cash (B n : ℕ) : Prop :=
  ∃ j : ℕ, 0 < shortcutStep^[j] n ∧ 196609 * shortcutStep^[j] n ≤ B

/-- Both times of arrival at W are existential, and the two size
horizons are evaluated at their own sources. -/
structure Relay (B c W L : ℕ) : Prop where
  buyer : B % 144 = 10
  helper : c % 144 = 10
  base : 154 ≤ c
  strict : c < B
  heavy : B < 2 * c
  left : PrefixSafe (4*B-1) W L
  right : PrefixSafe (4*c-1) W L
  cashB : Cash B B
  cashC : Cash B c

def Paid (B c : ℕ) : Prop :=
  S B ∧ S c ∧ V B = B ∧ V c = c ∧ V c < V B ∧ B < 9*196609*c ∧
  ∀ P : ℕ → Prop, (∀ n, P n ↔ P (shortcutStep n)) →
    TriplingAgreementBelowWith V P B → Q P B

/-- The common state already joins the upper arms since T²(4c−1)=9c−1.
Both lower cash claims use the *same* Below at B. -/
theorem Relay.pay {B c W L : ℕ} (d : Relay B c W L)
    (tail : ∀ i ≤ L, W ≤ shortcutStep^[i] W) : Paid B c := by
  have base := d.base
  have strict := d.strict
  have heavy := d.heavy
  have sb := sparse_of_row_zero B d.buyer (by omega) (survives (d.left.full tail))
  have sc := sparse_of_row_zero c d.helper base (survives (d.right.full tail))
  have vb : V B = B := rank_at_sparse sb
  have vc : V c = c := rank_at_sparse sc
  refine ⟨sb,sc,vb,vc,by omega,by omega,?_⟩
  intro P hp below
  have lower (n : ℕ) (hn : Cash B n) : P n ↔ P 1 := by
    obtain ⟨j,hj,cost⟩ := hn
    rw [invariantLabel_iterate hp j n]
    exact TriplingOneFamilySparseRequests.interval
      OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds hp below hj (by change _ ≤ V B; rwa [vb])
  have cm : c % 9 = 1 := by have := d.helper; omega
  have qc : Q P c := below c (by omega) cm (by omega)
  exact (lower _ d.cashB).trans (((lower _ d.cashC).symm).trans
    (qc.trans ((source_label hp (by omega : 0 < c) d.right).trans
      (source_label hp (by omega : 0 < B) d.left).symm)))

/-- Count actual survivors. Only the physical prefixes up to the common
state, the affine form there, and the price and lower visits are inputs.
Neither sparse membership, upper-arm meetings nor Q are assumed. -/
theorem paid_count {t k a D A β : ℕ} {B c : ℕ → ℕ}
    (ht : 0<t) (h : 2^t ≤ 3^k) (ha : 2^(a+D) ≤ 3^a) (hb : Odd β)
    (actual : ∀ z < 2^(t+a), Relay (B z) (c z) (A+β*z) (t+a+D)) :
    ∃ Z : Finset ℕ, t.choose k ≤ t * Z.card ∧
      ∀ z ∈ Z, z < 2^(t+a) ∧ Paid (B z) (c z) := by
  obtain ⟨Z,count,live⟩ := choose_survivors ht h ha A β hb
  refine ⟨Z,count,?_⟩
  intro z hz
  obtain ⟨small,tail⟩ := live z hz
  exact ⟨small,(actual z small).pay tail⟩

#print axioms paid_count
end CollatzConjecture.BalancedSource
