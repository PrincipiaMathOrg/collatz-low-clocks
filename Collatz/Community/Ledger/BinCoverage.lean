import Mathlib

/-!
# Triangular overlaps on the units modulo a power of three

Reflection exchanges the two ends of the interval. Only units below
the overlap width contribute at the first end. Reflect those units
again within that width to obtain their total weight.
-/

namespace CollatzConjecture.BinCollision
open Finset

def Units (s : ℕ) : Finset ℕ := (range (3^s)).filter fun t => ¬ 3 ∣ t

variable {q s t : ℕ}

theorem mem : t ∈ Units s ↔ t < 3^s ∧ ¬ 3 ∣ t := by
  simp only [Units, mem_filter, mem_range]

theorem card_succ (s : ℕ) : (Units (s+1)).card = 2*3^s := by
  have multiples : ((range (3^(s+1))).filter fun t => 3 ∣ t) =
      (range (3^s)).image (fun i => 3*i) := by
    ext t
    simp only [mem_filter, mem_range, mem_image, pow_succ]
    constructor
    · rintro ⟨lt,i,rfl⟩
      exact ⟨i,by omega,rfl⟩
    · rintro ⟨i,lt,rfl⟩
      exact ⟨by omega,dvd_mul_right _ _⟩
  have inj : Function.Injective (fun i : ℕ => 3*i) := fun _ _ h =>
    Nat.mul_left_cancel (by decide) h
  have h := card_filter_add_card_filter_not (s := range (3^(s+1))) (fun t => 3 ∣ t)
  rw [multiples, card_image_of_injective _ inj, card_range, card_range] at h
  change 3^s + (Units (s+1)).card = 3^(s+1) at h
  rw [pow_succ] at h
  omega

theorem scale (lt : q < s) : (Units (s-q)).card * 3^q = (Units s).card := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show s-q ≠ 0 by omega)
  rw [hj, card_succ, mul_assoc, ← pow_add, show s = j+q+1 by omega, card_succ]

theorem reflect (hs : 0 < s) (ht : t ∈ Units s) : 3^s-t ∈ Units s := by
  obtain ⟨lt,nd⟩ := mem.mp ht
  have div : 3 ∣ 3^s := dvd_pow_self _ hs.ne'
  exact mem.mpr ⟨by omega, fun h => nd ((Nat.dvd_sub_iff_right lt.le div).mp h)⟩

theorem reflected (hs : 0 < s) (f : ℕ → ℕ) :
    ∑ t ∈ Units s, f (3^s-t) = ∑ t ∈ Units s, f t := by
  have bij : ∀ t ∈ Units s, 3^s-(3^s-t) = t :=
    fun _ ht => Nat.sub_sub_self (mem.mp ht).1.le
  exact sum_nbij' (fun t => 3^s-t) (fun t => 3^s-t)
    (fun _ => reflect hs) (fun _ => reflect hs) bij bij (fun _ _ => rfl)

private theorem truncate (le : q ≤ s) :
    ∑ t ∈ Units s, (3^q-t) = ∑ t ∈ Units q, (3^q-t) := by
  symm
  apply sum_subset
  · intro t ht
    obtain ⟨lt,nd⟩ := mem.mp ht
    exact mem.mpr ⟨lt.trans_le (Nat.pow_le_pow_right (by decide) le),nd⟩
  · intro t ht hn
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h => hn (mem.mpr ⟨h,(mem.mp ht).2⟩))

/-- Exact overlap for a width strictly larger than one. -/
theorem overlap (lt : q < s) :
    (∑ t ∈ Units s, ((3^(s-q)-t) + (3^(s-q)-(3^s-t)))) * 3^q =
      (Units s).card * 3^(s-q) := by
  have hp : 0 < s-q := by omega
  rw [sum_add_distrib, reflected (by omega : 0 < s) (fun t => 3^(s-q)-t),
    truncate (Nat.sub_le s q)]
  have half : (∑ t ∈ Units (s-q), (3^(s-q)-t)) = ∑ t ∈ Units (s-q), t :=
    reflected hp id
  nth_rw 2 [half]
  rw [← sum_add_distrib]
  have full : (∑ t ∈ Units (s-q), (3^(s-q)-t+t)) = (Units (s-q)).card * 3^(s-q) := by
    calc
      _ = ∑ _ ∈ Units (s-q), 3^(s-q) :=
        sum_congr rfl fun _ ht => Nat.sub_add_cancel (mem.mp ht).1.le
      _ = _ := by rw [sum_const, smul_eq_mul]
  rw [full, mul_right_comm, scale lt]

/-- When the bin count reaches the modulus, neither side can overlap. -/
theorem separated (le : s ≤ q) (ht : t ∈ Units s) :
    3^s ≤ 3^q*t ∧ 3^s ≤ 3^q*(3^s-t) := by
  obtain ⟨lt,nd⟩ := mem.mp ht
  have h := Nat.pow_le_pow_right (by decide : 0 < 3) le
  exact ⟨h.trans (Nat.le_mul_of_pos_right _ (by omega)),
    h.trans (Nat.le_mul_of_pos_right _ (by omega))⟩

#print axioms overlap
#print axioms separated
end CollatzConjecture.BinCollision

/-!
# Overlap for two points on a cyclic interval partitioned into equal bins

The admissible remainders form two disjoint intervals. One corresponds
to staying in the same bin without wrapping and the other to wrapping.
-/

namespace CollatzConjecture.BinOverlap
open Finset

variable {W Q n t i : ℕ}

theorem hit_iff (hw : 0 < W) (hn : n = Q*W) (hi : i < n) (ht : t < n) :
    i/W = ((i+t)%n)/W ↔ i%W+t < W ∨ n ≤ i%W+t := by
  have hq : i/W < Q := (Nat.div_lt_iff_lt_mul hw).mpr (hi.trans_eq hn)
  have top : (i/W+1)*W ≤ n := (Nat.mul_le_mul_right W hq).trans_eq hn.symm
  rw [Nat.succ_mul] at top
  have split := Nat.div_add_mod i W
  rw [Nat.mul_comm] at split
  have rem := Nat.mod_lt i hw
  have bin (x : ℕ) : i/W = x/W ↔ i/W*W ≤ x ∧ x < i/W*W+W := by
    rw [← Nat.succ_mul]
    constructor
    · intro eq
      rw [eq]
      exact ⟨Nat.div_mul_le_self _ _, (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)⟩
    · exact fun h => (Nat.div_eq_of_lt_le h.1 h.2).symm
  rw [bin]
  by_cases h : i+t < n
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega : i+t ≥ n), Nat.mod_eq_of_lt (by omega : i+t-n < n)]
    omega

private theorem remainders (le : W ≤ n) (t : ℕ) :
    ((range W).filter fun r => r+t < W ∨ n ≤ r+t).card = (W-t)+(W-(n-t)) := by
  have eq : ((range W).filter fun r => r+t < W ∨ n ≤ r+t) =
      range (W-t) ∪ Ico (n-t) W := by
    ext r
    simp only [mem_filter, mem_range, mem_union, mem_Ico]
    omega
  have disj : Disjoint (range (W-t)) (Ico (n-t) W) := by
    rw [disjoint_left]
    intro r hr ht
    rw [mem_range] at hr
    rw [mem_Ico] at ht
    omega
  rw [eq, card_union_of_disjoint disj, card_range, Nat.card_Ico]

/-- Each eligible remainder occurs once in each bin. -/
theorem count (hw : 0 < W) (hq : 2 ≤ Q) (hn : n = Q*W) (ht : t < n) :
    ((range n).filter fun i => i/W = ((i+t)%n)/W).card = Q*((W-t)+(W-(n-t))) := by
  let R := (range W).filter fun r => r+t < W ∨ n ≤ r+t
  have small : W ≤ n := by
    rw [hn]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have repr (k r : ℕ) (hr : r < W) :
      (k*W+r)/W = k ∧ (k*W+r)%W = r := by
    constructor
    · exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
    · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  calc
    _ = ((range Q) ×ˢ R).card := by
      refine card_nbij' (fun i => (i/W,i%W)) (fun z => z.1*W+z.2) ?_ ?_ ?_ ?_
      · intro i hi
        obtain ⟨hi,eq⟩ := mem_filter.mp hi
        have lt := mem_range.mp hi
        exact mem_product.mpr ⟨mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr (lt.trans_eq hn)),
          mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i hw), (hit_iff hw hn lt ht).mp eq⟩⟩
      · rintro ⟨k,r⟩ hz
        obtain ⟨hk,hr⟩ := mem_product.mp hz
        obtain ⟨hr,ok⟩ := mem_filter.mp hr
        have lt : k*W+r < n := by
          have upper : (k+1)*W ≤ n :=
            (Nat.mul_le_mul_right W (mem_range.mp hk)).trans_eq hn.symm
          rw [Nat.succ_mul] at upper
          have : r < W := mem_range.mp hr
          omega
        refine mem_filter.mpr ⟨mem_range.mpr lt, (hit_iff hw hn lt ht).mpr ?_⟩
        rw [(repr k r (mem_range.mp hr)).2]
        exact ok
      · intro i _
        exact (congrArg (· + i%W) (Nat.mul_comm (i/W) W)).trans (Nat.div_add_mod i W)
      · rintro ⟨k,r⟩ hz
        have hr : r < W := mem_range.mp (mem_filter.mp (mem_product.mp hz).2).1
        exact Prod.ext (repr k r hr).1 (repr k r hr).2
    _ = _ := by rw [card_product, card_range, show R.card = _ from remainders small t]

/-- Translation permutes the residues modulo n. -/
theorem shift (hn : 0 < n) (u : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((range n).filter fun i => P ((i+u)%n)).card = ((range n).filter P).card := by
  refine card_bij (fun i _ => (i+u)%n) ?_ ?_ ?_
  · intro i hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hn), (mem_filter.mp hi).2⟩
  · intro i hi j hj eq
    have h : i % n = j % n := Nat.ModEq.add_right_cancel' u eq
    rwa [Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1)] at h
  · intro j hj
    obtain ⟨hj,p⟩ := mem_filter.mp hj
    have pre : (((j+(n-u%n))%n)+u)%n = j := by
      rw [Nat.mod_add_mod, ← Nat.add_mod_mod _ u n, Nat.add_assoc,
        Nat.sub_add_cancel (Nat.mod_lt _ hn).le, Nat.add_mod_right,
        Nat.mod_eq_of_lt (mem_range.mp hj)]
    exact ⟨_,mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hn),by rw [pre]; exact p⟩,pre⟩

theorem translated (hw : 0 < W) (hq : 2 ≤ Q) (hn : n = Q*W) (ht : t < n) (u : ℕ) :
    ((range n).filter fun i => ((i+u)%n)/W = ((i+u+t)%n)/W).card =
      Q*((W-t)+(W-(n-t))) := by
  have h := shift (by omega : 0 < n) u (fun i => i/W = ((i+t)%n)/W)
  simp only [Nat.mod_add_mod] at h
  exact h.trans (count hw hq hn ht)

#print axioms count
#print axioms translated
end CollatzConjecture.BinOverlap

/-!
# A pair of marks with a primitive difference

An origin ranges over all residues modulo 3^L. The two marks differ
by 3^(L-s) times a unit modulo 3^s. A translation may be chosen
independently for every unit.
-/

namespace CollatzConjecture.BinPair
open Finset

def hits (L q s b u : ℕ) : ℕ :=
  ((range (3^L)).filter fun i =>
    ((i+u)%3^L)/3^(L-q) = ((i+u+3^(L-s)*b)%3^L)/3^(L-q)).card

variable {L q s b : ℕ}

private theorem interval (ls : s ≤ L) (ql : q ≤ L) (hq : 1 ≤ q)
    (hb : b ∈ BinCollision.Units s) (u : ℕ) :
    hits L q s b u = 3^q * ((3^(L-q)-3^(L-s)*b) +
      (3^(L-q)-3^(L-s)*(3^s-b))) := by
  have n : 3^L = 3^(L-s)*3^s := by rw [← pow_add, Nat.sub_add_cancel ls]
  have ht : 3^(L-s)*b < 3^L :=
    (Nat.mul_lt_mul_of_pos_left (BinCollision.mem.mp hb).1 (by positivity)).trans_eq n.symm
  have two : 2 ≤ 3^q :=
    (by decide : 2 ≤ 3^1).trans (Nat.pow_le_pow_right (by decide) hq)
  have bins : 3^L = 3^q*3^(L-q) := by rw [← pow_add, Nat.add_sub_of_le ql]
  rw [Nat.mul_sub, ← n]
  exact BinOverlap.translated (by positivity) two bins ht u

/-- The contribution of one unit is a scaled triangular overlap. -/
theorem by_unit (ls : s ≤ L) (qs : q < s) (hq : 1 ≤ q)
    (hb : b ∈ BinCollision.Units s) (u : ℕ) :
    hits L q s b u = 3^(L-s) * (((3^(s-q)-b)+(3^(s-q)-(3^s-b))) * 3^q) := by
  have width : 3^(L-q) = 3^(L-s)*3^(s-q) := by
    rw [← pow_add, show L-s+(s-q) = L-q by omega]
  rw [interval ls (by omega) hq hb, width, ← Nat.mul_sub, ← Nat.mul_sub,
    ← Nat.mul_add, mul_comm (3^q), mul_assoc]

theorem count (ls : s ≤ L) (qs : q < s) (hq : 1 ≤ q) (u : ℕ → ℕ) :
    (∑ b ∈ BinCollision.Units s, hits L q s b (u b)) =
      (BinCollision.Units s).card * 3^(L-q) := by
  calc
    _ = ∑ b ∈ BinCollision.Units s,
        3^(L-s) * (((3^(s-q)-b)+(3^(s-q)-(3^s-b))) * 3^q) :=
      sum_congr rfl fun b hb => by_unit ls qs hq hb (u b)
    _ = _ := by
      rw [← Finset.mul_sum, ← Finset.sum_mul, BinCollision.overlap qs,
        mul_left_comm, ← pow_add, show L-s+(s-q) = L-q by omega]

theorem exact_count (ls : s ≤ L) (qs : q < s) (hq : 1 ≤ q) (u : ℕ → ℕ) :
    3^q * (∑ b ∈ BinCollision.Units s, hits L q s b (u b)) =
      (BinCollision.Units s).card * 3^L := by
  rw [count ls qs hq, mul_left_comm, ← pow_add, Nat.add_sub_of_le (qs.le.trans ls)]

/-- At finer resolution even the smallest primitive separation is at
least one whole bin. This includes q greater than the ambient depth L. -/
theorem separated (ls : s ≤ L) (sq : s ≤ q)
    (hb : b ∈ BinCollision.Units s) (u : ℕ) : hits L q s b u = 0 := by
  obtain ⟨lt,nd⟩ := BinCollision.mem.mp hb
  have hs : 1 ≤ s := by
    by_contra! h
    rw [show s = 0 by omega, pow_zero] at lt
    omega
  have width : 3^(L-q) ≤ 3^(L-s) := Nat.pow_le_pow_right (by decide) (by omega)
  have hq : 1 ≤ min q L := by omega
  have eq : hits L q s b u = hits L (min q L) s b u := by
    unfold hits
    rw [show L-min q L = L-q by omega]
  rw [eq, interval ls (min_le_right _ _) hq hb, show L-min q L = L-q by omega,
    Nat.sub_eq_zero_of_le (width.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < b))),
    Nat.sub_eq_zero_of_le (width.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < 3^s-b))),
    add_zero, mul_zero]

/-- In either regime the collision probability is at most one in 3^q. -/
theorem bound (ls : s ≤ L) (hq : 1 ≤ q) (u : ℕ → ℕ) :
    3^q * (∑ b ∈ BinCollision.Units s, hits L q s b (u b)) ≤
      (BinCollision.Units s).card * 3^L := by
  rcases lt_or_ge q s with qs | sq
  · exact (exact_count ls qs hq u).le
  · rw [sum_eq_zero (fun b hb => separated ls sq hb (u b)), mul_zero]
    exact Nat.zero_le _

#print axioms count
#print axioms exact_count
#print axioms separated
#print axioms bound
end CollatzConjecture.BinPair

/-!
# Intersections of two translates of a finite set

Keep the first shift fixed and sum over the second. For each eligible
point, translating and negating the second shift permutes the group.
-/

namespace CollatzConjecture.BinIntersection
open Finset

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The weighted identity also holds for two different functions. -/
theorem pair_sum {R : Type*} [Semiring R] (f g : G → R) (l : G) :
    (∑ h : G, ∑ x : G, f (x-l) * g (x-h)) = (∑ x, f x) * ∑ y, g y := by
  have inner (x : G) : (∑ h : G, g (x-h)) = ∑ y, g y :=
    (Equiv.subLeft x).sum_comp g
  have outer : (∑ x : G, f (x-l)) = ∑ y, f y := (Equiv.subRight l).sum_comp f
  rw [sum_comm]
  simp_rw [← mul_sum, inner]
  rw [← sum_mul, outer]

theorem weighted (f : G → ℝ) (l : G) :
    (∑ h : G, ∑ x : G, f (x-l) * f (x-h)) = (∑ x, f x)^2 := by
  rw [pair_sum, sq]

theorem weighted_perm (f : G → ℝ) (l : G) (σ : Equiv.Perm G) :
    (∑ h : G, ∑ x : G, f (x-l) * f (x-σ h)) = (∑ x, f x)^2 :=
  (Equiv.sum_comp σ (fun h => ∑ x : G, f (x-l) * f (x-h))).trans (weighted f l)

variable [DecidableEq G]

def missed (B : Finset G) (l h : G) : Finset G :=
  univ.filter (fun x => x-l ∈ B ∧ x-h ∈ B)

@[simp] theorem mem_missed {B : Finset G} {l h x : G} :
    x ∈ missed B l h ↔ x-l ∈ B ∧ x-h ∈ B := by
  simp [missed]

theorem total (B : Finset G) (l : G) :
    (∑ h : G, (missed B l h).card) = B.card^2 := by
  let f : G → ℕ := fun x => if x ∈ B then 1 else 0
  have one : (∑ x, f x) = B.card := by
    unfold f
    rw [← sum_filter]
    simp
  have each (h : G) : (missed B l h).card = ∑ x : G, f (x-l) * f (x-h) := by
    rw [missed, card_eq_sum_ones, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : x-l ∈ B <;> simp [f, hx]
  simp_rw [each]
  rw [pair_sum, one, sq]

theorem total_perm (B : Finset G) (l : G) (σ : Equiv.Perm G) :
    (∑ h : G, (missed B l (σ h)).card) = B.card^2 :=
  (Equiv.sum_comp σ (fun h => (missed B l h).card)).trans (total B l)

/-- An upper bound on each shift weight suffices even for signed weights. -/
theorem weighted_perm_le (B : Finset G) (l : G) (σ : Equiv.Perm G)
    (f : G → ℝ) {K : ℝ} (hf : ∀ h, f h ≤ K) :
    (∑ h : G, f h * (missed B l (σ h)).card) ≤ K * (B.card:ℝ)^2 := by
  calc
    _ ≤ ∑ h : G, K * (missed B l (σ h)).card :=
      sum_le_sum fun h _ => mul_le_mul_of_nonneg_right (hf h) (Nat.cast_nonneg _)
    _ = _ := by rw [← mul_sum, ← Nat.cast_sum, total_perm, Nat.cast_pow]

theorem weighted_le (B : Finset G) (l : G) (f : G → ℝ) {K : ℝ} (hf : ∀ h, f h ≤ K) :
    (∑ h : G, f h * (missed B l h).card) ≤ K * (B.card:ℝ)^2 :=
  weighted_perm_le B l (Equiv.refl _) f hf

#print axioms total
#print axioms total_perm
#print axioms weighted
#print axioms weighted_perm
#print axioms weighted_le

end CollatzConjecture.BinIntersection

namespace CollatzConjecture.BinRoots

/-- Jensen's inequality for a uniform average, with the exponent halved
to turn the bound on the mean from a square into a first power. -/
theorem step {ι : Type*} [Fintype ι] [Nonempty ι] {a x : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hx : 0 ≤ x)
    (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i)
    (avg : (∑ i, f i) ≤ Fintype.card ι * x^2) :
    (∑ i, (f i)^(a/2)) ≤ Fintype.card ι * x^a := by
  have card : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
  have mass : (∑ _ : ι, (Fintype.card ι : ℝ)⁻¹) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ card.ne']
  have hp : 0 ≤ a/2 := by positivity
  have jensen := (Real.concaveOn_rpow hp (by linarith)).le_map_sum
    (p := f) (t := Finset.univ) (w := fun _ : ι => (Fintype.card ι : ℝ)⁻¹)
    (fun _ _ => (inv_pos.mpr card).le) mass (fun i _ => hf i)
  simp only [smul_eq_mul, ← Finset.mul_sum] at jensen
  have pow : (x^2)^(a/2) = x^a := by
    rw [← Real.rpow_natCast_mul hx, show (↑(2:ℕ) : ℝ) * (a/2) = a by push_cast; ring]
  apply (inv_mul_le_iff₀ card).mp
  refine jensen.trans ?_
  rw [← pow]
  exact Real.rpow_le_rpow (mul_nonneg (inv_pos.mpr card).le
    (Finset.sum_nonneg (fun i _ => hf i))) ((inv_mul_le_iff₀ card).mpr avg) hp

#print axioms step
end CollatzConjecture.BinRoots

/-!
# One stage of the moment estimate

At each fixed history and auxiliary choice, the second shift permutes
the whole group. Thus the mean missed fraction is the square of the old
fraction. Jensen's inequality then halves the exponent.
-/
namespace CollatzConjecture.BinStep
open Finset

noncomputable def moment {Ω G : Type*} [Fintype Ω] [Fintype G]
    (B : Ω → Finset G) (a : ℝ) : ℝ :=
  (∑ i, ((B i).card / (Fintype.card G : ℝ))^a) / Fintype.card Ω

variable {Ω G D : Type*} [Fintype Ω] [Fintype G] [Fintype D]
  [AddCommGroup G] [DecidableEq G]

def nextBad (B : Ω → Finset G) (low : Ω → D → G) (high : Ω → D → Equiv.Perm G)
    (x : Ω × D × G) : Finset G :=
  BinIntersection.missed (B x.1) (low x.1 x.2.1) (high x.1 x.2.1 x.2.2)

private theorem fixed (B : Finset G) (l : G) (σ : Equiv.Perm G)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    (∑ h, ((BinIntersection.missed B l (σ h)).card / (Fintype.card G : ℝ))^(a/2)) ≤
      Fintype.card G * (B.card / (Fintype.card G : ℝ))^a := by
  have pos : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  refine BinRoots.step ha ha1 (by positivity)
    (fun h => (BinIntersection.missed B l (σ h)).card / (Fintype.card G : ℝ))
    (fun _ => by positivity) ?_
  rw [← Finset.sum_div, ← Nat.cast_sum, BinIntersection.total_perm, Nat.cast_pow]
  apply le_of_eq
  field_simp

theorem step [Nonempty Ω] [Nonempty D] (B : Ω → Finset G)
    (low : Ω → D → G) (high : Ω → D → Equiv.Perm G)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    moment (nextBad B low high) (a/2) ≤ moment B a := by
  have bound :
      (∑ i, ∑ d, ∑ h, ((nextBad B low high (i,d,h)).card / (Fintype.card G : ℝ))^(a/2)) ≤
        ∑ i, ∑ _ : D, Fintype.card G * ((B i).card / (Fintype.card G : ℝ))^a :=
    sum_le_sum fun i _ => sum_le_sum fun d _ =>
      fixed (B i) (low i d) (high i d) ha ha1
  unfold moment
  simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
  refine (div_le_div_of_nonneg_right bound (by positivity)).trans ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  apply le_of_eq
  field_simp

#print axioms step
end CollatzConjecture.BinStep

/-!
# Bins receiving less than half the average load

Count ordered pairs in a common bin. A collision bound on distinct marks
controls the second moment, and the first moment is exact for each sample.
-/

namespace CollatzConjecture.BinVariance
open Finset

variable {Ω G T : Type*} [Fintype G] [Fintype T] [DecidableEq G]
  (loc : Ω → T → G)

def load (s : Ω) (b : G) : ℕ := (univ.filter fun i => loc s i = b).card

def bad (s : Ω) : Finset G :=
  univ.filter fun b => 2 * Fintype.card G * load loc s b < Fintype.card T

theorem first (s : Ω) : ∑ b, load loc s b = Fintype.card T := by
  rw [← card_univ]
  exact (card_eq_sum_card_fiberwise (f := loc s) (fun _ _ => mem_univ _)).symm

theorem pairs (s : Ω) :
    ∑ b, (load loc s b)^2 = ∑ i, load loc s (loc s i) := by
  rw [← sum_fiberwise univ (loc s) (fun i => load loc s (loc s i))]
  refine sum_congr rfl fun b _ => ?_
  calc
    _ = ∑ _i ∈ univ.filter (fun i => loc s i = b), load loc s b := by
      rw [sum_const, smul_eq_mul, sq]
      rfl
    _ = _ := sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]

theorem second [Fintype Ω]
    (coll : ∀ i j : T, i ≠ j →
      Fintype.card G * (univ.filter fun s => loc s i = loc s j).card ≤ Fintype.card Ω) :
    Fintype.card G * ∑ s, ∑ b, (load loc s b)^2 ≤
      Fintype.card T * (Fintype.card T * Fintype.card Ω + Fintype.card G * Fintype.card Ω) := by
  classical
  simp only [pairs]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine (sum_le_sum (g := fun _ => Fintype.card T * Fintype.card Ω +
      Fintype.card G * Fintype.card Ω) ?_).trans_eq (by simp)
  intro i _
  simp only [load, card_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine (sum_le_sum (g := fun j => Fintype.card Ω +
    if j = i then Fintype.card G * Fintype.card Ω else 0) ?_).trans_eq ?_
  · intro j _
    rw [← card_filter]
    by_cases eq : j = i
    · subst j
      simp
    · simpa [eq] using coll j i eq
  · simp [sum_add_distrib]

-- A deficient bin contributes at least n² to four times the squared
-- deviation of the scaled load g*l from n.
private theorem point (n g l : ℕ) :
    (if 2*g*l < n then 1 else 0) * n^2 + 8*n*g*l ≤ 4*g^2*l^2 + 4*n^2 := by
  split
  · rename_i h
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h.le
    ring_nf
    omega
  · zify
    linarith only [sq_nonneg ((g:ℤ)*l - n)]

private theorem row (s : Ω) :
    (bad loc s).card * (Fintype.card T)^2 +
      8 * Fintype.card T * Fintype.card G * Fintype.card T ≤
      4 * (Fintype.card G)^2 * ∑ b, (load loc s b)^2 +
      Fintype.card G * (4 * (Fintype.card T)^2) := by
  have h := sum_le_sum (s := univ) (fun b _ =>
    point (Fintype.card T) (Fintype.card G) (load loc s b))
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, ← card_filter, ← Finset.mul_sum,
    first, ← Finset.mul_sum, sum_const, smul_eq_mul, card_univ] at h
  exact h

/-- The total number of deficient bins over all samples. -/
theorem count [Fintype Ω] [Nonempty T]
    (coll : ∀ i j : T, i ≠ j →
      Fintype.card G * (univ.filter fun s => loc s i = loc s j).card ≤ Fintype.card Ω) :
    (∑ s, (bad loc s).card) * Fintype.card T ≤
      4 * (Fintype.card G)^2 * Fintype.card Ω := by
  have low := sum_le_sum (s := univ) (fun s _ => row loc s)
  rw [sum_add_distrib, sum_add_distrib, ← sum_mul, sum_const, sum_const,
    smul_eq_mul, smul_eq_mul, card_univ, ← Finset.mul_sum] at low
  have high := Nat.mul_le_mul_left (4 * Fintype.card G) (second loc coll)
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := T))
  linarith only [low,high]

#print axioms count
end CollatzConjecture.BinVariance

/-!
# The initial moment from the collision bound
-/
namespace CollatzConjecture.BinStart
open Finset

theorem start {Ω G T : Type*} [Fintype Ω] [Fintype G] [Fintype T]
    [Nonempty Ω] [Nonempty G] [Nonempty T] [DecidableEq G]
    (loc : Ω → T → G)
    (coll : ∀ i j : T, i ≠ j →
      Fintype.card G * (univ.filter fun s => loc s i = loc s j).card ≤ Fintype.card Ω) :
    BinStep.moment (BinVariance.bad loc) 1 ≤
      4*(Fintype.card G:ℝ)/Fintype.card T := by
  have h : (∑ s, ((BinVariance.bad loc s).card:ℝ)) * Fintype.card T ≤
      4*(Fintype.card G:ℝ)^2*Fintype.card Ω := by
    exact_mod_cast BinVariance.count loc coll
  have go : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have gg : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have gt : (0:ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  simp only [BinStep.moment,Real.rpow_one,← Finset.sum_div]
  field_simp
  linarith only [h]

/-- Rounding t displacements down on the bin grid introduces less than
t extra bins of upward error. Include the location inside the first bin. -/
theorem error {ι : Type*} [Fintype ι] (x : ℝ) (d : ι → ℝ) :
    let B := (⌊x⌋:ℝ) + ∑ i, (⌊d i⌋:ℝ)
    B ≤ x + ∑ i, d i ∧ x + ∑ i, d i < B + Fintype.card ι + 1 := by
  dsimp only
  refine ⟨add_le_add (Int.floor_le _) (sum_le_sum fun i _ => Int.floor_le _), ?_⟩
  have le : ∑ i, d i ≤ ∑ i, ((⌊d i⌋:ℝ)+1) :=
    sum_le_sum fun i _ => (Int.lt_floor_add_one _).le
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at le
  linarith only [le,Int.lt_floor_add_one x]

/-- Every open interval wider than t+2 bins contains a whole rounded
pattern and its allowed error. The integer index may be outside one
period, so this also applies across the circular seam. -/
theorem inside {ι : Type*} [Fintype ι] {lo hi : ℝ}
    (width : lo + Fintype.card ι + 2 < hi) (x : ℝ) (d : ι → ℝ) {Q : ℤ}
    (hit : ⌊x⌋ + ∑ i, ⌊d i⌋ ≡ ⌊lo⌋+1 [ZMOD Q]) :
    ∃ m : ℤ, lo < x + ∑ i, d i + (m:ℝ)*Q ∧ x + ∑ i, d i + (m:ℝ)*Q < hi := by
  obtain ⟨m,hm⟩ := Int.modEq_iff_dvd.mp hit
  have c := congrArg (fun n : ℤ => (n:ℝ)) hm
  push_cast at c
  obtain ⟨p,q⟩ := error x d
  refine ⟨m,?_,?_⟩
  · linarith only [p,c,Int.lt_floor_add_one lo]
  · linarith only [q,c,Int.floor_le lo,width]

#print axioms start
#print axioms inside
end CollatzConjecture.BinStart

/-!
# A pattern taking one entire starting bin to a target bin

Fix the sampled digits. At each stage the two rounded shifts are now
group elements. Trace a target back through one of the two translates
at every step. This chooses the same pattern for every mark in the bin.
-/
namespace CollatzConjecture.BinPattern
open BinIntersection Finset

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- False selects the lower displacement and true selects the higher one. -/
def shift (l h : G) (p : Bool) : G := if p then h else l

theorem one {B : Finset G} {l h y : G} (ok : y ∉ missed B l h) :
    ∃ x, x ∉ B ∧ ∃ p : Bool, x + shift l h p = y := by
  rw [mem_missed, not_and_or] at ok
  rcases ok with lo | hi
  · exact ⟨y-l, lo, false, sub_add_cancel _ _⟩
  · exact ⟨y-h, hi, true, sub_add_cancel _ _⟩

/-- The shifts are indexed in chronological order. -/
def propagate : (n : ℕ) → Finset G → (Fin n → G) → (Fin n → G) → Finset G
  | 0, B, _, _ => B
  | n+1, B, l, h =>
    propagate n (missed B (l 0) (h 0)) (fun i => l i.succ) (fun i => h i.succ)

theorem pattern {n : ℕ} {B : Finset G} {l h : Fin n → G} {y : G}
    (ok : y ∉ propagate n B l h) :
    ∃ x, x ∉ B ∧ ∃ p : Fin n → Bool, x + ∑ i, shift (l i) (h i) (p i) = y := by
  induction n generalizing B with
  | zero => exact ⟨y, ok, Fin.elim0, by simp⟩
  | succ n ih =>
    rw [propagate] at ok
    obtain ⟨z,hz,p,eq⟩ := ih ok
    obtain ⟨x,hx,b,rfl⟩ := one hz
    refine ⟨x,hx,Fin.cons b p,?_⟩
    rw [Fin.sum_univ_succ, ← add_assoc]
    simpa only [Fin.cons_zero, Fin.cons_succ] using eq

/-- The four separate choices for a fixed realization of four calls to
`BinStep.nextBad`. No choices depend on the mark inside the starting bin. -/
theorem four {B : Finset G} {l₀ h₀ l₁ h₁ l₂ h₂ l₃ h₃ y : G}
    (ok : y ∉ missed (missed (missed (missed B l₀ h₀) l₁ h₁) l₂ h₂) l₃ h₃) :
    ∃ x, x ∉ B ∧ ∃ p₀ p₁ p₂ p₃ : Bool,
      x + shift l₀ h₀ p₀ + shift l₁ h₁ p₁ + shift l₂ h₂ p₂ + shift l₃ h₃ p₃ = y := by
  obtain ⟨_,h₃',p₃,rfl⟩ := one ok
  obtain ⟨_,h₂',p₂,rfl⟩ := one h₃'
  obtain ⟨_,h₁',p₁,rfl⟩ := one h₂'
  obtain ⟨x,hx,p₀,rfl⟩ := one h₁'
  exact ⟨x,hx,p₀,p₁,p₂,p₃,rfl⟩

/-- The entire fiber at x becomes the fiber at y. The load bound is for
one fixed pattern, so marks from different patterns are never combined. -/
theorem load {T : Type*} [Fintype T] (loc : T → G) {n : ℕ} {B : Finset G}
    {l h : Fin n → G} {y : G}
    (good : ∀ x ∉ B, Fintype.card T ≤ 2*Fintype.card G*(univ.filter fun i => loc i = x).card)
    (ok : y ∉ propagate n B l h) :
    ∃ x, x ∉ B ∧ Fintype.card T ≤ 2*Fintype.card G*(univ.filter fun i => loc i = x).card ∧
      ∃ p : Fin n → Bool, x + ∑ i, shift (l i) (h i) (p i) = y ∧
        (univ.filter fun j => loc j + ∑ i, shift (l i) (h i) (p i) = y) =
          (univ.filter fun j => loc j = x) := by
  obtain ⟨x,hx,p,rfl⟩ := pattern ok
  exact ⟨x,hx,good x hx,p,rfl,by simp⟩

theorem four_load {T : Type*} [Fintype T] (loc : T → G) {B : Finset G}
    (l h : Fin 4 → G) {y : G}
    (good : ∀ x ∉ B, Fintype.card T ≤ 2*Fintype.card G*(univ.filter fun i => loc i = x).card)
    (ok : y ∉ missed (missed (missed (missed B (l 0) (h 0)) (l 1) (h 1))
              (l 2) (h 2)) (l 3) (h 3)) :
    ∃ x, x ∉ B ∧ Fintype.card T ≤ 2*Fintype.card G*(univ.filter fun i => loc i = x).card ∧
      ∃ p : Fin 4 → Bool, x + ∑ i, shift (l i) (h i) (p i) = y ∧
        (univ.filter fun j => loc j + ∑ i, shift (l i) (h i) (p i) = y) =
          (univ.filter fun j => loc j = x) :=
  load loc (l := l) (h := h) good ok

#print axioms pattern
#print axioms four
#print axioms four_load
end CollatzConjecture.BinPattern

namespace CollatzConjecture.BinSlot

/-- The index of the interval containing the scaled residue among 3^q
equal intervals. This definition also covers q greater than s. -/
def slot (s q k u : ℕ) : ℕ := (3^q * ((2^(s+k)*u) % 3^s)) / 3^s

theorem slot_lt (s q k u : ℕ) : slot s q k u < 3^q := by
  rw [slot, Nat.div_lt_iff_lt_mul (by positivity)]
  exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by positivity)) (by positivity)

/-- At depth d+q the index reads q ternary digits above the lowest d. -/
theorem digit (d q k u : ℕ) :
    slot (d+q) q k u = 2^(d+q+k)*u / 3^d % 3^q := by
  rw [slot, pow_add 3 d q, Nat.mul_comm (3^d) (3^q),
    Nat.mul_div_mul_left _ _ (by positivity), Nat.mod_mul_left_div_self]

theorem fresh (d q k u v : ℕ) :
    slot (d+q) q k (u+3^d*v) = (slot (d+q) q k u + 2^(d+q+k)*v) % 3^q := by
  rw [digit, digit, Nat.mul_add, Nat.mul_left_comm (2^(d+q+k)) (3^d) v,
    Nat.add_mul_div_left _ _ (by positivity), Nat.mod_add_mod]

theorem known (d q k u v : ℕ) :
    slot d q k (u+3^d*v) = slot d q k u := by
  rw [slot, slot, Nat.mul_add, Nat.mul_left_comm (2^(d+k)) (3^d) v,
    Nat.add_mul_mod_self_left]

/-- At fixed lower digits, each new slot occurs exactly once. -/
theorem bijective (d q k u : ℕ) :
    Function.Bijective (fun v : Fin (3^q) =>
      (⟨slot (d+q) q k (u+3^d*v.val), slot_lt _ _ _ _⟩ : Fin (3^q))) := by
  apply Finite.injective_iff_bijective.mp
  intro v w h
  have same : slot (d+q) q k (u+3^d*v.val) = slot (d+q) q k (u+3^d*w.val) :=
    congrArg Fin.val h
  rw [fresh, fresh] at same
  have scaled : 2^(d+q+k)*v.val ≡ 2^(d+q+k)*w.val [MOD 3^q] :=
    Nat.ModEq.add_left_cancel' (slot (d+q) q k u) same
  have rem : v.val % 3^q = w.val % 3^q := Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 3 2).pow_left q).pow_right (d+q+k)) scaled
  rw [Nat.mod_eq_of_lt v.isLt, Nat.mod_eq_of_lt w.isLt] at rem
  exact Fin.ext rem

#print axioms fresh
#print axioms known
#print axioms bijective
end CollatzConjecture.BinSlot

/-!
# Successive independent digits with shifts chosen from the history

Each stage appends an auxiliary digit and a group element. The shifts
may depend on the entire earlier history and the auxiliary digit.
-/
namespace CollatzConjecture.BinIterate
open BinStep Finset

/-- Probability that a uniformly chosen history still misses some bin. -/
noncomputable def badProbability {Ω G : Type*} [Fintype Ω] (B : Ω → Finset G) : ℝ :=
  ((univ.filter fun i => (B i).Nonempty).card : ℝ) / Fintype.card Ω

/-- A nonempty set has density at least the reciprocal of the group size. -/
theorem markov {Ω G : Type*} [Fintype Ω] [Fintype G] [Nonempty G]
    (B : Ω → Finset G) {a : ℝ} (ha : 0 ≤ a) :
    badProbability B ≤ (Fintype.card G : ℝ)^a * moment B a := by
  have pos : 0 < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [badProbability, moment, ← mul_div_assoc, natCast_card_filter, Finset.mul_sum]
  refine div_le_div_of_nonneg_right (sum_le_sum ?_) (by positivity)
  intro i _
  split
  · rename_i h
    have one : (1:ℝ) ≤ (B i).card := by exact_mod_cast card_pos.mpr h
    rw [← Real.mul_rpow pos.le (by positivity), mul_div_cancel₀ _ pos.ne']
    exact Real.one_le_rpow one ha
  · positivity

universe u

/-- Evolution from an initial set-valued function to the function on the
enlarged history space. Each push introduces a fresh pair of digits. -/
inductive Evolution (D : Type u) {Ω G : Type u} [Fintype Ω] [Fintype D] [Fintype G]
    [AddCommGroup G] [DecidableEq G] (B : Ω → Finset G) :
    ℕ → {S : Type u} → [Fintype S] → (S → Finset G) → Prop where
  | start : Evolution D B 0 B
  | push {t : ℕ} {S : Type u} [Fintype S] [Nonempty S] {C : S → Finset G}
      (prev : Evolution D B t C) (low : S → D → G) (high : S → D → Equiv.Perm G) :
      Evolution D B (t+1) (nextBad C low high)

variable {Ω D G S : Type u} [Fintype Ω] [Fintype D] [Fintype G] [Fintype S]
  [Nonempty D] [AddCommGroup G] [DecidableEq G]

theorem Evolution.moment_le {B : Ω → Finset G} {C : S → Finset G} {t : ℕ}
    (ev : Evolution D B t C) : moment C (1 / (2:ℝ)^t) ≤ moment B 1 := by
  induction ev with
  | start => simp
  | @push t S _ _ C prev low high ih =>
    have ha : 0 < 1 / (2:ℝ)^t := by positivity
    have ha1 : 1 / (2:ℝ)^t ≤ 1 :=
      div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
    rw [pow_succ, div_mul_eq_div_div]
    exact (BinStep.step C low high ha ha1).trans ih

theorem Evolution.bound {B : Ω → Finset G} {C : S → Finset G} {t : ℕ}
    (ev : Evolution D B t C) :
    badProbability C ≤ (Fintype.card G : ℝ)^(1 / (2:ℝ)^t) * moment B 1 :=
  (markov C (by positivity : 0 ≤ 1 / (2:ℝ)^t)).trans
    (mul_le_mul_of_nonneg_left ev.moment_le (by positivity))

/-- Four stages, with separate shift choices at every stage. -/
theorem four [Nonempty Ω] (B : Ω → Finset G)
    (low₀ : Ω → D → G) (high₀ : Ω → D → Equiv.Perm G)
    (low₁ : Ω × D × G → D → G) (high₁ : Ω × D × G → D → Equiv.Perm G)
    (low₂ : (Ω × D × G) × D × G → D → G)
    (high₂ : (Ω × D × G) × D × G → D → Equiv.Perm G)
    (low₃ : ((Ω × D × G) × D × G) × D × G → D → G)
    (high₃ : ((Ω × D × G) × D × G) × D × G → D → Equiv.Perm G) :
    badProbability (nextBad (nextBad (nextBad (nextBad B low₀ high₀)
      low₁ high₁) low₂ high₂) low₃ high₃) ≤
      (Fintype.card G : ℝ)^(1/16:ℝ) * moment B 1 := by
  have init : Evolution D B 0 B := .start
  have ev := (((init.push low₀ high₀).push low₁ high₁).push low₂ high₂).push low₃ high₃
  norm_num at ev
  simpa only [show (2:ℝ)^4 = 16 by norm_num] using ev.bound

#print axioms markov
#print axioms Evolution.bound
#print axioms four
end CollatzConjecture.BinIterate

/-!
# Exceptional probability after t binary shifts

In the initial sample a pair of different marks coincides in a bin
with probability at most 1 / |G|. Each stage reads one auxiliary
digit and one digit on the full group of bins.
-/

namespace CollatzConjecture.BinComplete
open Finset BinIterate
universe u

theorem estimate {Ω G D S T : Type u}
    [Fintype Ω] [Fintype G] [Fintype D] [Fintype S] [Fintype T]
    [Nonempty Ω] [Nonempty D] [Nonempty T] [AddCommGroup G] [DecidableEq G]
    (loc : Ω → T → G)
    (coll : ∀ i j : T, i ≠ j →
      Fintype.card G * (univ.filter fun s => loc s i = loc s j).card ≤ Fintype.card Ω)
    {t : ℕ} {C : S → Finset G}
    (ev : Evolution D (BinVariance.bad loc) t C) :
    badProbability C ≤ 4*(Fintype.card G : ℝ)^(1+1/(2:ℝ)^t)/Fintype.card T := by
  have pos : 0 < (Fintype.card G:ℝ) := by exact_mod_cast Fintype.card_pos
  refine ev.bound.trans ((mul_le_mul_of_nonneg_left (BinStart.start loc coll)
    (by positivity : 0 ≤ (Fintype.card G:ℝ)^(1/(2:ℝ)^t))).trans ?_)
  rw [Real.rpow_add pos, Real.rpow_one]
  exact le_of_eq (by ring)

/-- Any failing unit has every origin in the joint exceptional set. -/
theorem project {U V S G : Type*} [Fintype U] [Fintype V] [Fintype S] [Nonempty V]
    (e : U × V ≃ S) (C : S → Finset G) (bad : Finset U)
    (necessary : ∀ u ∈ bad, ∀ v, (C (e (u,v))).Nonempty) :
    (bad.card:ℝ)/Fintype.card U ≤ badProbability C := by
  classical
  have sub : (bad ×ˢ (univ : Finset V)).map e.toEmbedding ⊆
      univ.filter fun i => (C i).Nonempty := by
    intro i hi
    obtain ⟨⟨u,v⟩, huv, rfl⟩ := mem_map.mp hi
    exact mem_filter.mpr ⟨mem_univ _, necessary u (mem_product.mp huv).1 v⟩
  have card := card_le_card sub
  rw [card_map, card_product, card_univ] at card
  have rb : (bad.card:ℝ)*Fintype.card V ≤
      ((univ.filter fun i => (C i).Nonempty).card:ℝ) := by exact_mod_cast card
  unfold badProbability
  rw [← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul]
  have pos : 0 < (Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  exact (le_of_eq (mul_div_mul_right _ _ pos.ne').symm).trans
    (div_le_div_of_nonneg_right rb (by positivity))

#print axioms estimate
#print axioms project
end CollatzConjecture.BinComplete

/-!
# Successive ternary blocks of a unit

The lower L digits specify the old unit. The next trit determines the
first rounded shift. The following q trits permute the possible values
of the second shift, while all slots through depth L stay unchanged.
-/
namespace CollatzConjecture.BinDigits
open BinSlot

abbrev U (L : ℕ) := {u : Fin (3^L) // ¬ 3 ∣ u.val}
abbrev G (q : ℕ) := Fin (3^q)

variable {L : ℕ}

theorem nonempty (hL : 1 ≤ L) : Nonempty (U L) :=
  ⟨⟨⟨1, (by decide : 1 < 3^1).trans_le (Nat.pow_le_pow_right (by decide) hL)⟩,
    by change ¬ 3 ∣ (1:ℕ); decide⟩⟩

private theorem unit_mod (hL : 1 ≤ L) (v : ℕ) : ¬ 3 ∣ v % 3^L ↔ ¬ 3 ∣ v := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
    Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega : L ≠ 0))]

/-- Append a block at the most significant end. Inversion is ordinary
remainder and quotient, and the least trit is unchanged. -/
def block (hL : 1 ≤ L) (q : ℕ) : U L × G q ≃ U (L+q) where
  toFun x := ⟨⟨x.1.val.val + 3^L*x.2.val, by
    calc
      _ < 3^L + 3^L*x.2.val := Nat.add_lt_add_right x.1.val.isLt _
      _ = 3^L*(x.2.val+1) := by ring
      _ ≤ 3^L*3^q := Nat.mul_le_mul_left _ x.2.isLt
      _ = _ := (pow_add _ _ _).symm⟩, by
    apply (unit_mod hL _).mp
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt x.1.val.isLt]
    exact x.1.property⟩
  invFun y := (⟨⟨y.val.val % 3^L, Nat.mod_lt _ (by positivity)⟩,
    (unit_mod hL _).mpr y.property⟩, ⟨y.val.val / 3^L, by
      rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_add]
      exact y.val.isLt⟩)
  left_inv x := by
    refine Prod.ext (Subtype.ext (Fin.ext ?_)) (Fin.ext ?_)
    · exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_eq_of_lt x.1.val.isLt)
    · dsimp
      rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt x.1.val.isLt, zero_add]
  right_inv y := Subtype.ext (Fin.ext (Nat.mod_add_div _ _))

def extend (hL : 1 ≤ L) (q : ℕ) : U L × Fin 3 × G q ≃ U (L+1+q) :=
  (Equiv.prodAssoc _ _ _).symm.trans
    (((block hL 1).prodCongr (Equiv.refl (G q))).trans (block (by omega : 1 ≤ L+1) q))

theorem extend_val (hL : 1 ≤ L) {q : ℕ} (u : U L) (a : Fin 3) (b : G q) :
    (extend hL q (u,a,b)).val.val = u.val.val + 3^L*a.val + 3^(L+1)*b.val := rfl

theorem extend_mod (hL : 1 ≤ L) {q : ℕ} (u : U L) (a : Fin 3) (b : G q) :
    (extend hL q (u,a,b)).val.val ≡ u.val.val [MOD 3^L] := by
  rw [extend_val, pow_succ, mul_assoc, add_assoc, ← Nat.mul_add]
  exact Nat.add_mul_mod_self_left _ _ _

/-- Earlier slots can be evaluated using the final unit. -/
theorem previous (hL : 1 ≤ L) {q s : ℕ} (hs : s ≤ L) (k : ℕ)
    (u : U L) (a : Fin 3) (b : G q) :
    slot s q k (extend hL q (u,a,b)).val.val = slot s q k u.val.val := by
  have eq := ((extend_mod hL u a b).of_dvd (Nat.pow_dvd_pow 3 hs)).mul_left (2^(s+k))
  unfold slot
  rw [show 2^(s+k)*(extend hL q (u,a,b)).val.val % 3^s = 2^(s+k)*u.val.val % 3^s from eq]

def low (q k : ℕ) (u : U L) (a : Fin 3) : G q :=
  ⟨slot (L+1) q k (u.val.val + 3^L*a.val), slot_lt _ _ _ _⟩

noncomputable def high (q k : ℕ) (u : U L) (a : Fin 3) : Equiv.Perm (G q) :=
  Equiv.ofBijective _ (bijective (L+1) q k (u.val.val + 3^L*a.val))

theorem low_val (hL : 1 ≤ L) {q : ℕ} (k : ℕ) (u : U L) (a : Fin 3) (b : G q) :
    (low q k u a).val = slot (L+1) q k (extend hL q (u,a,b)).val.val :=
  (known (L+1) q k (u.val.val + 3^L*a.val) b.val).symm

theorem high_val (hL : 1 ≤ L) {q : ℕ} (k : ℕ) (u : U L) (a : Fin 3) (b : G q) :
    (high q k u a b).val = slot (L+1+q) q k (extend hL q (u,a,b)).val.val := rfl

theorem high_fresh {q : ℕ} (k : ℕ) (u : U L) (a : Fin 3) (b : G q) :
    (high q k u a b).val =
      (slot (L+1+q) q k (u.val.val + 3^L*a.val) + 2^(L+1+q+k)*b.val) % 3^q :=
  fresh (L+1) q k (u.val.val + 3^L*a.val) b.val

variable {Ω V : Type*}

/-- Retain an auxiliary coordinate such as the origin while extending
the sampled unit. The domain has the product order of BinStep.nextBad. -/
def lift (hL : 1 ≤ L) (q : ℕ) (e : Ω ≃ U L × V) :
    Ω × Fin 3 × G q ≃ U (L+1+q) × V where
  toFun x := (extend hL q ((e x.1).1,x.2), (e x.1).2)
  invFun y := (e.symm (((extend hL q).symm y.1).1,y.2), ((extend hL q).symm y.1).2)
  left_inv x := by simp
  right_inv y := by simp

theorem lift_apply (hL : 1 ≤ L) {q : ℕ} (e : Ω ≃ U L × V)
    (i : Ω) (a : Fin 3) (b : G q) :
    lift hL q e (i,a,b) = (extend hL q ((e i).1,a,b), (e i).2) := rfl

@[simp] theorem lift_origin (hL : 1 ≤ L) (q : ℕ) (e : Ω ≃ U L × V)
    (x : Ω × Fin 3 × G q) : (lift hL q e x).2 = (e x.1).2 := rfl

theorem lift_mod (hL : 1 ≤ L) (q : ℕ) (e : Ω ≃ U L × V) (x : Ω × Fin 3 × G q) :
    (lift hL q e x).1.val.val ≡ (e x.1).1.val.val [MOD 3^L] :=
  extend_mod hL (e x.1).1 x.2.1 x.2.2

theorem lift_previous (hL : 1 ≤ L) {s : ℕ} (hs : s ≤ L) (q k : ℕ)
    (e : Ω ≃ U L × V) (x : Ω × Fin 3 × G q) :
    slot s q k (lift hL q e x).1.val.val = slot s q k (e x.1).1.val.val :=
  previous hL hs k (e x.1).1 x.2.1 x.2.2

def lowAt (q k : ℕ) (e : Ω ≃ U L × V) (i : Ω) : Fin 3 → G q :=
  low q k (e i).1

noncomputable def highAt (q k : ℕ) (e : Ω ≃ U L × V) (i : Ω) : Fin 3 → Equiv.Perm (G q) :=
  high q k (e i).1

/-- Each pair of choices supplied to the finite moment estimate is the
pair of rounded displacements for the same enlarged unit. -/
theorem slots (hL : 1 ≤ L) (q k : ℕ) (e : Ω ≃ U L × V) (x : Ω × Fin 3 × G q) :
    (lowAt q k e x.1 x.2.1).val = slot (L+1) q k (lift hL q e x).1.val.val ∧
    (highAt q k e x.1 x.2.1 x.2.2).val = slot (L+1+q) q k (lift hL q e x).1.val.val :=
  ⟨low_val hL k (e x.1).1 x.2.1 x.2.2, high_val hL k (e x.1).1 x.2.1 x.2.2⟩

#print axioms extend
#print axioms previous
#print axioms lift
#print axioms slots
end CollatzConjecture.BinDigits

/-!
# Four rounded shifts for a single unit

Each sampled history represents one unit and one origin. We keep the
pattern valid for all extensions of that unit, so all final shifts are
evaluated on the same full integer.
-/
namespace CollatzConjecture.BinFour
open BinDigits BinStep BinIterate Finset

variable {L d q : ℕ}

/-- Keep the lowest L ternary digits, including the nonzero units digit. -/
def reduce (hL : 1 ≤ L) (u : U d) : U L :=
  ⟨⟨u.val.val % 3^L, Nat.mod_lt _ (by positivity)⟩, by
    change ¬ 3 ∣ u.val.val % 3^L
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega : L ≠ 0)),
      ← Nat.dvd_iff_mod_eq_zero]
    exact u.property⟩

@[simp] theorem reduce_val (hL : 1 ≤ L) (u : U d) :
    (reduce hL u).val.val = u.val.val % 3^L := rfl

/-- Rounded displacement at the zero-based stage j. -/
def displacement (L q k u j : ℕ) (b : Bool) : G q :=
  ⟨BinSlot.slot (L+j*(q+1)+1+(if b then q else 0)) q (k+j) u, BinSlot.slot_lt _ _ _ _⟩

@[simp] theorem displacement_val (L q k u j : ℕ) (b : Bool) :
    (displacement L q k u j b).val =
      BinSlot.slot (L+j*(q+1)+1+(if b then q else 0)) q (k+j) u := rfl

private theorem slot_eq {u v s r : ℕ} (hu : u ≡ v [MOD 3^r]) (hs : s ≤ r) (q k : ℕ) :
    BinSlot.slot s q k u = BinSlot.slot s q k v := by
  have eq := (hu.of_dvd (Nat.pow_dvd_pow 3 hs)).mul_left (2^(s+k))
  unfold BinSlot.slot
  rw [show 2^(s+k)*u % 3^s = 2^(s+k)*v % 3^s from eq]

variable {S I : Type} [Fintype I]

private theorem last_shift {n : ℕ} (hd : d = L+n*(q+1)) (pos : 1 ≤ d)
    (k : ℕ) (e : S ≃ U d × Fin (3^L)) (x : S × Fin 3 × G q) {u : ℕ}
    (hu : u ≡ (lift pos q e x).1.val.val [MOD 3^(d+1+q)]) (b : Bool) :
    displacement L q k u n b =
      BinPattern.shift (lowAt q (k+n) e x.1 x.2.1) (highAt q (k+n) e x.1 x.2.1 x.2.2) b := by
  obtain ⟨lo,hi⟩ := slots pos q (k+n) e x
  apply Fin.ext
  rw [displacement_val, ← hd]
  cases b
  · exact (slot_eq hu (by omega : d+1+0 ≤ d+1+q) q (k+n)).trans lo.symm
  · exact (slot_eq hu le_rfl q (k+n)).trans hi.symm

/-- The pattern for each attained bin works with any larger unit
agreeing with the history through its current depth. -/
private def Covers (hL : 1 ≤ L) (q k : ℕ) (loc : U L × Fin (3^L) → I → G q)
    (n : ℕ) (e : S ≃ U d × Fin (3^L)) (C : S → Finset (G q)) : Prop :=
  ∀ (x : S) {r : ℕ} (u : U r), u.val.val ≡ (e x).1.val.val [MOD 3^d] →
    ∀ y ∉ C x, ∃ p : Fin n → Bool,
      Fintype.card I ≤ 2*3^q*(univ.filter fun i =>
        loc (reduce hL u, (e x).2) i + ∑ j, displacement L q k u.val.val j.val (p j) = y).card

private theorem initial (hL : 1 ≤ L) (q k : ℕ) (loc : U L × Fin (3^L) → I → G q) :
    Covers hL q k loc 0 (Equiv.refl _) (BinVariance.bad loc) := by
  intro x r u hu y good
  have red : reduce hL u = x.1 := Subtype.ext (Fin.ext
    (Eq.trans hu (Nat.mod_eq_of_lt x.1.val.isLt)))
  refine ⟨Fin.elim0, ?_⟩
  have cnt : Fintype.card I ≤ 2*Fintype.card (G q)*BinVariance.load loc x y :=
    le_of_not_gt (fun bad => good (mem_filter.mpr ⟨mem_univ _,bad⟩))
  simpa [red, BinVariance.load, G] using cnt

private theorem advance {hL : 1 ≤ L} {k n : ℕ} {loc : U L × Fin (3^L) → I → G q}
    {e : S ≃ U d × Fin (3^L)} {C : S → Finset (G q)}
    (hd : d = L+n*(q+1)) (pos : 1 ≤ d) (prev : Covers hL q k loc n e C) :
    Covers hL q k loc (n+1) (lift pos q e)
      (nextBad C (lowAt q (k+n) e) (highAt q (k+n) e)) := by
  intro x r u hu y good
  have old := (hu.of_dvd (Nat.pow_dvd_pow 3 (by omega : d ≤ d+1+q))).trans
    (lift_mod pos q e x)
  obtain ⟨z,hz,b,rfl⟩ := BinPattern.one good
  obtain ⟨p,hp⟩ := prev x.1 u old z hz
  refine ⟨Fin.snoc p b, ?_⟩
  have last := last_shift hd pos k e x hu b
  simpa only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc,
    Fin.snoc_last, last, ← add_assoc, add_left_inj, lift_origin] using hp

private theorem samples (hL : 1 ≤ L) (q k : ℕ) (loc : U L × Fin (3^L) → I → G q)
    (n : ℕ) :
    ∃ (T : Type) (_f : Fintype T) (_ne : Nonempty T)
      (e : T ≃ U (L+n*(q+1)) × Fin (3^L)) (C : T → Finset (G q)),
      Evolution (Fin 3) (BinVariance.bad loc) n C ∧ Covers hL q k loc n e C := by
  induction n with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero]
    let _ : Nonempty (U L) := BinDigits.nonempty hL
    exact ⟨U L × Fin (3^L), inferInstance, inferInstance, Equiv.refl _, BinVariance.bad loc,
      .start, initial hL q k loc⟩
  | succ n ih =>
    obtain ⟨T,f,ne,e,C,ev,cov⟩ := ih
    have pos : 1 ≤ L+n*(q+1) := by omega
    rw [show L+(n+1)*(q+1) = L+n*(q+1)+1+q by rw [Nat.succ_mul]; omega]
    exact ⟨T × Fin 3 × G q, inferInstance, inferInstance, lift pos q e, _,
      ev.push (lowAt q (k+n) e) (highAt q (k+n) e), advance rfl pos cov⟩

/-- Project away the origin only after the same origin has been used
to cover all targets. The pattern may still vary with the target. -/
theorem many (hL : 1 ≤ L) (q k n : ℕ) [Nonempty I]
    (loc : U L × Fin (3^L) → I → G q)
    (coll : ∀ i j : I, i ≠ j →
      Fintype.card (G q) * (univ.filter fun s => loc s i = loc s j).card ≤
        Fintype.card (U L × Fin (3^L))) :
    ∃ bad : Finset (U (L+n*(q+1))),
      (bad.card:ℝ) / Fintype.card (U (L+n*(q+1))) ≤
        4*((3:ℝ)^q)^(1+1/(2:ℝ)^n) / Fintype.card I ∧
      ∀ u ∉ bad, ∃ origin : Fin (3^L), ∀ target : G q, ∃ p : Fin n → Bool,
        Fintype.card I ≤ 2*3^q*(univ.filter fun i =>
          loc (reduce hL u,origin) i +
            ∑ j : Fin n, displacement L q k u.val.val j.val (p j) = target).card := by
  let _ : Nonempty (U L) := BinDigits.nonempty hL
  obtain ⟨T,f,ne,e,C,ev,cov⟩ := samples hL q k loc n
  let bad := univ.filter fun u => ∀ v, (C (e.symm (u,v))).Nonempty
  refine ⟨bad, ?_, ?_⟩
  · have bound := (BinComplete.project e.symm C bad
      (fun _ h => (mem_filter.mp h).2)).trans (BinComplete.estimate loc coll ev)
    simpa only [G, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using bound
  · intro u hu
    obtain ⟨v,hv⟩ := not_forall.mp (show ¬ ∀ v, (C (e.symm (u,v))).Nonempty from
      fun h => hu (mem_filter.mpr ⟨mem_univ _,h⟩))
    refine ⟨v,fun y => ?_⟩
    have h := cov (e.symm (u,v)) u (by rw [e.apply_symm_apply]) y (fun hy => hv ⟨y,hy⟩)
    simpa only [e.apply_symm_apply] using h

/-- Four binary choices with consecutive coefficients k through k+3. -/
theorem four (hL : 1 ≤ L) (q k : ℕ) [Nonempty I]
    (loc : U L × Fin (3^L) → I → G q)
    (coll : ∀ i j : I, i ≠ j →
      Fintype.card (G q) * (univ.filter fun s => loc s i = loc s j).card ≤
        Fintype.card (U L × Fin (3^L))) :
    ∃ bad : Finset (U (L+4*(q+1))),
      (bad.card:ℝ) / Fintype.card (U (L+4*(q+1))) ≤
        4*((3:ℝ)^q)^(1+1/16:ℝ) / Fintype.card I ∧
      ∀ u ∉ bad, ∃ origin : Fin (3^L), ∀ target : G q, ∃ p : Fin 4 → Bool,
        Fintype.card I ≤ 2*3^q*(univ.filter fun i =>
          loc (reduce hL u,origin) i +
            ∑ j : Fin 4, displacement L q k u.val.val j.val (p j) = target).card := by
  simpa only [show (2:ℝ)^4 = 16 by norm_num] using many hL q k 4 loc coll

#print axioms many
#print axioms four
end CollatzConjecture.BinFour

/-!
# Initial bins of distinct marks

For each sample, multiply every mark by the same unit and add a common
origin. Factoring a difference into a power of three and a unit reduces
its collision count to the primitive difference formula.
-/

namespace CollatzConjecture.BinInitial
open BinDigits Finset

variable {L q s d b : ℕ} {I : Type}

def loc {L : ℕ} (q : ℕ) {I : Type} (mark : I → ℕ)
    (x : U L × Fin (3^L)) (i : I) : G q :=
  ⟨((x.2.val+x.1.val.val*mark i)%3^L)/3^(L-q), by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
    exact (Nat.mod_lt _ (by positivity : 0 < 3^L)).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem loc_val (q : ℕ) (mark : I → ℕ) (x : U L × Fin (3^L)) (i : I) :
    (loc q mark x i).val = ((x.2.val+x.1.val.val*mark i)%3^L)/3^(L-q) := rfl

/-- Sum over the same units viewed as a subtype or as a finite set. -/
theorem sum_units (s : ℕ) (f : ℕ → ℕ) :
    ∑ x : U s, f x.val.val = ∑ b ∈ BinCollision.Units s, f b := by
  refine sum_nbij (fun x => x.val.val) ?_ ?_ ?_ (fun _ _ => rfl)
  · exact fun x _ => BinCollision.mem.mpr ⟨x.val.isLt,x.property⟩
  · exact fun _ _ _ _ h => Subtype.ext (Fin.ext h)
  · intro b hb
    obtain ⟨lt,nd⟩ := BinCollision.mem.mp hb
    exact ⟨⟨⟨b,lt⟩,nd⟩,mem_univ _,rfl⟩

theorem card_units (s : ℕ) : Fintype.card (U s) = (BinCollision.Units s).card := by
  simpa using sum_units s (fun _ => 1)

private theorem mul_sum (hs : 1 ≤ s) (hb : ¬ 3 ∣ b) (f : ℕ → ℕ) :
    ∑ x : U s, f ((x.val.val*b)%3^s) = ∑ t ∈ BinCollision.Units s, f t := by
  let p : U s → U s := fun x =>
    ⟨⟨(x.val.val*b)%3^s, Nat.mod_lt _ (by positivity)⟩, by
      change ¬ 3 ∣ (x.val.val*b)%3^s
      rw [Nat.dvd_iff_mod_eq_zero, Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by omega : s ≠ 0)),
        ← Nat.dvd_iff_mod_eq_zero, Nat.prime_three.dvd_mul]
      exact not_or.mpr ⟨x.property,hb⟩⟩
  have inj : Function.Injective p := by
    intro x y eq
    have m : x.val.val*b ≡ y.val.val*b [MOD 3^s] := congrArg (fun z : U s => z.val.val) eq
    have h : x.val.val%3^s = y.val.val%3^s := Nat.ModEq.cancel_right_of_coprime
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hb).pow_left s) m
    rw [Nat.mod_eq_of_lt x.val.isLt, Nat.mod_eq_of_lt y.val.isLt] at h
    exact Subtype.ext (Fin.ext h)
  let e := Equiv.ofBijective p (Finite.injective_iff_bijective.mp inj)
  exact (e.sum_comp (fun x => f x.val.val)).trans (sum_units s f)

private def row (L q a c : ℕ) (x : U L) : ℕ :=
  ((range (3^L)).filter fun i =>
    ((i+x.val.val*a)%3^L)/3^(L-q) = ((i+x.val.val*c)%3^L)/3^(L-q)).card

private theorem rows (q : ℕ) (mark : I → ℕ) (i j : I) :
    (univ.filter fun x : U L × Fin (3^L) => loc q mark x i = loc q mark x j).card =
      ∑ x : U L, row L q (mark i) (mark j) x := by
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  simp only [Fin.ext_iff, loc_val, row, card_filter]
  exact Fin.sum_univ_eq_sum_range (fun y =>
    if ((y+x.val.val*mark i)%3^L)/3^(L-q) = ((y+x.val.val*mark j)%3^L)/3^(L-q)
    then 1 else 0) (3^L)

private theorem row_block (hs : 1 ≤ s) (d q a b : ℕ) (x : U s) (y : G d) :
    row (s+d) q a (a+3^d*b) (block hs d (x,y)) =
      BinPair.hits (s+d) q s ((x.val.val*b)%3^s) 0 := by
  let v := (block hs d (x,y)).val.val
  have low : v ≡ x.val.val [MOD 3^s] := Nat.add_mul_mod_self_left _ _ _
  have m := ((low.mul_right b).trans (Nat.mod_modEq _ _).symm).mul_left' (3^d)
  rw [← pow_add, Nat.add_comm d s, Nat.mul_left_comm (3^d) v] at m
  have shift := BinOverlap.shift (by positivity : 0 < 3^(s+d)) (v*a)
    (fun i => (i%3^(s+d))/3^(s+d-q) = ((i+3^d*((x.val.val*b)%3^s))%3^(s+d))/3^(s+d-q))
  simp only [Nat.mod_mod, Nat.mod_add_mod] at shift
  unfold BinPair.hits
  simp only [show s+d-s = d by omega, Nat.add_zero]
  refine Eq.trans ?_ shift
  apply congrArg Finset.card
  apply filter_congr
  intro i _
  have eq : (i+v*(a+3^d*b))%3^(s+d) =
      (i+v*a+3^d*((x.val.val*b)%3^s))%3^(s+d) := by
    rw [Nat.mul_add, ← Nat.add_assoc]
    exact m.add_left _
  change _ = ((i+v*(a+3^d*b))%3^(s+d))/3^(s+d-q) ↔ _
  rw [eq]

private theorem scaled (hq : 1 ≤ q) (hs : 1 ≤ s) (hb : ¬ 3 ∣ b) (a d : ℕ) :
    3^q * (∑ x : U (s+d), row (s+d) q a (a+3^d*b) x) ≤
      Fintype.card (U (s+d)) * 3^(s+d) := by
  rw [← (block hs d).sum_comp, Fintype.sum_prod_type, Finset.sum_comm,
    ← Fintype.card_congr (block hs d), Fintype.card_prod, Finset.mul_sum]
  calc
    _ ≤ ∑ _ : G d, (BinCollision.Units s).card * 3^(s+d) := by
      refine sum_le_sum fun y _ => ?_
      simp only [row_block]
      rw [mul_sum hs hb (fun t => BinPair.hits (s+d) q s t 0)]
      exact BinPair.bound (Nat.le_add_right s d) hq (fun _ => 0)
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul, card_units]; ring

private theorem ordered {a c : ℕ} (hq : 1 ≤ q) (ac : a < c) (small : c < 3^L) :
    3^q * (∑ x : U L, row L q a c x) ≤ Fintype.card (U L) * 3^L := by
  obtain ⟨d,b,hb,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (by omega : c-a ≠ 0) 3 (by decide)
  have pow : 3^d < 3^L :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < b)).trans_lt (by omega)
  have lt := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp pow
  have h := scaled hq (by omega : 1 ≤ L-d) hb a d
  rw [Nat.sub_add_cancel lt.le, ← eq, Nat.add_sub_of_le ac.le] at h
  exact h

/-- The collision hypothesis of BinComplete.estimate for initial marks.
The intended range q ≤ L is explicit, though narrower bins also satisfy the bound. -/
theorem coll {mark : I → ℕ} (hq : 1 ≤ q) (_ql : q ≤ L)
    (small : ∀ i, mark i < 3^L) (inj : Function.Injective mark) :
    ∀ i j : I, i ≠ j →
      Fintype.card (G q) *
        (univ.filter fun x : U L × Fin (3^L) => loc q mark x i = loc q mark x j).card ≤
      Fintype.card (U L × Fin (3^L)) := by
  intro i j ne
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  rcases lt_or_gt_of_ne (inj.ne ne) with lt | gt
  · rw [rows]
    exact ordered hq lt (small j)
  · simp_rw [eq_comm (a := loc q mark _ i), rows]
    exact ordered hq gt (small i)

#print axioms coll

end CollatzConjecture.BinInitial

/-!
# A target bin for an open real arc

Use the same scale for the initial location and all four displacements.
Their rounded indices fix a sum of integer parts modulo the bin count.
The choice of target absorbs the origin and the common translation.
-/

namespace CollatzConjecture.BinArc
open BinDigits BinInitial BinFour Finset
open scoped Fin.IntCast

def depth (L q j : ℕ) (b : Bool) : ℕ := L+j*(q+1)+1+(if b then q else 0)

variable {L q v : ℕ} {I : Type}

private theorem rounded (q s n : ℕ) :
    ⌊(3:ℝ)^q * ((n:ℝ)/3^s)⌋ ≡ ((3^q*(n%3^s)/3^s:ℕ):ℤ) [ZMOD ((3^q:ℕ):ℤ)] := by
  have eq : (3:ℝ)^q * ((n:ℝ)/3^s) = ((3^q*n:ℕ):ℝ)/((3^s:ℕ):ℝ) := by
    push_cast
    ring
  rw [eq, Int.floor_div_natCast, Int.floor_natCast, ← Int.natCast_ediv, Int.natCast_modEq_iff]
  have rem : (3^q*n/3^s)%3^q = 3^q*(n%3^s)/3^s := by
    rw [← Nat.mod_mul_left_div_self, Nat.mul_mod_mul_left]
  rw [← rem]
  exact (Nat.mod_modEq _ _).symm

private theorem lift_mod {r : ℕ} (u : U (L+4*(q+1)))
    (hv : v % 3^(L+4*(q+1)) = u.val.val) (hr : r ≤ L+4*(q+1)) :
    v ≡ u.val.val [MOD 3^r] := by
  have m : v ≡ u.val.val [MOD 3^(L+4*(q+1))] :=
    hv.trans (Nat.mod_eq_of_lt u.val.isLt).symm
  exact m.of_dvd (Nat.pow_dvd_pow 3 hr)

private theorem initial (hL : 1 ≤ L) (ql : q ≤ L) (u : U (L+4*(q+1)))
    (hv : v % 3^(L+4*(q+1)) = u.val.val) (origin : Fin (3^L)) (mark : I → ℕ) (i : I) :
    ⌊(3:ℝ)^q * ((origin.val:ℝ)/3^L + (v:ℝ)*mark i/3^L)⌋ ≡
      ((loc q mark (reduce hL u,origin) i).val:ℤ) [ZMOD ((3^q:ℕ):ℤ)] := by
  have scale (n : ℕ) : 3^q*n/3^L = n/3^(L-q) := by
    rw [show 3^L = 3^q*3^(L-q) by rw [← pow_add, Nat.add_sub_of_le ql],
        Nat.mul_div_mul_left _ _ (by positivity)]
  have red : v ≡ (reduce hL u).val.val [MOD 3^L] :=
    (lift_mod u hv (by omega : L ≤ L+4*(q+1))).trans (Nat.mod_modEq _ _).symm
  have eq : (origin.val+v*mark i)%3^L =
      (origin.val+(reduce hL u).val.val*mark i)%3^L := (red.mul_right _).add_left _
  have h := rounded q L (origin.val+v*mark i)
  rw [scale, eq, Nat.cast_add, Nat.cast_mul, add_div] at h
  exact h

private theorem step (u : U (L+4*(q+1))) (hv : v % 3^(L+4*(q+1)) = u.val.val)
    (k : ℕ) (j : Fin 4) (b : Bool) :
    ⌊(3:ℝ)^q * ((v:ℝ) * 2^(depth L q j.val b + (k+j.val)) / 3^depth L q j.val b)⌋ ≡
      ((displacement L q k u.val.val j.val b).val:ℤ) [ZMOD ((3^q:ℕ):ℤ)] := by
  let s := depth L q j.val b
  have small : s ≤ L+4*(q+1) := by
    have le := Nat.mul_le_mul_right (q+1) (show j.val ≤ 3 by omega)
    unfold s depth
    split <;> omega
  have eq : (2^(s+(k+j.val))*v)%3^s = (2^(s+(k+j.val))*u.val.val)%3^s :=
    (lift_mod u hv small).mul_left _
  have h := rounded q s (2^(s+(k+j.val))*v)
  rw [eq, show ((2^(s+(k+j.val))*v:ℕ):ℝ) = (v:ℝ)*2^(s+(k+j.val)) by push_cast; ring] at h
  exact h

private theorem add_val (a b : G q) :
    (a.val:ℤ) + b.val ≡ ((a+b).val:ℤ) [ZMOD ((3^q:ℕ):ℤ)] := by
  rw [Fin.val_add, Int.natCast_emod, Nat.cast_add]
  exact (Int.mod_modEq _ _).symm

private theorem sum_val (a : Fin 4 → G q) (S : Finset (Fin 4)) :
    ∑ j ∈ S, ((a j).val:ℤ) ≡ ((∑ j ∈ S, a j).val:ℤ) [ZMOD ((3^q:ℕ):ℤ)] := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact ((Int.ModEq.refl _).add ih).trans (add_val _ _)

private theorem target_val (q : ℕ) (a : ℤ) :
    (((a : G q).val):ℤ) ≡ a [ZMOD ((3^q:ℕ):ℤ)] := by
  rw [Fin.val_intCast, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  exact Int.mod_modEq _ _

/-- Every choice of common translation admits one target bin whose hits
all lie strictly inside the same real arc modulo integer translation. -/
theorem arc {k : ℕ} (hq : 1 ≤ q) (ql : q ≤ L) (u : U (L+4*(q+1)))
    (hv : v % 3^(L+4*(q+1)) = u.val.val) (origin : Fin (3^L)) (mark : I → ℕ) (y : ℝ) :
    ∃ target : G q, ∀ (i : I) (p : Fin 4 → Bool),
      loc q mark (reduce (hq.trans ql) u,origin) i +
        ∑ j : Fin 4, displacement L q k u.val.val j.val (p j) = target →
      ∃ m : ℤ, 0 < y + ((v:ℝ) * mark i / 3^L +
          ∑ j : Fin 4, (v:ℝ) * 2^(depth L q j.val (p j)+(k+j.val)) / 3^depth L q j.val (p j)) + m ∧
        y + ((v:ℝ) * mark i / 3^L +
          ∑ j : Fin 4, (v:ℝ) * 2^(depth L q j.val (p j)+(k+j.val)) / 3^depth L q j.val (p j)) + m <
          9/(3:ℝ)^q := by
  let lo := (3:ℝ)^q * ((origin.val:ℝ)/3^L - y)
  refine ⟨((⌊lo⌋+1:ℤ) : G q), ?_⟩
  intro i p hit
  let a := loc q mark (reduce (hq.trans ql) u,origin) i
  let d (j : Fin 4) := displacement L q k u.val.val j.val (p j)
  let x := (3:ℝ)^q * ((origin.val:ℝ)/3^L + (v:ℝ)*mark i/3^L)
  let r (j : Fin 4) := (v:ℝ)*2^(depth L q j.val (p j)+(k+j.val)) / 3^depth L q j.val (p j)
  have sum : ∑ j, ⌊(3:ℝ)^q * r j⌋ ≡ ((∑ j, d j).val:ℤ) [ZMOD ((3^q:ℕ):ℤ)] := by
    refine Int.ModEq.trans ?_ (sum_val d univ)
    exact Int.ModEq.sum (fun j _ => step u hv k j (p j))
  have same : ⌊x⌋ + ∑ j, ⌊(3:ℝ)^q * r j⌋ ≡ ⌊lo⌋+1 [ZMOD ((3^q:ℕ):ℤ)] := by
    refine (((initial (hq.trans ql) ql u hv origin mark i).add sum).trans
      (add_val a (∑ j, d j))).trans ?_
    change a + ∑ j, d j = _ at hit
    rw [hit]
    exact target_val _ _
  have width : lo + (Fintype.card (Fin 4) : ℝ) + 2 < lo+9 := by
    rw [Fintype.card_fin]
    norm_num
    linarith
  obtain ⟨m,low,high⟩ := BinStart.inside width x (fun j => (3:ℝ)^q * r j) same
  have scale : (((3^q:ℕ):ℤ):ℝ) = 3^q := by push_cast; rfl
  rw [← Finset.mul_sum, scale] at low high
  unfold lo x at low high
  let z := y + ((v:ℝ)*mark i/3^L + ∑ j, r j) + (m:ℝ)
  refine ⟨m, show 0 < z from ?_, show z < 9/(3:ℝ)^q from ?_⟩
  · have pos : 0 < z*(3:ℝ)^q := by unfold z; linarith only [low]
    exact pos_of_mul_pos_left pos (by positivity)
  · rw [lt_div_iff₀ (by positivity)]
    unfold z
    linarith only [high]

#print axioms arc

end CollatzConjecture.BinArc

/-!
# From exceptional units to exceptional levels

The order of 2 modulo a positive power of 3 equals the number of units.
An inverse multiplier and the quotient of its exponent by this order
therefore identify the exponent exactly.
-/
namespace CollatzConjecture.UnitTransfer
open BinDigits Finset

variable {J X : ℕ}

theorem card_units (hJ : 1 ≤ J) : Fintype.card (U J) = 2*3^(J-1) := by
  have h := Fintype.card_congr (block (by decide : 1 ≤ 1) (J-1))
  rw [Nat.add_sub_of_le hJ, Fintype.card_prod, show Fintype.card (U 1) = 2 by decide,
    show Fintype.card (G (J-1)) = 3^(J-1) from Fintype.card_fin _] at h
  exact h.symm

/-- Squaring gives 1+3, whose order follows from the prime power formula.
Reduction modulo 3 forces the order of 2 to be even. -/
theorem order_two (hJ : 1 ≤ J) : orderOf (2 : ZMod (3^J)) = 2*3^(J-1) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : J ≠ 0)
  have base : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  have div : 3 ∣ 3^(j+1) := dvd_pow_self _ (by omega)
  have even : 2 ∣ orderOf (2 : ZMod (3^(j+1))) := by
    have h := orderOf_map_dvd (ZMod.castHom div (ZMod 3)).toMonoidHom (2 : ZMod (3^(j+1)))
    change orderOf (ZMod.castHom div (ZMod 3) 2) ∣ orderOf (2 : ZMod (3^(j+1))) at h
    simpa only [map_ofNat, base] using h
  have sq : orderOf ((2 : ZMod (3^(j+1)))^2) = 3^j := by
    rw [show (2 : ZMod (3^(j+1)))^2 = 1 + ((3:ℕ) : ZMod (3^(j+1))) by norm_num]
    exact ZMod.orderOf_one_add_prime Nat.prime_three (by decide) j
  rw [orderOf_pow_of_dvd (by decide) even] at sq
  rw [Nat.succ_sub_one, ← sq, Nat.mul_div_cancel' even]

private theorem inv_pow (hJ : 1 ≤ J) (e : ℕ) :
    2^e * ((2^e)^(2*3^(J-1)-1) % 3^J) ≡ 1 [MOD 3^J] := by
  have pos : 1 ≤ 2*3^(J-1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have period : (2 : ZMod (3^J))^(2*3^(J-1)) = 1 := by
    rw [← order_two hJ, pow_orderOf_eq_one]
  refine ((Nat.mod_modEq _ _).mul_left (2^e)).trans ?_
  rw [← pow_succ', Nat.sub_add_cancel pos, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [← pow_mul, Nat.mul_comm e, pow_mul, period, one_pow]

/-- An explicit representative of the inverse multiplier. -/
def inverse (hJ : 1 ≤ J) (e : ℕ) : U J :=
  ⟨⟨(2^e)^(2*3^(J-1)-1) % 3^J, Nat.mod_lt _ (by positivity)⟩, by
    intro bad
    have h := ((inv_pow hJ e).dvd_iff (dvd_pow_self _ (by omega : J ≠ 0))).mp
      (dvd_mul_of_dvd_right bad _)
    exact (by decide : ¬ 3 ∣ (1:ℕ)) h⟩

theorem inverse_spec (hJ : 1 ≤ J) (e : ℕ) :
    2^e * (inverse hJ e).val.val ≡ 1 [MOD 3^J] := inv_pow hJ e

theorem inverse_mod (hJ : 1 ≤ J) {a b u : ℕ}
    (ha : 2^a*u ≡ 1 [MOD 3^J]) (hb : 2^b*u ≡ 1 [MOD 3^J]) :
    a ≡ b [MOD 2*3^(J-1)] := by
  have h : 2^a ≡ 2^b [MOD 3^J] := by
    calc
      _ ≡ 2^a*(2^b*u) [MOD 3^J] := by simpa using hb.symm.mul_left (2^a)
      _ = 2^b*(2^a*u) := mul_left_comm _ _ _
      _ ≡ _ [MOD 3^J] := by simpa using ha.mul_left (2^b)
  have eq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  push_cast at eq
  have fin : IsOfFinOrder (2 : ZMod (3^J)) := by
    rw [← orderOf_pos_iff, order_two hJ]
    positivity
  rw [← order_two hJ]
  exact fin.pow_eq_pow_iff_modEq.mp eq

/-- Split the range of exponents into complete periods and one partial
period. The argument needs only the exponent bounds on S. -/
theorem transfer (hJ : 1 ≤ J) (room : 2*3^(J-1) ≤ X) (S : Finset ℕ)
    (E : ℕ → ℕ) (V : ℕ → U J) (B : Finset (U J))
    (inj : Set.InjOn E ↑S) (small : ∀ n ∈ S, E n < 20*X)
    (inv : ∀ n ∈ S, 2^(E n)*(V n).val.val ≡ 1 [MOD 3^J])
    (bad : ∀ n ∈ S, V n ∈ B) :
    S.card * Fintype.card (U J) ≤ 21*X*B.card := by
  let P := 2*3^(J-1)
  let key := fun n => (E n / P, V n)
  have unique : Set.InjOn key ↑S := by
    intro m hm n hn same
    obtain ⟨quo,unit⟩ := Prod.mk.inj same
    have hi := inv m hm
    rw [unit] at hi
    have rem : E m % P = E n % P := inverse_mod hJ hi (inv n hn)
    apply inj hm hn
    calc
      _ = E m % P + P * (E m / P) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [quo, rem, Nat.mod_add_div]
  have sub : S.image key ⊆ range (20*X / P+1) ×ˢ B := by
    intro z hz
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (small n hn).le)), bad n hn⟩
  have count := card_le_card sub
  rw [card_image_of_injOn unique, card_product, card_range] at count
  have cap : (20*X / P+1)*P ≤ 21*X := by
    rw [add_mul, one_mul]
    have h := Nat.div_mul_le_self (20*X) P
    change P ≤ X at room
    omega
  rw [card_units hJ]
  exact (Nat.mul_le_mul_right P count).trans (by
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ cap)

#print axioms card_units
#print axioms order_two
#print axioms inverse_spec
#print axioms transfer
end CollatzConjecture.UnitTransfer

/-!
# Four binary shifts cover every translated open interval

The marks can be any injection into the ternary grid. The inverse
multiplier can be lifted arbitrarily and the translation can depend
on the multiplier. The exceptional set is independent of both choices.
-/
namespace CollatzConjecture.BinCoverage
open BinDigits BinArc Finset

variable {I : Type} {J L q k : ℕ}

noncomputable def moved (L q k v a : ℕ) (p : Fin 4 → Bool) : ℝ :=
  (v:ℝ)*a/3^L + ∑ j : Fin 4,
    (v:ℝ)*2^(depth L q j.val (p j)+(k+j.val))/3^depth L q j.val (p j)

def Good [Fintype I] (L q k : ℕ) (mark : I → ℕ) (u : U J) : Prop :=
  ∀ v : ℕ, v%3^J = u.val.val → ∀ y : ℝ,
  ∃ (p : Fin 4 → Bool) (S : Finset I), Fintype.card I ≤ 2*3^q*S.card ∧
    ∀ i ∈ S, ∃ m : ℤ, 0 < y+moved L q k v (mark i) p + m ∧
      y+moved L q k v (mark i) p + m < 9/(3:ℝ)^q

theorem coverage [Fintype I] [Nonempty I] (hq : 1 ≤ q) (ql : q ≤ L)
    (dim : L+4*(q+1)=J) (k : ℕ) (mark : I → ℕ)
    (small : ∀ i, mark i < 3^L) (inj : Function.Injective mark) :
    ∃ bad : Finset (U J), (bad.card:ℝ) / Fintype.card (U J) ≤
      4*((3:ℝ)^q)^(1+1/16:ℝ) / Fintype.card I ∧ ∀ u ∉ bad, Good L q k mark u := by
  subst J
  obtain ⟨bad, bound, good⟩ := BinFour.four (hq.trans ql) q k
    (BinInitial.loc q mark) (BinInitial.coll hq ql small inj)
  refine ⟨bad,bound,?_⟩
  intro u hu v hv y
  obtain ⟨origin,h⟩ := good u hu
  obtain ⟨target,cover⟩ := arc (k := k) hq ql u hv origin mark y
  obtain ⟨p,hp⟩ := h target
  exact ⟨p,_,hp,fun i hi => cover i p (mem_filter.mp hi).2⟩

#print axioms coverage
end CollatzConjecture.BinCoverage
