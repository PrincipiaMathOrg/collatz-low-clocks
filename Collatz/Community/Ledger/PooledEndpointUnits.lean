import Collatz.Community.Ledger.EndpointCrowding

/-!
Improve C8's binary-origin bound in two ways. Every endpoint with a positive
odd count is a unit modulo three. Also, an endpoint can be charged just once
across different binary widths, provided we set aside a possible bottom
lift at the larger width. The low representatives need not survive.
-/
namespace CollatzConjecture.PooledEndpointUnits
open Function Finset Q5InversePrefix PairedTerminalWindow EndpointCrowding
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

theorem unit {r h : ℕ} (hk : 0 < odds r h) :
    shortcutStep^[h] r % 3 ≠ 0 := by
  induction h with
  | zero => simp [odds] at hk
  | succ h ih =>
    rw [odds] at hk
    rw [iterate_succ_apply',shortcutStep]
    split_ifs with he
    · rw [ite_eq_left he] at hk
      have hh := ih hk
      rw [Nat.even_iff] at he
      omega
    · rw [Nat.even_iff] at he
      omega

/-- At a larger width every lift above the bottom loses to the smaller
width. This allows the upper limit on the cofactor to depend on the width. -/
theorem across {r z h g : ℕ} (L : ℕ) (hg : g < h) (hz : z < 2^g)
    (hk : odds r h = odds z g) (hy : shortcutStep^[h] r = shortcutStep^[g] z) :
    (fiber r h L).card ≤ 1 := by
  apply card_le_one.mpr
  have hb (n : ℕ) (hn : n ∈ fiber r h L) : n = r := by
    obtain ⟨_,hr,_,hno⟩ := mem_filter.mp hn
    let t := n/2^h
    have he : r+2^h*t=n := by dsimp [t]; rw [←hr,Nat.mod_add_div]
    by_cases ht : t=0
    · rw [ht,mul_zero,add_zero] at he
      exact he.symm
    have hp : 0<t := Nat.pos_of_ne_zero ht
    have hh : 2^g*2 ≤ (2:ℕ)^h := by
      rw [←pow_succ]; exact Nat.pow_le_pow_right (by norm_num) hg
    have hl : z+2^g*t < r+2^h*t := by
      have h1 := Nat.mul_le_mul_right t hh
      have h2 := Nat.le_mul_of_pos_right ((2:ℕ)^g) hp
      rw [mul_assoc,mul_left_comm] at h1
      omega
    apply False.elim
    apply hno
    rw [←he]
    exact collision r z h g t (by positivity) hl hk hy
  intro n hn m hm
  exact (hb n hn).trans (hb m hm).symm

/-- In each block of three quotient indices skip the forbidden residue. -/
def slot (f q : ℕ) : ℕ := 2*(q/3) + (if q%3 < f then q%3 else q%3-1)

theorem slot_lt {f q Q : ℕ} (hf : f<3) (_h : q%3 ≠ f) (hu : q<Q) :
    slot f q < Q-Q/3 := by
  unfold slot
  split <;> omega

theorem slot_unique {f i j : ℕ} (hf : f<3) (hi : i%3 ≠ f) (hj : j%3 ≠ f)
    (he : slot f i = slot f j) : i=j := by
  unfold slot at he
  split_ifs at he <;> omega

/-- At one prescribed binary remainder there is exactly one forbidden
residue for the quotient modulo three. -/
theorem forbidden (d u : ℕ) :
    ∃ f < 3, ∀ x : ℕ, x%2^d=u → x%3≠0 → (x/2^d)%3 ≠ f := by
  obtain ⟨f,hf,he⟩ := shift_exists (2^d) 3 (2*u) (by norm_num)
    ((show Nat.Coprime 3 2 by norm_num).pow_right _)
  refine ⟨f,hf,?_⟩
  intro x hx hu hh
  have hm : x/2^d ≡ f [MOD 3] := by
    unfold Nat.ModEq
    rw [hh,Nat.mod_eq_of_lt hf]
  have ha : x ≡ u+2*u [MOD 3] := by
    have hn := ((hm.mul_left (2^d)).trans he).add_left u
    have hc := Nat.mod_add_div x (2^d)
    rw [hx] at hc
    rwa [hc] at hn
  unfold Nat.ModEq at ha
  omega

def last (p : ℕ × ℕ) := shortcutStep^[p.2] p.1

def population (L : ℕ × ℕ → ℕ) (p : ℕ × ℕ) :=
  (fiber p.1 p.2 (L p)).card

/-- The ordering argument concerns low representatives. Their nonmerger
is never a hypothesis. Distinct widths are permitted on the same level. -/
theorem separate (A : Finset (ℕ × ℕ)) (k : ℕ) (L C : ℕ × ℕ → ℕ)
    (ha : ∀ p ∈ A, 0 < p.1 ∧ p.1 < 2^p.2 ∧ odds p.1 p.2 = k)
    (hc : ∀ p ∈ A, ∀ z ∈ A, z.2 < p.2 → 1 ≤ C p)
    (hp : ∀ p ∈ A, C p < population L p) :
    Set.InjOn last A := by
  have ord (p z : ℕ × ℕ) (hb : p ∈ A) (hz : z ∈ A) (he : last p = last z) :
      p.2 ≤ z.2 ∧ (p.2=z.2 → p.1 ≤ z.1) := by
    obtain ⟨_,_,hk⟩ := ha p hb
    obtain ⟨hzp,hzu,hzk⟩ := ha z hz
    have hh := hp p hb
    unfold population at hh
    unfold last at he
    constructor
    · by_contra! hlt
      have hu := across (L p) hlt hzu (hk.trans hzk.symm) he
      exact (not_le_of_gt hh) (hu.trans (hc p hb z hz hlt))
    · intro hd
      by_contra! hlt
      rw [←hd] at hzk he
      have hv := outside z.1 p.1 p.2 (L p) hzp hlt (hk.trans hzk.symm) he
      rw [hv,card_empty] at hh
      omega
  intro p hp z hz he
  obtain ⟨a,b⟩ := ord p z hp hz he
  obtain ⟨c,d⟩ := ord z p hz hp he.symm
  have ht := le_antisymm a c
  exact Prod.ext (le_antisymm (b ht) (d ht.symm)) ht

/-- One unit-restricted histogram across all widths at this (k,d).
U bounds the excess above a freely chosen baseline C for each prefix.
At a single width C may be zero. -/
theorem pooled (A : Finset (ℕ × ℕ)) (k d Q : ℕ)
    (L C s : ℕ × ℕ → ℕ) (U : ℕ → ℕ)
    (hk : 0 < k) (hq : 3^k ≤ 2^d*Q)
    (ha : ∀ p ∈ A, 0 < p.1 ∧ p.1 < 2^p.2 ∧ odds p.1 p.2 = k)
    (hc : ∀ p ∈ A, ∀ z ∈ A, z.2 < p.2 → 1 ≤ C p)
    (hs : ∀ p ∈ A, s p < 2^d ∧ 3^k*s p ≡ last p [MOD 2^d])
    (hu : ∀ p ∈ A, population L p - C p ≤ U (s p)) :
    (∑ p ∈ A, (population L p-C p)) ≤ (Q-Q/3) * ∑ j ∈ range (2^d), U j := by
  let S := A.filter fun p => C p < population L p
  have sub : S ⊆ A := filter_subset _ _
  have hi : Set.InjOn last S :=
    separate S k L C (fun p h => ha p (sub h))
      (fun p h z hz => hc p (sub h) z (sub hz)) (fun _ h => (mem_filter.mp h).2)
  choose bad hh hbad using (fun j : ℕ => forbidden d (3^k*j%2^d))
  have hrem (p : ℕ × ℕ) (h : p ∈ S) : last p % 2^d = 3^k*s p % 2^d :=
    (hs p (sub h)).2.symm
  have good (p : ℕ × ℕ) (h : p ∈ S) : (last p/2^d)%3 ≠ bad (s p) := by
    apply hbad (s p) _ (hrem p h)
    exact unit (by rw [(ha p (sub h)).2.2]; exact hk)
  let f := fun p => (s p,slot (bad (s p)) (last p/2^d))
  let B := range (2^d) ×ˢ range (Q-Q/3)
  have hsub : S.image f ⊆ B := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    apply mem_product.mpr
    refine ⟨mem_range.mpr (hs p (sub hp)).1, mem_range.mpr ?_⟩
    apply slot_lt (hh _) (good p hp)
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:ℕ)^d)).mpr
    obtain ⟨_,hr,ho⟩ := ha p (sub hp)
    have he := short_end p.2 p.1 hr
    rw [ho] at he
    rw [mul_comm]
    exact he.trans_le hq
  have inj : Set.InjOn f S := by
    intro p hp z hz he
    have ht : s p = s z := congrArg Prod.fst he
    have hv : slot (bad (s p)) (last p/2^d) = slot (bad (s z)) (last z/2^d) :=
      congrArg Prod.snd he
    have h1 := hrem p hp
    have h2 := good p hp
    rw [ht] at h1 h2 hv
    have hq' := slot_unique (hh _) h2 (good z hz) hv
    apply hi hp hz
    have heq := Nat.mod_add_div (last p) (2^d)
    rw [h1,←hrem z hz,hq',Nat.mod_add_div] at heq
    exact heq.symm
  calc
    _ = ∑ p ∈ S, (population L p-C p) := by
      symm
      apply sum_subset sub
      intro p hp hnp
      have ht : ¬C p < population L p := fun e => hnp (mem_filter.mpr ⟨hp,e⟩)
      omega
    _ ≤ ∑ p ∈ S, U (s p) := sum_le_sum fun p h => hu p (sub h)
    _ = ∑ x ∈ S.image f, U x.1 := by rw [sum_image inj]
    _ ≤ ∑ x ∈ B, U x.1 := sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)
    _ = _ := by simp [B,sum_product,Finset.mul_sum]

#print axioms across
#print axioms forbidden
#print axioms separate
#print axioms pooled
end
end CollatzConjecture.PooledEndpointUnits
