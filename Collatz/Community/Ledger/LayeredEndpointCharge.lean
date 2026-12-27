import Collatz.Community.Ledger.PooledEndpointUnits

/-!
Layered endpoint charges for C8. Partition by a common odd count k, then
order the prefix widths into stages. A stage can use its own binary depth,
its own envelope and its own necessary endpoint condition on the suffix
of stages. Only positive increases in the envelope have to be charged.
-/
namespace CollatzConjecture.LayeredEndpointCharge
open Function Finset Q5InversePrefix PairedTerminalWindow EndpointCrowding
open PooledEndpointUnits
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

theorem exists_origin (k d y : ℕ) :
    ∃ j < 2^d, 3^k*j ≡ y [MOD 2^d] :=
  shift_exists _ _ _ (by positivity)
    (((show Nat.Coprime 2 3 by norm_num).pow_left _).pow_right _)

def origin (k d y : ℕ) := (exists_origin k d y).choose

theorem origin_spec (k d y : ℕ) :
    origin k d y < 2^d ∧ 3^k * origin k d y ≡ y [MOD 2^d] :=
  (exists_origin k d y).choose_spec

theorem project {a b : ℕ} (hab : a ≤ b) (k y : ℕ) :
    origin k b y % 2^a = origin k a y := by
  have hp := (origin_spec k b y).2.of_dvd (pow_dvd_pow 2 hab)
  have hc : Nat.Coprime (2^a) (3^k) :=
    ((show Nat.Coprime 2 3 by norm_num).pow_left _).pow_right _
  have he := Nat.ModEq.cancel_left_of_coprime hc
    (hp.trans (origin_spec k a y).2.symm)
  exact (show origin k b y % 2^a = origin k a y % 2^a from he).trans
    (Nat.mod_eq_of_lt (origin_spec k a y).1)

/-- At one stage the cap may depend on the origin. -/
def Cap (k d Q : ℕ) (P : ℕ → Prop) (R : ℕ → ℕ) :=
  ∀ j < 2^d, ((range Q).filter fun q => P (3^k*j%2^d + 2^d*q)).card ≤ R j

theorem layer (S : Finset (ℕ × ℕ)) (k d Q : ℕ) (U R : ℕ → ℕ) (P : ℕ → Prop)
    (hi : Set.InjOn last S) (hb : ∀ p ∈ S, last p < 3^k)
    (hq : 3^k ≤ 2^d*Q) (hp : ∀ p ∈ S, P (last p)) (hr : Cap k d Q P R) :
    (∑ p ∈ S, U (origin k d (last p))) ≤ ∑ j ∈ range (2^d), R j * U j := by
  let s := fun p => origin k d (last p)
  have hm : ∀ p ∈ S, s p ∈ range (2^d) := fun p _ => mem_range.mpr (origin_spec k d _).1
  have bound (j : ℕ) (hj : j ∈ range (2^d)) :
      (S.filter fun p => s p = j).card ≤ R j := by
    have rep (p : ℕ × ℕ) (h : p ∈ S.filter (fun p => s p = j)) :
        3^k*j%2^d + 2^d*(last p/2^d) = last p := by
      have he : 3^k*s p%2^d = last p%2^d := (origin_spec k d _).2
      rw [← (mem_filter.mp h).2,he,Nat.mod_add_div]
    apply le_trans _ (hr j (mem_range.mp hj))
    apply card_le_card_of_injOn (fun p => last p/2^d)
    · intro p h
      have hs := (mem_filter.mp h).1
      apply mem_filter.mpr
      constructor
      · apply mem_range.mpr
        apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:ℕ)^d)).mpr
        rw [mul_comm]
        exact (hb p hs).trans_le hq
      · rw [rep p h]
        exact hp p hs
    · intro p h z hz he
      apply hi (mem_filter.mp h).1 (mem_filter.mp hz).1
      change last p/2^d = last z/2^d at he
      rw [← rep p h,← rep z hz,he]
  change (∑ p ∈ S, U (s p)) ≤ _
  rw [← sum_fiberwise_of_maps_to hm]
  apply sum_le_sum
  intro j hj
  calc
    _ = ∑ _p ∈ S.filter (fun p => s p = j), U j :=
      sum_congr rfl fun p h => congrArg U (mem_filter.mp h).2
    _ ≤ R j * U j := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (bound j hj)

/-- Adjacent tables are compared at the finer of their two resolutions. -/
def depth (d : ℕ → ℕ) (i : ℕ) := max (d i) (d (i-1))

def inc (d : ℕ → ℕ) (W : ℕ → ℕ → ℕ) (i j : ℕ) :=
  W i (j % 2^d i) - if i = 0 then 0 else W (i-1) (j % 2^d (i-1))

theorem rise (d : ℕ → ℕ) (W : ℕ → ℕ → ℕ) (k y m : ℕ) :
    W m (origin k (d m) y) ≤
      ∑ i ∈ range (m+1), inc d W i (origin k (depth d i) y) := by
  have expand (i : ℕ) : inc d W i (origin k (depth d i) y) =
      W i (origin k (d i) y) -
        if i=0 then 0 else W (i-1) (origin k (d (i-1)) y) := by
    unfold inc depth
    rw [project (le_max_left _ _),project (le_max_right _ _)]
  induction m with
  | zero => simp [expand]
  | succ m ih =>
    rw [sum_range_succ,expand,ite_eq_right (Nat.succ_ne_zero m),Nat.succ_sub_one]
    omega

/-- Stage m uses W m as an upper bound for each prefix's excess.
P i is required only on occupied prefixes in stages m ≥ i.
Choose W to be a running maximum to avoid charging a rebound twice.
At nonminimal widths C must reserve one possible bottom lift. -/
theorem layered (A : Finset (ℕ × ℕ)) (k H : ℕ) (L C stage : ℕ × ℕ → ℕ)
    (d Q : ℕ → ℕ) (W R : ℕ → ℕ → ℕ) (P : ℕ → ℕ → Prop)
    (ha : ∀ p ∈ A, 0 < p.1 ∧ p.1 < 2^p.2 ∧ odds p.1 p.2 = k)
    (hc : ∀ p ∈ A, ∀ z ∈ A, z.2 < p.2 → 1 ≤ C p)
    (ht : ∀ p ∈ A, stage p < H)
    (hu : ∀ p ∈ A, population L p - C p ≤
      W (stage p) (origin k (d (stage p)) (last p)))
    (hp : ∀ p ∈ A, C p < population L p → ∀ i ≤ stage p, P i (last p))
    (hq : ∀ i < H, 3^k ≤ 2^(depth d i)*Q i)
    (hr : ∀ i < H, Cap k (depth d i) (Q i) (P i) (R i)) :
    (∑ p ∈ A, (population L p-C p)) ≤
      ∑ i ∈ range H, ∑ j ∈ range (2^depth d i), R i j * inc d W i j := by
  let S := A.filter fun p => C p < population L p
  have sub : S ⊆ A := filter_subset _ _
  have hi : Set.InjOn last S :=
    separate S k L C (fun p h => ha p (sub h))
      (fun p h z hz => hc p (sub h) z (sub hz)) (fun _ h => (mem_filter.mp h).2)
  have hb (p : ℕ × ℕ) (h : p ∈ S) : last p < 3^k := by
    obtain ⟨_,hlt,hk⟩ := ha p (sub h)
    have hh := short_end p.2 p.1 hlt
    rw [hk] at hh
    exact hh
  let w := fun i p => inc d W i (origin k (depth d i) (last p))
  calc
    _ = ∑ p ∈ S, (population L p-C p) := by
      symm
      apply sum_subset sub
      intro p h hn
      have he : ¬ C p < population L p := fun e => hn (mem_filter.mpr ⟨h,e⟩)
      omega
    _ ≤ ∑ p ∈ S, ∑ i ∈ range H, if i ≤ stage p then w i p else 0 := by
      apply sum_le_sum
      intro p h
      have hlt := ht p (sub h)
      have he : (range H).filter (fun i => i ≤ stage p) = range (stage p+1) := by
        ext t
        simp only [mem_filter,mem_range]
        omega
      rw [← sum_filter,he]
      exact (hu p (sub h)).trans (rise d W k (last p) (stage p))
    _ = ∑ i ∈ range H, ∑ p ∈ S with i ≤ stage p, w i p := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      exact (sum_filter (fun p => i ≤ stage p) (w i)).symm
    _ ≤ _ := by
      apply sum_le_sum
      intro i h
      have hx := mem_range.mp h
      exact layer (S.filter (fun p => i ≤ stage p)) k (depth d i) (Q i)
        (inc d W i) (R i) (P i) (hi.mono (filter_subset _ _))
        (fun p h => hb p (mem_filter.mp h).1) (hq i hx)
        (fun p h => hp p (sub (mem_filter.mp h).1) (mem_filter.mp (mem_filter.mp h).1).2 i
          (mem_filter.mp h).2) (hr i hx)

#print axioms project
#print axioms layer
#print axioms rise
#print axioms layered
end
end CollatzConjecture.LayeredEndpointCharge
