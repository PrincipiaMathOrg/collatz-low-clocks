import Collatz.Community.Ledger.WalletCriticalWordShare
import Collatz.Community.Ledger.WalletPaidDelayedIntervals

/-!
# Conditional masses of nonmerged words

At depth D take the uniform law on the low-bit words with no synchronous
affine agreement. The entries are their residue probabilities at every
level. Above D this extends the finite words by zeros, immaterial on
any fixed level as D grows. Any convergent subsequence has support
exactly the never-merged paths. No uniqueness of the limit is used.
-/

namespace CollatzConjecture.WalletLimit
open Filter Topology

abbrev Table := ℕ → ℕ → ℝ

def Converges (P : ℕ → Table) (f : ℕ → ℕ) (L : Table) : Prop :=
  ∀ e r, Tendsto (fun n => P (f n) e r) atTop (𝓝 (L e r))

/-- A single subsequence works for every level and every residue. -/
theorem compact (P : ℕ → Table) (h : ∀ D e r, P D e r ∈ Set.Icc (0:ℝ) 1) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ L, Converges P f L := by
  let Q : ℕ → ℕ → ℕ → Set.Icc (0:ℝ) 1 := fun D e r => ⟨P D e r, h D e r⟩
  obtain ⟨L,f,hf,lim⟩ := CompactSpace.tendsto_subseq Q
  refine ⟨f,hf,fun e r => (L e r).val, fun e r => ?_⟩
  exact (continuous_subtype_val.tendsto _).comp (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp lim e) r)

#print axioms compact
end CollatzConjecture.WalletLimit

namespace CollatzConjecture.WalletLimit
open Finset

noncomputable def mass (F : Finset ℕ) (e r : ℕ) : ℝ :=
  ((F.filter fun v => v % 2^e = r).card : ℝ) / (F.card : ℝ)

theorem mass_range (F : Finset ℕ) (e r : ℕ) : mass F e r ∈ Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le F _)) (Nat.cast_nonneg _)⟩

theorem mass_root (F : Finset ℕ) (h : F.Nonempty) : mass F 0 0 = 1 := by
  have ne : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr h).ne'
  simp [mass,Nat.mod_one,div_self ne]

private theorem mod_split (v : ℕ) {e r : ℕ} (hr : r < 2^e) :
    v % 2^e = r ↔ v % 2^(e+1) = r ∨ v % 2^(e+1) = r+2^e := by
  rw [pow_succ, ← Nat.mod_mod_of_dvd v (dvd_mul_right (2^e) 2)]
  have b := Nat.mod_lt v (show 0 < 2^e*2 by positivity)
  by_cases h : v % (2^e*2) < 2^e
  · rw [Nat.mod_eq_of_lt h]
    omega
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h),
      Nat.mod_eq_of_lt (show v % (2^e*2) - 2^e < 2^e by omega)]
  omega

theorem mass_split (F : Finset ℕ) {e r : ℕ} (hr : r < 2^e) :
    mass F e r = mass F (e+1) r + mass F (e+1) (r+2^e) := by
  let A := F.filter fun v => v % 2^(e+1) = r
  let B := F.filter fun v => v % 2^(e+1) = r+2^e
  have dis : Disjoint A B := by
    refine disjoint_left.mpr fun v ha hb => ?_
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    omega
  have split : (F.filter fun v => v % 2^e = r) = A ∪ B := by
    ext v
    simp only [mem_filter,mem_union,A,B,mod_split v hr,and_or_left]
  unfold mass
  rw [split,card_union_of_disjoint dis, Nat.cast_add,add_div]

theorem mass_level (F : Finset ℕ) (h : F.Nonempty) (e : ℕ) :
    ∑ r ∈ Finset.range (2^e), mass F e r = 1 := by
  have inside : ∀ v ∈ F, v % 2^e ∈ range (2^e) :=
    fun v _ => mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _))
  have ne : (F.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr h).ne'
  simpa only [sum_const, nsmul_eq_mul, mul_one_div, div_self ne, mass] using
    sum_fiberwise_of_maps_to inside (fun _ => 1/(F.card : ℝ))

#print axioms mass_range
#print axioms mass_root
#print axioms mass_split
#print axioms mass_level
end CollatzConjecture.WalletLimit

namespace CollatzConjecture.WalletLimit
open Filter Topology Finset
noncomputable section

def below (e r d : ℕ) := (range (2^d)).filter fun u => u % 2^e = r

/-- Any cylinder can be partitioned at any deeper common level. -/
theorem mass_refine (F : Finset ℕ) {e d : ℕ} (le : e ≤ d) (r : ℕ) :
    ∑ u ∈ below e r d, mass F d u = mass F e r := by
  have inside : ∀ v ∈ F.filter (fun v => v % 2^e = r), v % 2^d ∈ below e r d := by
    intro v hv
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos _)),
      (Nat.mod_mod_of_dvd v (pow_dvd_pow 2 le)).trans (mem_filter.mp hv).2⟩
  have z := sum_fiberwise_of_maps_to inside (fun _ => 1/(F.card : ℝ))
  refine Eq.trans (b:=∑ u ∈ below e r d, ∑ _v ∈ (F.filter fun v => v % 2^e = r).filter
    (fun v => v % 2^d = u), 1/(F.card : ℝ)) ?_ ?_
  · refine sum_congr rfl fun u hu => ?_
    have eq : ((F.filter fun v => v % 2^e = r).filter fun v => v % 2^d = u) =
        F.filter fun v => v % 2^d = u := by
      ext v
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,by
        rw [←Nat.mod_mod_of_dvd v (pow_dvd_pow 2 le),h.2]
        exact (mem_filter.mp hu).2⟩, h.2⟩⟩
    rw [eq]
    simp only [mass,sum_const,nsmul_eq_mul,mul_one_div]
  · rw [z]
    simp only [mass,sum_const,nsmul_eq_mul,mul_one_div]

structure Distribution (L : Table) : Prop where
  bounds : ∀ e r, L e r ∈ Set.Icc (0:ℝ) 1
  total : ∀ e, ∑ r ∈ range (2^e), L e r = 1
  refine_mass : ∀ {e d}, e ≤ d → ∀ r, ∑ u ∈ below e r d, L d u = L e r
  split : ∀ {e r}, r < 2^e → L e r = L (e+1) r + L (e+1) (r+2^e)

theorem finite_dist (F : Finset ℕ) (h : F.Nonempty) : Distribution (mass F) :=
  ⟨mass_range F,mass_level F h,mass_refine F,mass_split F⟩

theorem limit_dist {P : ℕ → Table} {f : ℕ → ℕ} {L : Table}
    (h : Converges P f L) (ok : ∀ n, Distribution (P n)) : Distribution L := by
  constructor
  · intro e r
    exact isClosed_Icc.mem_of_tendsto (h e r) (.of_forall fun n => (ok (f n)).bounds e r)
  · intro e
    have lim := tendsto_finsetSum (range (2^e)) (fun r _ => h e r)
    apply tendsto_nhds_unique lim
    exact tendsto_const_nhds.congr' (.of_forall fun n => ((ok (f n)).total e).symm)
  · intro e d le r
    have lim := tendsto_finsetSum (below e r d) (fun u _ => h d u)
    exact tendsto_nhds_unique lim ((h e r).congr'
      (.of_forall fun n => ((ok (f n)).refine_mass le r).symm))
  · intro e r hr
    exact tendsto_nhds_unique (h e r) (((h (e+1) r).add (h (e+1) (r+2^e))).congr'
      (.of_forall fun n => ((ok (f n)).split hr).symm))

/-- One compatible system of low-bit residues. -/
structure Path (x : ℕ → ℕ) : Prop where
  bound : ∀ d, x d < 2^d
  agrees : ∀ {e d}, e ≤ d → x d % 2^e = x e

/-- Support on the cylinder algebra. Each open neighborhood in the product
topology contains a whole positive cylinder of compatible paths. -/
def Support (L : Table) (x : ℕ → ℕ) : Prop :=
  Path x ∧ ∀ U ∈ 𝓝 x, ∃ d r : ℕ, r < 2^d ∧ 0 < L d r ∧
    ∀ y, Path y → y d = r → y ∈ U

theorem local_basis {x : ℕ → ℕ} (p : Path x) {U : Set (ℕ → ℕ)} (h : U ∈ 𝓝 x) :
    ∃ d, ∀ y, Path y → y d = x d → y ∈ U := by
  by_contra! no
  choose y py agree outside using no
  have lim : Tendsto y atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro e
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop e] with d hd
    exact ((py d).agrees hd).symm.trans (by rw [agree d,p.agrees hd]) |>.symm
  obtain ⟨n,hn⟩ := (lim.eventually h).exists
  exact outside n hn

theorem support_iff {x : ℕ → ℕ} {L : Table} (p : Path x) (law : Distribution L) :
    Support L x ↔ ∀ d, 0 < L d (x d) := by
  refine ⟨fun s e => ?_, fun h => ⟨p,fun U hU => ?_⟩⟩
  · have nh : {y : ℕ → ℕ | y e = x e} ∈ 𝓝 x :=
      (continuous_apply e).continuousAt.preimage_mem_nhds (isOpen_discrete {x e} |>.mem_nhds rfl)
    obtain ⟨d,r,_,pos,sub⟩ := s.2 _ nh
    let k := max e d
    have ed : e ≤ k := le_max_left _ _
    have dd : d ≤ k := le_max_right _ _
    rw [← law.refine_mass dd r] at pos
    obtain ⟨u,hu,pu⟩ : ∃ u ∈ below d r k, 0 < L k u := by
      by_contra! hn
      exact pos.not_ge (sum_nonpos hn)
    have b := mem_range.mp (mem_filter.mp hu).1
    have path : Path (fun i => u % 2^i) :=
      ⟨fun _ => Nat.mod_lt _ (by positivity),fun le => Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 le)⟩
    have v : u % 2^e = x e := sub _ path (mem_filter.mp hu).2
    rw [←law.refine_mass ed]
    exact pu.trans_le (single_le_sum (f:=L k) (fun i _ => (law.bounds k i).1)
      (mem_filter.mpr ⟨mem_range.mpr b,v⟩))
  · obtain ⟨d,sub⟩ := local_basis p hU
    exact ⟨d,x d,p.bound d,h d,sub⟩

end
end CollatzConjecture.WalletLimit

namespace CollatzConjecture.WalletLimit
open WalletPairedWords (Arm val)
open PairedWalk (Win)
open WalletPairedAll
open Finset Classical

noncomputable def failed (p q : Arm) (d : ℕ) :=
  (range (2^d)).filter fun v => ¬Win p q d v

private theorem win_tail (p q : Arm) (e r d w : ℕ) :
    Win p q (e+d) (r+2^e*w) ↔
      Win (tailArm p e r 1 odd_one) (tailArm q e r 1 odd_one) d w := by
  unfold Win
  apply forall_congr'
  intro n
  have eq : r+2^e*w+2^(e+d)*n = r+2^e*(w+2^d*n) := by rw [pow_add]; ring
  rw [eq,eval_prefix,eval_prefix,Nat.mul_one,Nat.add_comm e d,
    Function.iterate_add_apply,Function.iterate_add_apply]

theorem weight_card (p q : Arm) (e r d : ℕ) (hr : r < 2^e) :
    ((failed p q (e+d)).filter fun v => v % 2^e = r).card =
      (failed (tailArm p e r 1 odd_one) (tailArm q e r 1 odd_one) d).card := by
  symm
  apply card_bij (fun w _ => r+2^e*w)
  · intro w hw
    simp only [failed, mem_filter, mem_range] at hw ⊢
    refine ⟨⟨?_, mt (win_tail p q e r d w).mp hw.2⟩, ?_⟩
    · calc
        r+2^e*w < 2^e+2^e*w := Nat.add_lt_add_right hr _
        _ = 2^e*(w+1) := by ring
        _ ≤ 2^e*2^d := Nat.mul_le_mul_left _ hw.1
        _ = 2^(e+d) := (pow_add _ _ _).symm
    · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  · intro w _ x _ eq
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos e) (Nat.add_left_cancel eq)
  · intro v hv
    simp only [failed, mem_filter, mem_range] at hv
    have eq : r+2^e*(v/2^e)=v := by rw [←hv.2,Nat.mod_add_div]
    refine ⟨v/2^e,?_,eq⟩
    simp only [failed, mem_filter, mem_range]
    constructor
    · apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e)).mpr
      rw [Nat.mul_comm, ←pow_add]
      exact hv.1.1
    · rw [←win_tail,eq]
      exact hv.1.2

theorem closed (p q : Arm) (e r d : ℕ) (hr : r < 2^e) (win : Win p q e r) :
    mass (failed p q (e+d)) e r = 0 := by
  have empty : failed (tailArm p e r 1 odd_one) (tailArm q e r 1 odd_one) d = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    apply (mem_filter.mp hw).2
    intro n
    rw [eval_prefix,eval_prefix,Nat.mul_one,win]
  unfold mass
  rw [weight_card p q e r d hr,empty,card_empty,Nat.cast_zero,zero_div]

#print axioms weight_card
#print axioms closed
end CollatzConjecture.WalletLimit

namespace CollatzConjecture.WalletLimit
open Filter Topology Finset Classical
open WalletPairedWords (Arm val)
open PairedWalk (Win fraction)
open WalletPairedAll (Compatible tailArm eval_prefix compat_prefix)

noncomputable section

def conditional (p q : Arm) (D : ℕ) : Table := mass (failed p q D)

theorem fail_fraction (p q : Arm) (D : ℕ) :
    1 - fraction p q D = ((failed p q D).card : ℝ) / 2^D := by
  have eq : (PairedWalk.words p q D).card + (failed p q D).card = 2^D :=
    (card_filter_add_card_filter_not (s:=range (2^D)) (Win p q D)).trans (card_range _)
  have eq' : ((PairedWalk.words p q D).card : ℝ) + (failed p q D).card = 2^D :=
    by exact_mod_cast eq
  unfold fraction PairedWalk.count
  rw [sub_eq_iff_eq_add, ←add_div, add_comm _ ((PairedWalk.words p q D).card : ℝ), eq',
    div_self (by positivity)]

theorem finite_nonempty {p q : Arm} (diff : ¬ ∀ n, val p n = val q n)
    (law : WalletFairTail.Law (fraction p q)) (D : ℕ) : (failed p q D).Nonempty := by
  by_cases zero : D = 0
  · subst D
    exact ⟨0, by simpa [failed,Win] using diff⟩
  obtain ⟨a,_,ha,_,bound⟩ := law.1
  have pos := ha.trans_le (bound D (Nat.pos_of_ne_zero zero)).1
  rw [fail_fraction] at pos
  by_contra bad
  rw [not_nonempty_iff_eq_empty.mp bad] at pos
  simp at pos


/-- The lower constant is independent of the later word length. -/
theorem positive_floor {p q : Arm} (rel : Compatible p q)
    (diff : ¬ ∀ n, val p n = val q n) {e r : ℕ} (hr : r < 2^e)
    (live : ¬ Win p q e r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ D, e < D → δ ≤ conditional p q D e r := by
  let a := tailArm p e r 1 odd_one
  let b := tailArm q e r 1 odd_one
  have distinct : ¬∀ n, val a n = val b n := by
    intro eq
    apply live
    intro n
    simpa only [a,b,eval_prefix,Nat.mul_one] using eq n
  have hw := WalletFairTail.compatible rel diff
  have hv := WalletFairTail.compatible (compat_prefix e r 1 odd_one rel) distinct
  obtain ⟨δ,dp,h⟩ := WalletCriticalWordShare.relative hw hv e
  refine ⟨δ,dp,fun D hD => ?_⟩
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hD.le
  have z := h d (by omega)
  rw [fail_fraction, fail_fraction,pow_add] at z
  have pos : (0:ℝ) < (failed p q (e+d)).card :=
    by exact_mod_cast card_pos.mpr (finite_nonempty diff hw _)
  change δ ≤ mass _ e r
  unfold mass
  rw [weight_card _ _ e r d hr, le_div_iff₀ pos]
  field_simp at z
  simpa only [mul_comm, mul_left_comm, mul_assoc] using z

/-- Characterization for every convergent subsequence, with no uniqueness assumption. -/
theorem limit_positive {p q : Arm} (rel : Compatible p q)
    (diff : ¬ ∀ n, val p n = val q n) {f : ℕ → ℕ} {L : Table} (inc : StrictMono f)
    (lim : Converges (conditional p q) f L) {e r : ℕ} (hr : r < 2^e) :
    0 < L e r ↔ ¬ Win p q e r := by
  constructor
  · intro pos win
    apply pos.not_ge
    apply le_of_tendsto (lim e r)
    filter_upwards [eventually_ge_atTop e] with n hn
    obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (hn.trans (inc.id_le n))
    rw [hd]
    exact (closed p q e r d hr win).le
  · intro live
    obtain ⟨δ,pos,bound⟩ := positive_floor rel diff hr live
    apply pos.trans_le
    apply ge_of_tendsto (lim e r)
    filter_upwards [eventually_ge_atTop (e+1)] with n hn
    exact bound _ (hn.trans (inc.id_le n))

theorem distribution {p q : Arm} (rel : Compatible p q)
    (diff : ¬ ∀ n, val p n = val q n) (D : ℕ) : Distribution (conditional p q D) :=
  finite_dist _ (finite_nonempty diff (WalletFairTail.compatible rel diff) D)

theorem exact_support {p q : Arm} (rel : Compatible p q)
    (diff : ¬ ∀ n, val p n = val q n) {f : ℕ → ℕ} {L : Table} (inc : StrictMono f)
    (lim : Converges (conditional p q) f L) {x : ℕ → ℕ} :
    Support L x ↔ Path x ∧ ∀ e, ¬ Win p q e (x e) := by
  have law := limit_dist lim (distribution rel diff)
  constructor
  · intro s
    exact ⟨s.1,fun e => (limit_positive rel diff inc lim (s.1.bound e)).mp
      ((support_iff s.1 law).mp s e)⟩
  · rintro ⟨xok,h⟩
    exact (support_iff xok law).mpr fun e =>
      (limit_positive rel diff inc lim (xok.bound e)).mpr (h e)

theorem survivor_limit {p q : Arm} (rel : Compatible p q)
    (diff : ¬ ∀ n, val p n = val q n) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∃ L, Converges (conditional p q) f L ∧ Distribution L ∧
      (∀ e r, r < 2^e → (0 < L e r ↔ ¬ Win p q e r)) ∧
      (∀ x, Support L x ↔ Path x ∧ ∀ e, ¬ Win p q e (x e)) := by
  obtain ⟨f,inc,L,lim⟩ := compact (conditional p q) (fun D => mass_range _)
  exact ⟨f,inc,L,lim,limit_dist lim (distribution rel diff),
    fun _ _ hr => limit_positive rel diff inc lim hr,
    fun _ => exact_support rel diff inc lim⟩

#print axioms survivor_limit
#print axioms exact_support
#print axioms limit_positive
end
end CollatzConjecture.WalletLimit
