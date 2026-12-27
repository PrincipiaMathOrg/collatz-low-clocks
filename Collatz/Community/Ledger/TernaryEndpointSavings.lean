import Collatz.Community.Ledger.PooledEndpointUnits

/-!
Discard disjoint ternary classes from the pooled C8 histogram using
C4's arbitrary inverse words. The resulting saving is uniform in the
binary window origin. No equidistribution or independence is needed.
-/
namespace CollatzConjecture.TernaryEndpointSavings
open Function Finset Q5InversePrefix PairedTerminalWindow EndpointCrowding
open PooledEndpointUnits
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section

/-- A hole is a pair of ternary depth and residue. -/
def Inside (c : ℕ × ℕ) (x : ℕ) := x ≡ c.2 [MOD 3^c.1]

def Apart (F : Finset (ℕ × ℕ)) :=
  ∀ c ∈ F, ∀ e ∈ F, ∀ x : ℕ, Inside c x → Inside e x → c=e

def Pays (k h : ℕ) (c : ℕ × ℕ) : Prop :=
  c=(1,0) ∨ (c.1 ≤ k ∧ 0 < c.1 ∧ ∃ w : List Bool,
    mul3 w = 3^c.1 ∧ Fits w c.2 ∧
    2^w.length * 6145^k ≤ mul3 w * (2^h*2048^k))

/-- The rejected classes depend only on the short representative.
Any nonempty fiber already excludes them, including its bottom lift. -/
theorem avoided {r h L k : ℕ} {c : ℕ × ℕ}
    (hk : 0 < k) (ho : odds r h=k) (ha : Pays k h c)
    (hp : (fiber r h L).Nonempty) : ¬Inside c (shortcutStep^[h] r) := by
  intro hx
  rcases ha with rfl|⟨hd,hm,w,hw,hf,hs⟩
  · exact unit (ho.symm ▸ hk) hx
  obtain ⟨n,hn⟩ := hp
  obtain ⟨_,he,hl,hno⟩ := mem_filter.mp hn
  let t := n/2^h
  have eq : r+2^h*t=n := by dsimp [t]; rw [←he,Nat.mod_add_div]
  have hn' : odds n h = k :=
    (by rw [←eq,odds_periodic r h t h le_rfl,ho])
  apply hno
  apply phase w n h c.2 hl _ hf
  · rw [hw,←eq,shortcutIterate_add_pow,slope_count,ho]
    have hv : 3^c.1 ∣ 3^k*t := dvd_mul_of_dvd_left (pow_dvd_pow 3 hd) t
    exact (Nat.ModEq.add_left _ (Nat.modEq_zero_iff_dvd.mpr hv)).trans
      (by simpa [Inside] using hx)
  · rwa [hn']
  · rw [hw]
    exact one_lt_pow₀ (by norm_num) hm.ne'

/-- Each ternary class removes at least a floor from each binary origin. -/
theorem removed (c : ℕ × ℕ) (u d Q : ℕ) :
    Q / 3^c.1 ≤ ((range Q).filter (fun t => Inside c (u+2^d*t))).card := by
  let M := 3^c.1
  have hp : 0<M := by unfold M; positivity
  have hc : Nat.Coprime M (2^d) :=
    ((show Nat.Coprime 3 2 by norm_num).pow_left _).pow_right _
  obtain ⟨b,hb,he⟩ := shift_exists (2^d) M (c.2+(M-1)*u) hp hc
  have h0 : u+2^d*b ≡ c.2 [MOD M] := by
    apply (he.add_left u).trans
    rw [show u+(c.2+(M-1)*u)=c.2+M*u by
      have heq : (M-1)*u+u=M*u := by rw [← Nat.succ_mul,show (M-1).succ=M by omega]
      omega]
    simp [Nat.ModEq,Nat.add_mod]
  rw [← card_range (Q / 3^c.1)]
  apply card_le_card_of_injOn (fun i => b+M*i)
  · intro i hi
    have hi' : i < Q/M := mem_range.mp hi
    have hl : M*(i+1) ≤ Q := by
      rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hp).mp hi'
    rw [mul_add,mul_one] at hl
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (show b+M*i < Q by omega),?_⟩
    change u+2^d*(b+M*i) ≡ c.2 [MOD M]
    rw [show u+2^d*(b+M*i)=u+2^d*b+M*(2^d*i) by ring]
    simpa only [add_zero] using h0.add
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right M (2^d*i)))
  · intro i _ j _ heq
    exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_left_cancel heq)

def allowed (F : Finset (ℕ × ℕ)) (u d Q : ℕ) :=
  (range Q).filter (fun t => ∀ c ∈ F, ¬Inside c (u+2^d*t))

def budget (F : Finset (ℕ × ℕ)) (Q : ℕ) := Q - ∑ c ∈ F, Q/3^c.1

theorem remainder {F : Finset (ℕ × ℕ)} (ha : Apart F) (u d Q : ℕ) :
    (allowed F u d Q).card ≤ budget F Q := by
  let R := fun c => (range Q).filter (fun t => Inside c (u+2^d*t))
  have hd : (↑F : Set (ℕ × ℕ)).PairwiseDisjoint R := by
    intro i hi j hj hne
    exact disjoint_left.mpr (fun t ht ht' =>
      hne (ha i hi j hj _ (mem_filter.mp ht).2 (mem_filter.mp ht').2))
  have hh : Disjoint (allowed F u d Q) (F.biUnion R) := by
    apply disjoint_left.mpr
    intro t ht hb
    obtain ⟨c,hc,he⟩ := mem_biUnion.mp hb
    exact (mem_filter.mp ht).2 c hc (mem_filter.mp he).2
  have hs : allowed F u d Q ∪ F.biUnion R ⊆ range Q := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · exact (mem_filter.mp h).1
    · obtain ⟨_,_,ht'⟩ := mem_biUnion.mp h
      exact (mem_filter.mp ht').1
  have hx := card_le_card hs
  rw [card_union_of_disjoint hh,card_biUnion hd,card_range] at hx
  have hy : (∑ c ∈ F, Q/3^c.1) ≤ ∑ c ∈ F, (R c).card :=
    sum_le_sum (fun c _ => removed c u d Q)
  unfold budget
  omega

/-- For each origin, charge the sum of excesses using only admissible
quotients. A disjoint family F can be as deep as the odd count. -/
theorem savings (A F : Finset (ℕ × ℕ)) (k d Q : ℕ)
    (L C s : ℕ × ℕ → ℕ) (U : ℕ → ℕ)
    (hk : 0 < k) (hq : 3^k ≤ 2^d*Q)
    (ha : ∀ p ∈ A, 0 < p.1 ∧ p.1 < 2^p.2 ∧ odds p.1 p.2 = k)
    (hc : ∀ p ∈ A, ∀ z ∈ A, z.2 < p.2 → 1 ≤ C p)
    (hs : ∀ p ∈ A, s p < 2^d ∧ 3^k*s p ≡ last p [MOD 2^d])
    (hu : ∀ p ∈ A, population L p - C p ≤ U (s p))
    (hf : Apart F) (hp : ∀ p ∈ A, ∀ c ∈ F, Pays k p.2 c) :
    (∑ p ∈ A, (population L p-C p)) ≤ budget F Q * ∑ j ∈ range (2^d), U j := by
  let S := A.filter fun p => C p < population L p
  have sub : S ⊆ A := filter_subset _ _
  have hi : Set.InjOn last S :=
    separate S k L C (fun p h => ha p (sub h))
      (fun p h z hz => hc p (sub h) z (sub hz)) (fun _ h => (mem_filter.mp h).2)
  let u := fun j => 3^k*j%2^d
  let q := fun p => last p/2^d
  have rep (p : ℕ × ℕ) (h : p ∈ S) :
      u (s p)+2^d*q p = last p := by
    have he : last p%2^d = 3^k*s p%2^d := (hs p (sub h)).2.symm
    unfold u q
    rw [←he,Nat.mod_add_div]
  have bound (j : ℕ) : (S.filter (fun p => s p = j)).card ≤ budget F Q := by
    apply le_trans _ (remainder hf (u j) d Q)
    apply card_le_card_of_injOn q
    · intro p h
      obtain ⟨hb,hj⟩ := mem_filter.mp h
      obtain ⟨_,hr,ho⟩ := ha p (sub hb)
      apply mem_filter.mpr
      constructor
      · apply mem_range.mpr
        apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:ℕ)^d)).mpr
        have he := short_end p.2 p.1 hr
        rw [ho] at he
        rw [mul_comm]
        exact he.trans_le hq
      · intro c hcf
        rw [←hj,rep p hb]
        have hpos : 0 < population L p := (Nat.zero_le _).trans_lt (mem_filter.mp hb).2
        exact avoided hk ho (hp p (sub hb) c hcf) (card_pos.mp hpos)
    · intro p h z hz he
      obtain ⟨hb,hj⟩ := mem_filter.mp h
      obtain ⟨ht,hj'⟩ := mem_filter.mp hz
      apply hi hb ht
      rw [←rep p hb,←rep z ht,hj,hj',he]
  have hmap : ∀ p ∈ S, s p ∈ range (2^d) := fun p h => mem_range.mpr (hs p (sub h)).1
  calc
    _ = ∑ p ∈ S, (population L p-C p) := by
      symm
      apply sum_subset sub
      intro p hp hnp
      have ht : ¬C p < population L p := fun e => hnp (mem_filter.mpr ⟨hp,e⟩)
      omega
    _ ≤ ∑ p ∈ S, U (s p) := sum_le_sum fun p h => hu p (sub h)
    _ = ∑ j ∈ range (2^d), ∑ p ∈ S with s p = j, U (s p) :=
      (sum_fiberwise_of_maps_to hmap (fun p => U (s p))).symm
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro j _
      calc
        _ = ∑ _p ∈ S.filter (fun p => s p = j), U j := by
          apply sum_congr rfl
          intro p h
          rw [(mem_filter.mp h).2]
        _ ≤ _ := by
          rw [sum_const,smul_eq_mul]
          exact Nat.mul_le_mul_right _ (bound j)

/-- Variable odd reverse runs followed in forward time by any number
of halvings. Their excluded class is always explicit. -/
theorem run_price {k h a b z : ℕ} (ha : 0 < a) (hak : a ≤ k)
    (hz : 3^a ∣ 2^b*z+1)
    (hg : 2^(b+a)*6145^k ≤ 3^a*(2^h*2048^k)) : Pays k h (a,z) := by
  let w := List.replicate b false ++ List.replicate a true
  have odd (j : ℕ) :
      mul3 (List.replicate j true) = 3^j ∧
      offset (List.replicate j true)+2^j = 3^j := by
    induction j with
    | zero => simp [mul3,offset]
    | succ j ih =>
      simp only [List.replicate_succ,mul3,offset,List.length_replicate,ih.1]
      rw [pow_succ,pow_succ]
      omega
  have all (i : ℕ) :
      mul3 (List.replicate i false ++ List.replicate a true) = 3^a ∧
      offset (List.replicate i false ++ List.replicate a true) + 2^a = 3^a := by
    induction i with
    | zero => simpa using odd a
    | succ i ih => simpa only [List.replicate_succ,List.cons_append,mul3,offset] using ih
  have hm : mul3 w = 3^a := (all b).1
  have he : offset w+2^a=3^a := (all b).2
  have hl : w.length = b+a := by simp [w]
  right
  refine ⟨hak,ha,w,hm,?_,?_⟩
  · change Fits w z
    rw [Fits,hm,hl]
    apply Nat.ModEq.add_right_cancel' (2^a)
    rw [he,show 2^(b+a)*z+2^a=2^a*(2^b*z+1) by rw [pow_add];ring]
    have hh := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hz (2^a))
    exact hh.trans (by simp [Nat.ModEq])
  · rwa [hl,hm]

/-- The unit exclusion and two opposite odd-inverse classes. -/
def three (a b : ℕ) : Finset (ℕ × ℕ) :=
  {(1,0),(a,3^a-1),(b,(3^b-1)/2)}

theorem double_residue (b : ℕ) : 2*((3^b-1)/2)+1=3^b := by
  have h : Odd ((3:ℕ)^b) := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow
  obtain ⟨u,hu⟩ := h
  omega

theorem three_apart {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : Apart (three a b) := by
  have h1 : 3 ∣ (3:ℕ)^a := dvd_pow_self _ ha.ne'
  have h2 : 3 ∣ (3:ℕ)^b := dvd_pow_self _ hb.ne'
  have r1 : (3^a-1)%3 = 2 := by
    have : 0 < (3:ℕ)^a := by positivity
    omega
  have r2 : ((3^b-1)/2)%3 = 1 := by
    have := double_residue b
    omega
  intro c hc e he x hcx hex
  have classify (p : ℕ × ℕ) (ht : p ∈ three a b) (hx : Inside p x) :
      (p=(1,0) ∧ x%3=0) ∨ (p=(a,3^a-1) ∧ x%3=2) ∨
      (p=(b,(3^b-1)/2) ∧ x%3=1) := by
    simp only [three,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl
    · exact Or.inl ⟨rfl,hx⟩
    · exact Or.inr (Or.inl ⟨rfl,Eq.trans (hx.of_dvd h1) r1⟩)
    · exact Or.inr (Or.inr ⟨rfl,Eq.trans (hx.of_dvd h2) r2⟩)
  have hc' := classify c hc hcx
  have he' := classify e he hex
  rcases hc' with ⟨rfl,hc⟩|⟨rfl,hc⟩|⟨rfl,hc⟩ <;>
    rcases he' with ⟨rfl,he⟩|⟨rfl,he⟩|⟨rfl,he⟩ <;> first | rfl | omega

theorem three_pays {a b k h : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hak : a ≤ k) (hbk : b ≤ k)
    (hu : 2^a*6145^k ≤ 3^a*(2^h*2048^k))
    (hv : 2^(1+b)*6145^k ≤ 3^b*(2^h*2048^k)) :
    ∀ c ∈ three a b, Pays k h c := by
  intro c hc
  simp only [three,mem_insert,mem_singleton] at hc
  rcases hc with rfl|rfl|rfl
  · exact Or.inl rfl
  · apply run_price (b:=0) ha hak
    · rw [pow_zero,one_mul,Nat.sub_add_cancel (by positivity : 0 < (3:ℕ)^a)]
    · simpa using hu
  · apply run_price (b:=1) hb hbk _ hv
    rw [pow_one,double_residue]

#print axioms avoided
#print axioms removed
#print axioms remainder
#print axioms savings
#print axioms run_price
#print axioms three_apart
#print axioms three_pays
end
end CollatzConjecture.TernaryEndpointSavings
