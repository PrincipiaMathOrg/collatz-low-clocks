import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.List.Rotate
import Collatz.Community.Ledger.SparseBallotKernel
import Collatz.Community.Ledger.SparseParityWords
import Collatz.Community.Ledger.SparseShare
import Collatz.Community.Ledger.TriplingSparseRowZero
import Collatz.Community.Ledger.Profile214GapThreeF6Fixed

/-! Cyclic rotations that keep a finite walk above its terminal height. -/
namespace CollatzConjecture.SparseBallot

open scoped BigOperators

noncomputable def eventWords (n : ℕ) (P : List Bool → Prop) : Finset (List Bool) := by
  classical
  exact (words n).filter P

@[simp] theorem mem_eventWords {n : ℕ} {P : List Bool → Prop} {s : List Bool} :
    s ∈ eventWords n P ↔ s.length=n ∧ P s := by
  classical
  simp [eventWords]

theorem Walk.mass_eventWords (w : Walk) (n : ℕ) (P : List Bool → Prop) :
    w.mass n P=∑ s ∈ eventWords n P, w.weight s := by
  classical
  simp [Walk.mass,eventWords,Finset.sum_filter]

theorem Walk.mass_same_count (w : Walk) (n k : ℕ) (P : List Bool → Prop)
    (hc : ∀ s ∈ eventWords n P, s.count true=k) :
    w.mass n P=((eventWords n P).card:ℝ)*w.p^k*(1-w.p)^(n-k) := by
  rw [w.mass_eventWords]
  calc
    _ = ∑ _ ∈ eventWords n P, w.p^k*(1-w.p)^(n-k) := by
      apply Finset.sum_congr rfl
      intro s hs
      rw [w.weight_count,hc s hs,(mem_eventWords.mp hs).1]
    _ = _ := by simp [mul_assoc]

namespace Walk

def AboveEndpoint (w : Walk) (s : List Bool) : Prop :=
  ∀ j ≤ s.length, w.displacement s ≤ w.displacement (s.take j)

theorem exists_rotation_above_endpoint (w : Walk) (s : List Bool) (endpt : w.displacement s ≤ 0) :
    ∃ i ≤ s.length, w.AboveEndpoint (s.rotate i) := by
  have nonempty : (Finset.range (s.length+1)).Nonempty :=
    ⟨0,Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩
  obtain ⟨i,hi,minimal⟩ := (Finset.range (s.length+1)).exists_min_image
    (fun j => w.displacement (s.take j)) nonempty
  have ile : i ≤ s.length := by have h := Finset.mem_range.mp hi; omega
  have min_le (j : ℕ) (hj : j ≤ s.length) :
      w.displacement (s.take i) ≤ w.displacement (s.take j) :=
    minimal j (Finset.mem_range.mpr (by omega))
  refine ⟨i,ile,?_⟩
  let front := s.take i
  let back := s.drop i
  have flen : front.length=i := by simp [front,Nat.min_eq_left ile]
  have blen : back.length=s.length-i := List.length_drop
  have together : front++back=s := List.take_append_drop ..
  have rotate : s.rotate i=back++front := List.rotate_eq_drop_append_take ile
  have rotate_sum : w.displacement (s.rotate i)=w.displacement s := by
    rw [rotate,w.displacement_append, add_comm,←w.displacement_append,together]
  intro j hj
  have jlen : j ≤ s.length := by simpa using hj
  rw [rotate_sum,rotate]
  by_cases small : j ≤ back.length
  · rw [List.take_append_of_le_length small]
    have ij : i+j ≤ s.length := by omega
    have pref : s.take (i+j)=front++back.take j := List.take_add
    have increase := min_le (i+j) ij
    rw [pref,w.displacement_append] at increase
    change w.displacement front ≤ w.displacement front+w.displacement (back.take j) at increase
    linarith
  · have ge : back.length ≤ j := by omega
    have split_take : (back++front).take j=back++front.take (j-back.length) := by
      conv_lhs => rw [show j=back.length+(j-back.length) by omega]
      rw [List.take_add,List.take_append_of_le_length (le_rfl : back.length ≤ back.length),
        List.take_length,List.drop_append_of_le_length (le_rfl : back.length ≤ back.length),
        List.drop_length,List.nil_append]
    rw [split_take,w.displacement_append]
    have rem : j-back.length ≤ i := by omega
    have form : front.take (j-back.length)=s.take (j-back.length) := by
      simp [front,List.take_take,Nat.min_eq_left rem]
    rw [form]
    have best := min_le (j-back.length) (by omega)
    have all := w.displacement_append front back
    rw [together] at all
    change w.displacement front ≤ w.displacement (s.take (j-back.length)) at best
    linarith

theorem rotate_count (w : Walk) (n k : ℕ)
    (lower : ∀ s ∈ words n, s.count true=k → w.displacement s ≤ 0) :
    n.choose k ≤ (n+1)*(eventWords n (fun s => s.count true=k ∧ w.AboveEndpoint s)).card := by
  classical
  let F := (words n).filter (fun s => s.count true=k)
  let G := eventWords n (fun s => s.count true=k ∧ w.AboveEndpoint s)
  have pick (s : List Bool) (hs : s ∈ F) : ∃ i ≤ n, w.AboveEndpoint (s.rotate i) := by
    obtain ⟨hw,hc⟩ := Finset.mem_filter.mp hs
    obtain ⟨i,ile,good⟩ := w.exists_rotation_above_endpoint s (lower s hw hc)
    exact ⟨i,by rwa [mem_words.mp hw] at ile,good⟩
  choose! index index_le index_good using pick
  have card := Finset.card_le_card_of_injOn (fun s => (index s,s.rotate (index s)))
    (s := F) (t := Finset.range (n+1) ×ˢ G) (by
      intro s hs
      obtain ⟨hw,hc⟩ := Finset.mem_filter.mp hs
      have length := mem_words.mp hw
      change (index s,s.rotate (index s)) ∈ Finset.range (n+1) ×ˢ G
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (index_le s hs)),?_⟩
      apply mem_eventWords.mpr
      refine ⟨by simpa using length,?_,index_good s hs⟩
      have ile : index s ≤ s.length := by rw [length]; exact index_le s hs
      have counts := List.count_append (a := true) (l₁ := s.take (index s)) (l₂ := s.drop (index s))
      rw [List.take_append_drop] at counts
      change (s.rotate (index s)).count true=k
      rw [List.rotate_eq_drop_append_take ile,List.count_append,add_comm,←counts,hc]) (by
      intro s hs t ht eq
      have si := index_le s hs
      have sz := mem_words.mp (Finset.mem_filter.mp hs).1
      have tz := mem_words.mp (Finset.mem_filter.mp ht).1
      have ind : index s=index t := congrArg Prod.fst eq
      have val : s.rotate (index s)=t.rotate (index t) := congrArg Prod.snd eq
      rw [←ind] at val
      have rewind := congrArg (fun a => a.rotate (n-index s)) val
      change (s.rotate (index s)).rotate (n-index s)=(t.rotate (index s)).rotate (n-index s) at rewind
      have rs : s.rotate n=s := by rw [←sz,List.rotate_length]
      have rt : t.rotate n=t := by rw [←tz,List.rotate_length]
      rwa [List.rotate_rotate,List.rotate_rotate,Nat.add_sub_of_le si,rs,rt] at rewind)
  simpa only [F,G,Finset.card_product,Finset.card_range,card_count_true] using card

end Walk

theorem bernoulli_rotation_mass_lower (p : ℝ) (hp : 0 < p) (h1 : p < 1) (D : ℝ) :
    ∃ c > 0, ∀ n k : ℕ, 0 < k → k < n → |(k:ℝ)-p*n| ≤ D → (k:ℝ)-p*n ≤ 0 →
      let w := bernoulli p hp h1
      c/(Real.sqrt ((n:ℝ)+1)*((n:ℝ)+1)) ≤ 
        w.mass n (fun s => s.count true=k ∧ w.AboveEndpoint s) := by
  obtain ⟨c,cp,bin⟩ := binomial_lower p hp h1 D
  refine ⟨c,cp,?_⟩
  intro n k kp kn close endpt
  let w := bernoulli p hp h1
  let P := fun s : List Bool => s.count true=k ∧ w.AboveEndpoint s
  change c/(Real.sqrt ((n:ℝ)+1)*((n:ℝ)+1)) ≤ w.mass n P
  rw [←div_div]
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
  rw [w.mass_same_count n k P (fun s hs => (mem_eventWords.mp hs).2.1)]
  apply (bin n k kp kn close).trans
  have rot := w.rotate_count n k (by
    intro s hs hc
    change (bernoulli p hp h1).displacement s ≤ 0
    rwa [bernoulli_displacement,mem_words.mp hs,hc])
  have cast : (n.choose k:ℝ) ≤ ((n:ℝ)+1)*((eventWords n P).card:ℝ) := by exact_mod_cast rot
  have factor := mul_le_mul_of_nonneg_right cast (show 0 ≤ p^k*(1-p)^(n-k) by positivity)
  unfold binomial
  change (n.choose k:ℝ)*p^k*(1-p)^(n-k) ≤ 
    ((eventWords n P).card:ℝ)*p^k*(1-p)^(n-k)*((n:ℝ)+1)
  nlinarith

#print axioms Walk.rotate_count
#print axioms bernoulli_rotation_mass_lower

end CollatzConjecture.SparseBallot

/-! From a weighted ballot estimate to counts of binary words with a fixed prefix. -/
namespace CollatzConjecture.SparseBallot

open scoped BigOperators

noncomputable def growth (p : ℝ) : ℝ :=
  Real.exp (-(p*Real.log p+(1-p)*Real.log (1-p)))

noncomputable def rate (p : ℝ) : ℝ := Real.log p-Real.log (1-p)

theorem growth_gt_one {p : ℝ} (hp : 0 < p) (h1 : p < 1) : 1 < growth p := by
  unfold growth
  apply Real.one_lt_exp_iff.mpr
  exact neg_pos.mpr (add_neg (mul_neg_of_pos_of_neg hp (Real.log_neg hp h1))
    (mul_neg_of_pos_of_neg (sub_pos.mpr h1) (Real.log_neg (sub_pos.mpr h1) (by linarith))))

theorem rate_pos {p : ℝ} (half : (1/2:ℝ) < p) (h1 : p < 1) : 0 < rate p := by
  unfold rate
  have pp : p ∈ Set.Ioi (0:ℝ) := show 0 < p by linarith
  have closer : 1-p < p := by linarith
  exact sub_pos.mpr (Real.strictMonoOn_log (sub_pos.mpr h1) pp closer)

theorem weight_times_growth (p : ℝ) (hp : 0 < p) (h1 : p < 1) (s : List Bool) :
    let w := bernoulli p hp h1
    w.weight s*(growth p)^s.length=Real.exp (rate p*w.displacement s) := by
  dsimp only
  rw [Walk.weight_count,bernoulli_displacement]
  change p^(s.count true)*(1-p)^(s.length-s.count true)*(growth p)^s.length=_
  have eq (a : ℝ) (ap : 0 < a) (n : ℕ) : a^n=Real.exp ((n:ℝ)*Real.log a) := by
    rw [Real.exp_nat_mul,Real.exp_log ap]
  rw [eq p hp,eq (1-p) (sub_pos.mpr h1),growth,←Real.exp_nat_mul,
    ←Real.exp_add,←Real.exp_add,Nat.cast_sub List.count_le_length,rate]
  congr 1
  ring

theorem weight_le_power (p : ℝ) (hp : 0 < p) (h1 : p < 1) (half : (1/2:ℝ) ≤ p) (s : List Bool) :
    (bernoulli p hp h1).weight s ≤ p^s.length := by
  let w := bernoulli p hp h1
  change w.weight s ≤ p^s.length
  induction s with
  | nil => simp
  | cons b s ih =>
    have b0 : 0 ≤ w.bitWeight b := by
      cases b <;> simp [w,Walk.bitWeight,bernoulli,hp.le,h1.le]
    have b1 : w.bitWeight b ≤ p := by
      cases b
      · change 1-p ≤ p
        linarith
      · exact le_rfl
    rw [Walk.weight_cons,List.length_cons,pow_succ,mul_comm (p^s.length) p]
    exact mul_le_mul b1 ih (w.weight_nonneg _) hp.le

theorem card_from_mass (p : ℝ) (hp : 0 < p) (h1 : p < 1) (n k : ℕ) (P : List Bool → Prop)
    (count : ∀ s ∈ eventWords n P, s.count true=k) :
    ((eventWords n P).card:ℝ)=
      (bernoulli p hp h1).mass n P*(growth p)^n*Real.exp (-(rate p*((k:ℝ)-p*n))) := by
  let w := bernoulli p hp h1
  change _ = w.mass n P*growth p^n*_
  rw [w.mass_eventWords,Finset.sum_mul,Finset.sum_mul]
  symm
  calc
    _ = ∑ _ ∈ eventWords n P, (1:ℝ) := by
      apply Finset.sum_congr rfl
      intro s hs
      have len := (mem_eventWords.mp hs).1
      have gain := weight_times_growth p hp h1 s
      change w.weight s*(growth p)^s.length=_ at gain
      rw [bernoulli_displacement,len,count s hs] at gain
      rw [gain,←Real.exp_add,add_neg_cancel,Real.exp_zero]
    _ = _ := by simp

private theorem sum_decay_bounded {r : ℝ} (rp : 0 < r) :
    ∃ C > 0, ∀ (K : Finset ℕ) (a : ℝ), (∀ k ∈ K, 0 ≤ a+k) →
      ∑ k ∈ K, (a+k+1)*Real.exp (-r*(a+k)) ≤ C := by
  let b := Real.exp (-r/2)
  let F := 1+2/r
  have bp : 0 < b := Real.exp_pos _
  have b1 : b < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have Fp : 0 < F := by dsimp [F]; positivity
  have geom : Summable (fun j : ℕ => b^j) := summable_geometric_of_lt_one bp.le b1
  refine ⟨F*(1-b)⁻¹,by positivity,?_⟩
  intro K a good
  by_cases hn : K.Nonempty
  · let m := K.min' hn
    have mm : m ∈ K := K.min'_mem hn
    have am : 0 ≤ a+m := good m mm
    have min_le (k : ℕ) (hk : k ∈ K) : m ≤ k := K.min'_le k hk
    have inj : Set.InjOn (fun k : ℕ => k-m) ↑K := by
      intro j hj k hk eq
      have hjm := min_le j hj
      have hkm := min_le k hk
      change j-m=k-m at eq
      omega
    calc
      _ ≤ ∑ k ∈ K, F*b^(k-m) := by
        apply Finset.sum_le_sum
        intro k hk
        let y := a+(k:ℝ)
        have y0 : 0 ≤ y := good k hk
        have dist : ((k-m:ℕ):ℝ) ≤ y := by rw [Nat.cast_sub (min_le k hk)]; dsimp [y]; linarith
        have poly : y+1 ≤ F*Real.exp (r*y/2) := by
          have lin : y+1 ≤ F*(1+r*y/2) := by
            dsimp [F]
            rw [show (1+2/r)*(1+r*y/2)=y+1+(2/r+r*y/2) by field_simp; ring]
            exact le_add_of_nonneg_right (by positivity)
          apply lin.trans
          exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (r*y/2)]) Fp.le
        have dec := mul_le_mul_of_nonneg_right poly (Real.exp_pos (-r*y)).le
        change (y+1)*Real.exp (-r*y) ≤ F*b^(k-m)
        apply dec.trans
        rw [mul_assoc,←Real.exp_add,show b=Real.exp (-r/2) from rfl,←Real.exp_nat_mul]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) Fp.le
        have dis := mul_le_mul_of_nonneg_left dist rp.le
        nlinarith
      _ = F*∑ j ∈ K.image (fun k => k-m), b^j := by rw [Finset.sum_image inj,Finset.mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ Fp.le
        rw [←tsum_geometric_of_lt_one bp.le b1]
        exact geom.sum_le_tsum _ (fun _ _ => by positivity)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,Finset.sum_empty]
    exact mul_nonneg Fp.le (inv_nonneg.mpr (sub_nonneg.mpr b1.le))

theorem good_self_endpoint (w : Walk) (x : ℝ) {s : List Bool} (g : w.Good x s) :
    0 ≤ x+w.displacement s := by
  simpa using (w.good_iff_take x s).mp g s.length le_rfl

/-- The unweighted count of words staying nonnegative from a specified initial height. -/
theorem good_word_count (p : ℝ) (half : (1/2:ℝ) < p) (h1 : p < 1) :
    ∃ C > 0, ∀ (n : ℕ) (x : ℝ), 0 ≤ x →
      let w := bernoulli p (by linarith) h1
      ((eventWords n (w.Good x)).card:ℝ) ≤ 
        C*(x+1)*(growth p)^n*Real.exp (rate p*x)/(Real.sqrt ((n:ℝ)+1))^3 := by
  have hp : 0 < p := by linarith
  let w := bernoulli p hp h1
  obtain ⟨C,Cp,kernel⟩ := ballot_kernel p hp h1
  obtain ⟨M,Mp,decay⟩ := sum_decay_bounded (rate_pos half h1)
  refine ⟨C*M,by positivity,?_⟩
  intro n x hx
  classical
  change ((eventWords n (w.Good x)).card:ℝ) ≤ _
  let y := fun k : ℕ => x+(k:ℝ)-p*n
  let K := (Finset.range (n+1)).filter (fun k => 0 ≤ y k)
  let L := (Real.sqrt ((n:ℝ)+1))^3
  have Lp : 0 < L := by dsimp [L]; positivity
  have end_nonneg (k : ℕ) (hk : k ∈ K) : 0 ≤ y k := (Finset.mem_filter.mp hk).2
  have maps : (eventWords n (w.Good x) : Set (List Bool)).MapsTo (List.count true) ↑K := by
    intro s hs
    obtain ⟨len,good⟩ := mem_eventWords.mp hs
    have steps := List.count_le_length (a := true) (l := s)
    have endpos := good_self_endpoint w x good
    change 0 ≤ x+(bernoulli p hp h1).displacement s at endpos
    rw [bernoulli_displacement,len,←add_sub_assoc] at endpos
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),endpos⟩
  have fibers (k : ℕ) : ((eventWords n (w.Good x)).filter (fun s => s.count true=k))=
      eventWords n (fun s => w.Good x s ∧ s.count true=k) := by
    ext s
    simp only [Finset.mem_filter,mem_eventWords]
    tauto
  have card : ((eventWords n (w.Good x)).card:ℝ)=
      ∑ k ∈ K, ((eventWords n (fun s => w.Good x s ∧ s.count true=k)).card:ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise maps,Nat.cast_sum]
    simp_rw [fibers]
  have bound (k : ℕ) (hk : k ∈ K) :
      ((eventWords n (fun s => w.Good x s ∧ s.count true=k)).card:ℝ) ≤ 
        (C*(x+1)*growth p^n*Real.exp (rate p*x)/L)*((y k+1)*Real.exp (-rate p*y k)) := by
    have probability : w.mass n (fun s => w.Good x s ∧ s.count true=k) ≤ C*(x+1)*(y k+1)/L := by
      have eq := w.mass_congr n (P := fun s => w.Good x s ∧ s.count true=k)
          (Q := fun s => w.Good x s ∧ x+w.displacement s=y k) (by
        intro s hs
        have len := mem_words.mp hs
        change w.Good x s ∧ s.count true=k ↔ w.Good x s ∧ x+(bernoulli p hp h1).displacement s=y k
        rw [bernoulli_displacement,len]
        change (w.Good x s ∧ s.count true=k) ↔ (w.Good x s ∧ x+((s.count true:ℝ)-p*n)=x+k-p*n)
        apply and_congr_right
        intro _
        constructor
        · intro e
          rw [e]
          ring
        · intro e
          have e' : (s.count true:ℝ)=k := by linarith
          exact_mod_cast e')
      rw [eq]
      exact kernel n x (y k) hx (end_nonneg k hk)
    rw [card_from_mass p hp h1 n k _ (fun _ hs => (mem_eventWords.mp hs).2.2)]
    have num := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right probability
        (show 0 ≤ growth p^n by unfold growth; positivity))
      (show 0 ≤ Real.exp (-(rate p*((k:ℝ)-p*n))) by positivity)
    apply num.trans
    have shape : -(rate p*((k:ℝ)-p*n))=rate p*x+(-rate p*y k) := by dsimp [y]; ring
    rw [shape,Real.exp_add]
    exact le_of_eq (by ring)
  rw [card]
  apply (Finset.sum_le_sum bound).trans
  rw [←Finset.mul_sum]
  have tail := decay K (x-p*n) (by
    intro k hk
    have pos := end_nonneg k hk
    dsimp [y] at pos
    linarith)
  have equal :
      (∑ k ∈ K, (y k+1)*Real.exp (-rate p*y k))=
        ∑ k ∈ K, (x-p*n+k+1)*Real.exp (-rate p*(x-p*n+k)) := by
    apply Finset.sum_congr rfl
    intro k hk
    dsimp [y]
    ring_nf
  rw [←equal] at tail
  have coeff : 0 ≤ C*(x+1)*growth p^n*Real.exp (rate p*x)/L := by
    have gp : 0 ≤ growth p := le_trans zero_le_one (growth_gt_one hp h1).le
    positivity
  have t := mul_le_mul_of_nonneg_left tail coeff
  apply t.trans
  change C*(x+1)*growth p^n*Real.exp (rate p*x)/L*M ≤ 
    C*M*(x+1)*growth p^n*Real.exp (rate p*x)/L
  exact le_of_eq (by ring)

/-- Uniform counting bound with a prescribed prefix, retaining that prefix's biased weight. -/
theorem good_prefix_count (p : ℝ) (half : (1/2:ℝ) < p) (h1 : p < 1) :
    ∃ C > 0, ∀ (n : ℕ) (v : List Bool),
      let w := bernoulli p (by linarith) h1
      ((eventWords (v.length+n) (fun s => w.Good p s ∧ s.take v.length=v)).card:ℝ) ≤ 
        C*((v.length:ℝ)+1)*w.weight v*(growth p)^(v.length+n)/(Real.sqrt ((n:ℝ)+1))^3 := by
  have hp : 0 < p := by linarith
  let w := bernoulli p hp h1
  obtain ⟨C,Cp,bound⟩ := good_word_count p half h1
  refine ⟨2*C*Real.exp (rate p*p),by positivity,?_⟩
  intro n v
  let h := v.length
  let x := p+w.displacement v
  let F := eventWords (h+n) (fun s => w.Good p s ∧ s.take h=v)
  change (F.card:ℝ) ≤ _
  have split (s : List Bool) (hs : s ∈ F) : s=v++s.drop h := by
    have eq := (mem_eventWords.mp hs).2.2
    rw [←eq,List.take_append_drop]
  have posGrowth := zero_lt_one.trans (growth_gt_one hp h1)
  by_cases good : w.Good p v
  · have nonneg : 0 ≤ x := good_self_endpoint w p good
    have compare : F.card ≤ (eventWords n (w.Good x)).card := by
      apply Finset.card_le_card_of_injOn (fun s => s.drop h)
      · intro s hs
        have facts := mem_eventWords.mp hs
        have hl : (s.drop h).length=n := by rw [List.length_drop,facts.1]; omega
        have part : w.Good p (v++s.drop h) := (split s hs) ▸ facts.2.1
        exact mem_eventWords.mpr ⟨hl,((w.good_append p v (s.drop h)).mp part).2⟩
      · intro s hs t ht eq
        change s.drop h=t.drop h at eq
        rw [split s hs,split t ht,eq]
    have cast : (F.card:ℝ) ≤ (eventWords n (w.Good x)).card := by exact_mod_cast compare
    apply cast.trans
    apply (bound n x nonneg).trans
    have size : x+1 ≤ 2*((h:ℝ)+1) := by
      dsimp [x,h]
      have cc : (v.count true:ℝ) ≤ v.length := by exact_mod_cast List.count_le_length (a:=true) (l:=v)
      change p+(bernoulli p hp h1).displacement v+1 ≤ _
      rw [bernoulli_displacement]
      nlinarith [show 0 ≤ p*(v.length:ℝ) by positivity]
    have scale : growth p^n*Real.exp (rate p*x)=
        Real.exp (rate p*p)*w.weight v*growth p^(h+n) := by
      have eq := weight_times_growth p hp h1 v
      change w.weight v*growth p^h=Real.exp (rate p*w.displacement v) at eq
      rw [pow_add,show Real.exp (rate p*p)*w.weight v*(growth p^h*growth p^n)=
         Real.exp (rate p*p)*(w.weight v*growth p^h)*growth p^n by ring,eq]
      dsimp [x]
      rw [mul_add,Real.exp_add]
      ring
    rw [show C*(x+1)*growth p^n*Real.exp (rate p*x)=
        C*(x+1)*(growth p^n*Real.exp (rate p*x)) by ring,scale]
    have compare := mul_le_mul_of_nonneg_right size
      (show 0 ≤ C*(Real.exp (rate p*p)*w.weight v*growth p^(h+n)) by
        have wp := w.weight_nonneg v
        positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    change C*(x+1)*(Real.exp (rate p*p)*w.weight v*growth p^(h+n)) ≤ 
      2*C*Real.exp (rate p*p)*((h:ℝ)+1)*w.weight v*growth p^(h+n)
    nlinarith
  · have empty : F=∅ := Finset.eq_empty_iff_forall_notMem.mpr (by
      intro s hs
      have part : w.Good p (v++s.drop h) := (split s hs) ▸ (mem_eventWords.mp hs).2.1
      exact good ((w.good_append p v (s.drop h)).mp part).1)
    rw [empty]
    simp only [Finset.card_empty,Nat.cast_zero]
    have wp := w.weight_nonneg v
    positivity

#print axioms weight_times_growth
#print axioms good_word_count
#print axioms good_prefix_count

end CollatzConjecture.SparseBallot

/-! A denominator estimate from live sources on the literal registry row zero. -/
namespace CollatzConjecture.SparseBallot

set_option maxHeartbeats 600000
set_option maxRecDepth 3000

open Function
open TriplingMersenneSupport (S)
open FullHorizonOccupancy (Live)

noncomputable def oddsBias : ℝ := Real.log 2/Real.log 3

theorem oddsBias_half : (1/2:ℝ) < oddsBias := by
  have lp : 0 < Real.log (3:ℝ) := Real.log_pos (by norm_num)
  have cmp : Real.log (3:ℝ) < Real.log ((2:ℝ)^2) :=
    Real.strictMonoOn_log (by exact (by norm_num : (0:ℝ) < 3))
      (by exact (by norm_num : (0:ℝ) < 2^2)) (by norm_num)
  rw [Real.log_pow] at cmp
  norm_num at cmp
  unfold oddsBias
  rw [lt_div_iff₀ lp]
  linarith

theorem oddsBias_two_thirds : oddsBias < (2/3:ℝ) := by
  have lp : 0 < Real.log (3:ℝ) := Real.log_pos (by norm_num)
  have cmp : Real.log ((2:ℝ)^3) < Real.log ((3:ℝ)^2) :=
    Real.strictMonoOn_log (by exact (by norm_num : (0:ℝ) < 2^3))
      (by exact (by norm_num : (0:ℝ) < 3^2)) (by norm_num)
  rw [Real.log_pow,Real.log_pow] at cmp
  norm_num at cmp
  unfold oddsBias
  rw [div_lt_iff₀ lp]
  linarith

theorem oddsBias_pos : 0 < oddsBias := by linarith [oddsBias_half]
theorem oddsBias_lt_one : oddsBias < 1 := by linarith [oddsBias_two_thirds]

noncomputable def originalWalk : Walk := bernoulli oddsBias oddsBias_pos oddsBias_lt_one

theorem original_displacement (w : List Bool) :
    originalWalk.displacement w=(w.count true:ℝ)-oddsBias*w.length :=
  bernoulli_displacement oddsBias oddsBias_pos oddsBias_lt_one w

theorem bias_log_three : oddsBias*Real.log 3=Real.log 2 := by
  unfold oddsBias
  have lp : 0 < Real.log (3:ℝ) := Real.log_pos (by norm_num)
  field_simp

theorem exponent_of_bias {i k b : ℕ} (h : oddsBias*i+b ≤ k) : 2^i*3^b ≤ 3^k := by
  have lp : 0 < Real.log (3:ℝ) := Real.log_pos (by norm_num)
  have mult := mul_le_mul_of_nonneg_right h lp.le
  have form : (oddsBias*(i:ℝ)+b)*Real.log 3=(i:ℝ)*Real.log 2+(b:ℝ)*Real.log 3 := by
    rw [show (oddsBias*(i:ℝ)+b)*Real.log 3=
        (i:ℝ)*(oddsBias*Real.log 3)+(b:ℝ)*Real.log 3 by ring,bias_log_three]
  rw [form] at mult
  have exp := Real.exp_le_exp.mpr mult
  rw [Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0:ℝ) < 2),Real.exp_log (by norm_num : (0:ℝ) < 3)] at exp
  exact_mod_cast exp

theorem bias_of_live_exponent {i k : ℕ} (h : 2^i < 2*3^k) :
    0 ≤ oddsBias+(k:ℝ)-oddsBias*i := by
  have lp : 0 < Real.log (3:ℝ) := Real.log_pos (by norm_num)
  have hR : (2:ℝ)^i < 2*(3:ℝ)^k := by exact_mod_cast h
  have loglt := Real.strictMonoOn_log (show (2:ℝ)^i ∈ Set.Ioi 0 from by
      change 0 < (2:ℝ)^i
      positivity) (show 2*(3:ℝ)^k ∈ Set.Ioi 0 from by
      change 0 < 2*(3:ℝ)^k
      positivity) hR
  rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity : (3:ℝ)^k≠0),
    Real.log_pow,Real.log_pow] at loglt
  simp only [←bias_log_three] at loglt
  apply le_of_lt
  apply pos_of_mul_pos_left _ lp.le
  nlinarith only [loglt]

noncomputable def sparseParents (Y : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 Y).filter S

@[simp] theorem mem_sparseParents {Y B : ℕ} :
    B ∈ sparseParents Y ↔ 1 ≤ B ∧ B ≤ Y ∧ S B := by
  classical
  simp only [sparseParents,Finset.mem_filter,Finset.mem_Icc]
  tauto

noncomputable def countScale (l : ℕ) : ℝ :=
  growth oddsBias^l / (Real.sqrt ((l:ℝ)+1))^3

theorem countScale_pos (l : ℕ) : 0 < countScale l := by
  unfold countScale growth
  positivity

private def rowPrefix : List Bool := [true,true,true,false,true,true]++List.replicate 26 true

private theorem rowPrefix_length : rowPrefix.length=32 := by decide +kernel
private theorem rowPrefix_count : rowPrefix.count true=31 := by decide +kernel

private theorem rowPrefix_good : originalWalk.Good 0 rowPrefix := by
  apply (originalWalk.good_iff_take 0 rowPrefix).mpr
  intro j hj
  rw [rowPrefix_length] at hj
  have finite : ∀ j : Fin 33, 2*(j:ℕ) ≤ 3*((rowPrefix.take j).count true) := by decide +kernel
  have count := finite ⟨j,by omega⟩
  have cast : 2*(j:ℝ) ≤ 3*((rowPrefix.take j).count true:ℝ) := by exact_mod_cast count
  rw [zero_add,original_displacement,List.length_take,rowPrefix_length,Nat.min_eq_left hj]
  have p := oddsBias_two_thirds
  nlinarith

private theorem rowPrefix_initial : rowPrefix.take 6=shortcutWord 6 39 := by decide +kernel

private theorem rich_word_live {n x : ℕ} (hx : 0 < x) (cap : x < 2^(n+5))
    (good : originalWalk.Good 0 (shortcutWord n x))
    (large : 4 ≤ originalWalk.displacement (shortcutWord n x)) : Live x := by
  have horizon : x.log2+1 ≤ n+5 := by
    have log := (Nat.log2_lt hx.ne').mpr cap
    omega
  have enough : 2^n*3^4 ≤ 3^(shortcutOddCount n x) := by
    rw [original_displacement,shortcutWord_count,shortcutWord_length] at large
    exact exponent_of_bias (by simp; linarith)
  have bigAt : 81*x ≤ shortcutStep^[n] x := by
    have affine := shortcutSlope_mul_le_shortcutIterate n x
    rw [shortcutSlope_eq_three_pow] at affine
    have mul := (Nat.mul_le_mul_right x enough).trans affine
    rw [mul_assoc] at mul
    exact Nat.le_of_mul_le_mul_left mul (by positivity)
  refine ⟨hx,?_⟩
  intro i hi
  by_cases short : i ≤ n
  · have word := (originalWalk.good_iff_take 0 (shortcutWord n x)).mp good i (by simpa)
    rw [zero_add,shortcutWord_take short,original_displacement,shortcutWord_count,shortcutWord_length] at word
    have bound : 2^i ≤ 3^(shortcutOddCount i x) := by
      simpa only [pow_zero,mul_one] using exponent_of_bias (b := 0) (by simp; linarith)
    have h := shortcutSlope_mul_le_shortcutIterate i x
    rw [shortcutSlope_eq_three_pow] at h
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right x bound).trans h) (by positivity)
  · have cut : i-n ≤ 5 := by omega
    have pow : (2:ℕ)^(i-n) ≤ 81 := (Nat.pow_le_pow_right (by decide) cut).trans (by decide)
    have loop := Profile214GapThreeF6Fixed.le_pow_mul_iterate (i-n) (shortcutStep^[n] x)
    rw [←iterate_add_apply,Nat.sub_add_cancel (show n ≤ i by omega)] at loop
    exact Nat.le_of_mul_le_mul_left ((Nat.mul_le_mul_right x pow).trans (bigAt.trans loop)) (by positivity)

private theorem lift_residue (n r : ℕ) :
    ∃ x : ℕ, 2^(n+4) ≤ x ∧ x < 2^(n+5) ∧ x ≡ r [MOD 2^n] ∧ x ≡ 39 [MOD 9] := by
  have co : Nat.Coprime (2^n) 9 := (by decide : Nat.Coprime 2 9).pow_left n
  let z := Nat.chineseRemainder co r 39
  have zlt : (z:ℕ) < 2^n*9 := Nat.chineseRemainder_lt_mul co r 39 (by positivity) (by decide)
  let x := (z:ℕ)+2^n*18
  have baseLo : 2^(n+4) ≤ x := by
    rw [pow_add]
    dsimp [x]
    omega
  have baseHi : x < 2^(n+5) := by
    rw [pow_add]
    dsimp [x]
    omega
  have h2 : x ≡ (z:ℕ) [MOD 2^n] := by simp [x,Nat.ModEq]
  have h9 : x ≡ (z:ℕ) [MOD 9] := by
    change ((z:ℕ)+2^n*18)%9=(z:ℕ)%9
    rw [Nat.add_mod,Nat.mul_mod]
    simp
  exact ⟨x,baseLo,baseHi,h2.trans z.property.1,h9.trans z.property.2⟩

private theorem real_word_lift (tail : List Bool)
    (good : originalWalk.Good 0 (rowPrefix++tail))
    (large : 4 ≤ originalWalk.displacement (rowPrefix++tail)) :
    ∃ B ≤ 2^(tail.length+35), 154 ≤ B ∧ S B ∧
      shortcutWord (tail.length+32) (4*B-1)=rowPrefix++tail := by
  let n := tail.length+32
  have length : (rowPrefix++tail).length=n := by simp [n,rowPrefix_length,add_comm]
  obtain ⟨r,_,rword⟩ := shortcutWord_exists n (rowPrefix++tail) length
  obtain ⟨x,baseLo,baseHi,modr,h9⟩ := lift_residue n r
  have xword : shortcutWord n x=rowPrefix++tail :=
    ((shortcutWord_eq_iff n _ _).mpr modr).trans rword
  have h64pow : x ≡ 39 [MOD 2^6] := by
    apply (shortcutWord_eq_iff 6 _ _).mp
    have six : 6 ≤ n := by dsimp [n]; omega
    calc
      shortcutWord 6 x=(shortcutWord n x).take 6 := (shortcutWord_take six x).symm
      _=(rowPrefix++tail).take 6 := congrArg (List.take 6) xword
      _=rowPrefix.take 6 := List.take_append_of_le_length (by rw [rowPrefix_length]; decide)
      _=shortcutWord 6 39 := rowPrefix_initial
  have h64 : x ≡ 39 [MOD 64] := by simpa only [show (2:ℕ)^6=64 by decide] using h64pow
  have both := Nat.mod_lcm h64 h9
  have modval : x%576=39 := both
  have xshape : x=576*(x/576)+39 := by
    have repr := Nat.div_add_mod x 576
    omega
  have xlarge : 615 ≤ x := by
    have a : (1024:ℕ) ≤ 2^(n+4) := Nat.pow_le_pow_right (by decide : (0:ℕ) < 2) (by dsimp [n]; omega : 10 ≤ n+4)
    exact (by decide : (615:ℕ) ≤ 1024).trans (a.trans baseLo)
  let B := (x+1)/4
  have Bshape : B=144*(x/576)+10 := by dsimp [B]; omega
  have bmin : 154 ≤ B := by omega
  have residue : B%144=10 := by omega
  have source : 4*B-1=x := by omega
  have cap : B ≤ 2^(tail.length+35) := by
    have eq : 2^(n+5)=4*(2:ℕ)^(tail.length+35) := by
      rw [show n+5=2+(tail.length+35) by dsimp [n]; omega,pow_add]
      rfl
    rw [eq] at baseHi
    omega
  have live : Live x := rich_word_live (by omega) baseHi (by rwa [xword]) (by rwa [xword])
  have sparse : S B := by
    apply TriplingMersenneSupport.sparse_of_row_zero B residue bmin
    rw [source,show x.size=x.log2+1 from
      Nat.le_antisymm (Nat.size_le.mpr Nat.lt_log2_self) (Nat.lt_size.mpr (Nat.log2_self_le live.1.ne'))]
    exact (FullHorizonOccupancy.live_iff_drops live.1).mp live
  exact ⟨B,cap,bmin,sparse,by rwa [source]⟩

/-- A uniform lower count on actual sparse parents at dyadic cutoffs. -/
theorem sparseParents_lower_dyadic :
    ∃ c > 0, ∀ N : ℕ, 64 ≤ N → c*growth oddsBias^N/(Real.sqrt ((N:ℝ)+1)*((N:ℝ)+1)) ≤ 
      ((sparseParents (2^(N+35))).card:ℝ) := by
  obtain ⟨c,cp,lower⟩ := bernoulli_rotation_mass_lower oddsBias oddsBias_pos oddsBias_lt_one 32
  refine ⟨c,cp,?_⟩
  intro N largeN
  let n : ℕ := N+32
  let total := ⌈oddsBias*(n:ℝ)+4⌉₊
  let k := total-31
  let y := (total:ℝ)-oddsBias*n
  let A := 31-oddsBias*32
  have yh : 4 ≤ y ∧ y < 5 := by
    have b := Nat.le_ceil (oddsBias*(n:ℝ)+4)
    have a := Nat.ceil_lt_add_one (show 0 ≤ oddsBias*(n:ℝ)+4 by have p := oddsBias_pos; positivity)
    change oddsBias*(n:ℝ)+4 ≤ (total:ℝ) at b
    change (total:ℝ) < oddsBias*(n:ℝ)+4+1 at a
    exact ⟨by dsimp [y]; linarith,by dsimp [y]; linarith⟩
  have AN : (9:ℝ) < A ∧ A < 16 := by dsimp [A]; constructor <;> linarith [oddsBias_half,oddsBias_two_thirds]
  have ninety : (96:ℝ) ≤ n := by exact_mod_cast (show 96 ≤ n by dsimp [n]; omega)
  have tmin : 31 < total := by
    have pN := mul_le_mul_of_nonneg_right oddsBias_half.le (by positivity : 0 ≤ (n:ℝ))
    have t : (31:ℝ) < total := by dsimp [y] at yh; linarith
    exact_mod_cast t
  have kp : 0 < k := by dsimp [k]; omega
  have shift : (k:ℝ)-oddsBias*N=y-A := by
    dsimp [k,y,A,n]
    rw [Nat.cast_sub tmin.le,Nat.cast_add]
    push_cast
    ring
  have endpt : (k:ℝ)-oddsBias*N ≤ 0 := by rw [shift]; linarith
  have close : |(k:ℝ)-oddsBias*N| ≤ 32 := by rw [abs_of_nonpos endpt,shift]; linarith
  have kn : k < N := by
    have n0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
    have p1 := mul_lt_mul_of_pos_right oddsBias_lt_one n0
    have klt : (k:ℝ) < N := by linarith
    exact_mod_cast klt
  let P := fun s : List Bool => s.count true=k ∧ originalWalk.AboveEndpoint s
  let F := eventWords N P
  have mass : c/(Real.sqrt ((N:ℝ)+1)*((N:ℝ)+1)) ≤ originalWalk.mass N P :=
    lower N k kp kn close endpt
  have card : c*growth oddsBias^N/(Real.sqrt ((N:ℝ)+1)*((N:ℝ)+1)) ≤ (F.card:ℝ) := by
    have Gp := zero_lt_one.trans (growth_gt_one oddsBias_pos oddsBias_lt_one)
    have cb := mul_le_mul_of_nonneg_right mass (show 0 ≤ growth oddsBias^N by positivity)
    rw [div_mul_eq_mul_div] at cb
    apply cb.trans
    have ratep := rate_pos oddsBias_half oddsBias_lt_one
    have exp1 : 1 ≤ Real.exp (-(rate oddsBias*((k:ℝ)-oddsBias*N))) :=
      Real.one_le_exp_iff.mpr (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ratep.le endpt))
    rw [show (F.card:ℝ)=originalWalk.mass N P*growth oddsBias^N*
        Real.exp (-(rate oddsBias*((k:ℝ)-oddsBias*N))) from
        card_from_mass oddsBias oddsBias_pos oddsBias_lt_one N k P
          (fun _ hs => (mem_eventWords.mp hs).2.1)]
    exact le_mul_of_one_le_right (by have v := originalWalk.mass_nonneg N P; positivity) exp1
  apply card.trans
  have selection (s : List Bool) (hs : s ∈ F) :
      ∃ B ∈ sparseParents (2^(N+35)), shortcutWord n (4*B-1)=rowPrefix++s := by
    obtain ⟨len,cnt,above⟩ := mem_eventWords.mp hs
    have suff : originalWalk.displacement s=y-A := by rw [original_displacement,len,cnt,shift]
    have good : originalWalk.Good 0 (rowPrefix++s) := by
      apply (originalWalk.good_append 0 rowPrefix s).mpr
      refine ⟨rowPrefix_good,?_⟩
      rw [zero_add,original_displacement,rowPrefix_length,rowPrefix_count]
      change originalWalk.Good A s
      apply (originalWalk.good_iff_take A s).mpr
      intro i hi
      have b := above i hi
      rw [suff] at b
      linarith
    have grow : 4 ≤ originalWalk.displacement (rowPrefix++s) := by
      rw [originalWalk.displacement_append,original_displacement rowPrefix,rowPrefix_length,rowPrefix_count,suff]
      change 4 ≤ A+(y-A)
      linarith
    obtain ⟨B,Bcap,Bmin,Bs,eq⟩ := real_word_lift s good grow
    rw [len] at Bcap eq
    exact ⟨B,mem_sparseParents.mpr ⟨by omega,Bcap,Bs⟩,eq⟩
  classical
  choose! parent inRange code using selection
  have mono := Finset.card_le_card_of_injOn parent inRange (by
    intro s hs t ht eq
    have same := code s hs
    rw [eq,code t ht] at same
    exact List.append_cancel_left same.symm)
  exact_mod_cast mono

/-- The denominator estimate at all sufficiently large positive-parent cutoffs. -/
theorem sparseParents_lower :
    ∃ c > 0, ∀ Y ≥ 2^99, c*countScale (Nat.log2 (5*Y)) ≤ (sparseParents Y).card := by
  obtain ⟨c,cp,lower⟩ := sparseParents_lower_dyadic
  have gp := zero_lt_one.trans (growth_gt_one oddsBias_pos oddsBias_lt_one)
  refine ⟨c/growth oddsBias^38,by positivity,?_⟩
  intro Y hY
  have Yp : 0 < Y := (by positivity : 0 < 2^99).trans_le hY
  let l := Nat.log2 (5*Y)
  let N := Y.log2-35
  have height : 99 ≤ Y.log2 := (Nat.le_log2 Yp.ne').mpr hY
  have nb : 64 ≤ N := by dsimp [N]; omega
  have nsum : N+35=Y.log2 := by dsimp [N]; omega
  have Ylo := Nat.log2_self_le Yp.ne'
  have Yhi : Y < 2^(Y.log2+1) := (Nat.log2_lt Yp.ne').mp (by omega)
  have cap : l ≤ N+38 := by
    have eq : (2:ℕ)^(N+39)=8*2^(Y.log2+1) := by
      rw [show N+39=3+(Y.log2+1) by omega,pow_add]
      rfl
    have high : 5*Y < 2^(N+39) := by rw [eq]; omega
    have hb := (Nat.log2_lt (by positivity : 5*Y≠0)).mpr high
    dsimp [l]
    omega
  have lN : N ≤ l := by
    have y1 : Y ≤ 5*Y := by omega
    apply (show N ≤ Y.log2 by dsimp [N]; omega).trans
    exact (Nat.le_log2 (by positivity : 5*Y≠0)).mpr (Ylo.trans y1)
  have incl : sparseParents (2^(N+35)) ⊆ sparseParents Y := by
    intro B h
    obtain ⟨one,b,sp⟩ := mem_sparseParents.mp h
    exact mem_sparseParents.mpr ⟨one,b.trans (by rwa [nsum]),sp⟩
  have cast : ((sparseParents (2^(N+35))).card:ℝ) ≤ (sparseParents Y).card :=
    by exact_mod_cast Finset.card_le_card incl
  apply le_trans _ ((lower N nb).trans cast)
  change c/growth oddsBias^38*(growth oddsBias^l/(Real.sqrt ((l:ℝ)+1))^3) ≤ _
  have power : growth oddsBias^l ≤ growth oddsBias^N*growth oddsBias^38 := by
    rw [←pow_add]
    exact pow_le_pow_right₀ (growth_gt_one oddsBias_pos oddsBias_lt_one).le cap
  have upper_num : c/growth oddsBias^38*growth oddsBias^l ≤ c*growth oddsBias^N := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left power cp.le
  have den : Real.sqrt ((N:ℝ)+1)*((N:ℝ)+1) ≤ (Real.sqrt ((l:ℝ)+1))^3 := by
    have castN : (N:ℝ)+1 ≤ (l:ℝ)+1 := by exact_mod_cast Nat.succ_le_succ lN
    have dh := mul_le_mul (Real.sqrt_le_sqrt castN) castN (by positivity)
      (Real.sqrt_nonneg ((l:ℝ)+1))
    rw [pow_succ,Real.sq_sqrt (by positivity),mul_comm ((l:ℝ)+1)]
    exact dh
  rw [←mul_div_assoc]
  exact div_le_div₀ (by positivity) upper_num (by positivity) den

#print axioms sparseParents_lower_dyadic
#print axioms sparseParents_lower

end CollatzConjecture.SparseBallot

/-! Upper counts for actual live sources in a prescribed binary class. -/
namespace CollatzConjecture.SparseBallot

open scoped BigOperators
open FullHorizonOccupancy (Live)

noncomputable def liveSourceSlice (l k : ℕ) (v : List Bool) : Finset ℕ := by
  classical
  exact (Finset.Ico (2^l) (2^(l+1))).filter (fun x => Live x ∧ shortcutWord k x=v)

@[simp] theorem mem_liveSourceSlice {l k x : ℕ} {v : List Bool} :
    x ∈ liveSourceSlice l k v ↔ 2^l ≤ x ∧ x < 2^(l+1) ∧ Live x ∧ shortcutWord k x=v := by
  classical
  simp only [liveSourceSlice,Finset.mem_filter,Finset.mem_Ico]
  tauto

theorem live_word_good {l x : ℕ} (lo : 2^l ≤ x) (live : Live x) :
    originalWalk.Good oddsBias (shortcutWord l x) := by
  apply (originalWalk.good_iff_take oddsBias (shortcutWord l x)).mpr
  intro i hi
  rw [shortcutWord_length] at hi
  have bound := bias_of_live_exponent (FullHorizonOccupancy.dyadic_live_prefix_barrier lo live hi)
  rw [shortcutWord_take hi,original_displacement,shortcutWord_count,shortcutWord_length]
  linarith

private theorem shell_word_inj {l x y : ℕ}
    (xlo : 2^l ≤ x) (xhi : x < 2^(l+1)) (ylo : 2^l ≤ y) (yhi : y < 2^(l+1))
    (eq : shortcutWord l x=shortcutWord l y) : x=y := by
  have e := (shortcutWord_eq_iff l x y).mp eq
  change x%2^l=y%2^l at e
  rw [pow_succ,Nat.mul_two] at xhi yhi
  rw [Nat.mod_eq_sub_mod xlo,Nat.mod_eq_sub_mod ylo,
    Nat.mod_eq_of_lt (by omega : x-2^l < 2^l),Nat.mod_eq_of_lt (by omega : y-2^l < 2^l)] at e
  omega

theorem liveSourceSlice_upper :
    ∃ C > 0, ∀ l k : ℕ, ∀ v : List Bool, v.length=k → 2*(k+1) ≤ l →
      ((liveSourceSlice l k v).card:ℝ) ≤ C*((k:ℝ)+1)*originalWalk.weight v*countScale l := by
  obtain ⟨C,Cp,bound⟩ := good_prefix_count oddsBias oddsBias_half oddsBias_lt_one
  refine ⟨8*C,by positivity,?_⟩
  intro l k v len hlo
  let n := l-k
  have knit : k+n=l := by dsimp [n]; omega
  have size : v.length+n=l := by rw [len,knit]
  have compare : (liveSourceSlice l k v).card ≤ 
      (eventWords (v.length+n) (fun s => originalWalk.Good oddsBias s ∧ s.take v.length=v)).card := by
    apply Finset.card_le_card_of_injOn (shortcutWord l)
    · intro x hx
      obtain ⟨lo,up,live,form⟩ := mem_liveSourceSlice.mp hx
      refine mem_eventWords.mpr ⟨by rw [shortcutWord_length,size],live_word_good lo live,?_⟩
      rw [len,shortcutWord_take (by omega)]
      exact form
    · intro x hx y hy eq
      obtain ⟨xlo,xhi,_,_⟩ := mem_liveSourceSlice.mp hx
      obtain ⟨ylo,yhi,_,_⟩ := mem_liveSourceSlice.mp hy
      exact shell_word_inj xlo xhi ylo yhi eq
  have cast : ((liveSourceSlice l k v).card:ℝ) ≤ 
      (eventWords (v.length+n) (fun s => originalWalk.Good oddsBias s ∧ s.take v.length=v)).card :=
    by exact_mod_cast compare
  apply cast.trans
  have b := bound n v
  change ((eventWords (v.length+n) (fun s => originalWalk.Good oddsBias s ∧ s.take v.length=v)).card:ℝ)
 ≤ C*((v.length:ℝ)+1)*originalWalk.weight v*growth oddsBias^(v.length+n)/
      (Real.sqrt ((n:ℝ)+1))^3 at b
  rw [size,len] at b ⊢
  apply b.trans
  unfold countScale
  have nbound : (l:ℝ)+1 ≤ 4*((n:ℝ)+1) := by
    have b : l+1 ≤ 4*(n+1) := by dsimp [n]; omega
    exact_mod_cast b
  have sq : Real.sqrt ((l:ℝ)+1) ≤ 2*Real.sqrt ((n:ℝ)+1) := by
    have four : Real.sqrt (4:ℝ)=2 := by norm_num
    simpa only [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),four] using Real.sqrt_le_sqrt nbound
  have den : (Real.sqrt ((l:ℝ)+1))^3 ≤ 8*(Real.sqrt ((n:ℝ)+1))^3 := by
    have p := pow_le_pow_left₀ (Real.sqrt_nonneg _) sq 3
    nlinarith
  let num := C*((k:ℝ)+1)*originalWalk.weight v*growth oddsBias^l
  have num0 : 0 ≤ num := by
    dsimp [num]
    have pos := zero_lt_one.trans (growth_gt_one oddsBias_pos oddsBias_lt_one)
    have wp := originalWalk.weight_nonneg v
    positivity
  rw [show 8*C*((k:ℝ)+1)*originalWalk.weight v*
       (growth oddsBias^l/(Real.sqrt ((l:ℝ)+1))^3)=8*num/(Real.sqrt ((l:ℝ)+1))^3 by dsimp [num]; ring]
  change num/(Real.sqrt ((n:ℝ)+1))^3 ≤ _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h := mul_le_mul_of_nonneg_left den num0
  nlinarith

private theorem countScale_ratio {L j : ℕ} (hj : j ≤ L) :
    countScale (L-j) ≤ countScale L*((j:ℝ)+1)^2*(1/growth oddsBias)^j := by
  let g := growth oddsBias
  have gp : 0 < g := zero_lt_one.trans (growth_gt_one oddsBias_pos oddsBias_lt_one)
  let B := Real.sqrt (((L-j:ℕ):ℝ)+1)
  let A := Real.sqrt ((L:ℝ)+1)
  let J := Real.sqrt ((j:ℝ)+1)
  have Bp : 0 < B := by dsimp [B]; positivity
  have Ap : 0 < A := by dsimp [A]; positivity
  have Jp : 0 < J := by dsimp [J]; positivity
  have Ar : A ≤ J*B := by
    have size : (L:ℝ)+1 ≤ ((j:ℝ)+1)*(((L-j:ℕ):ℝ)+1) := by
      have h : ((L-j:ℕ):ℝ)+(j:ℝ)=L := by exact_mod_cast (Nat.sub_add_cancel hj)
      nlinarith [show 0 ≤ (j:ℝ)*((L-j:ℕ):ℝ) by positivity]
    simpa only [A,B,J,Real.sqrt_mul (by positivity : 0 ≤ (j:ℝ)+1)] using Real.sqrt_le_sqrt size
  have one : 1 ≤ J := by
    simpa only [J,Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ (j:ℝ)+1 by
      linarith [Nat.cast_nonneg (α:=ℝ) j])
  have Jsq : J^2=(j:ℝ)+1 := Real.sq_sqrt (by positivity)
  have Jpow : J^3 ≤ ((j:ℝ)+1)^2 := by
    have t := mul_le_mul_of_nonneg_left one (show 0 ≤ J^3 by positivity)
    rw [←Jsq]
    nlinarith
  have A3 : A^3 ≤ ((j:ℝ)+1)^2*B^3 := by
    have t := pow_le_pow_left₀ Ap.le Ar 3
    rw [mul_pow] at t
    exact t.trans (mul_le_mul_of_nonneg_right Jpow (by positivity))
  have form : g^L*(1/g)^j=g^(L-j) := by
    rw [div_pow,one_pow,mul_one_div]
    apply (div_eq_iff (pow_ne_zero _ gp.ne')).mpr
    rw [←pow_add,Nat.sub_add_cancel hj]
  change g^(L-j)/B^3 ≤ g^L/A^3*((j:ℝ)+1)^2*(1/g)^j
  rw [show g^L/A^3*((j:ℝ)+1)^2*(1/g)^j=
      (g^L*(1/g)^j)*((j:ℝ)+1)^2/A^3 by ring,form,div_le_div_iff₀ (by positivity) (by positivity)]
  have t := mul_le_mul_of_nonneg_left A3 (show 0 ≤ g^(L-j) by positivity)
  nlinarith

private theorem summable_polynomial_geometric {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) :
    Summable (fun j : ℕ => ((j:ℝ)+1)^2*r^j) := by
  have hn : ‖r‖ < 1 := by simpa [Real.norm_eq_abs,abs_of_nonneg r0] using r1
  have q := summable_pow_mul_geometric_of_norm_lt_one 2 hn
  have u := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have z := summable_geometric_of_lt_one r0 r1
  convert q.add ((u.mul_left 2).add z) using 1
  funext j
  ring

theorem countScale_sum_upper :
    ∃ C > 0, ∀ L : ℕ, ∑ l ∈ Finset.range (L+1), countScale l ≤ C*countScale L := by
  let r := 1/growth oddsBias
  have rp : 0 < r := by dsimp [r,growth]; positivity
  have rlt : r < 1 := by
    dsimp [r]
    rw [div_lt_iff₀ (by unfold growth; positivity),one_mul]
    exact growth_gt_one oddsBias_pos oddsBias_lt_one
  have sum := summable_polynomial_geometric rp.le rlt
  let C := ∑' j : ℕ, ((j:ℝ)+1)^2*r^j
  have Cp : 0 < C := by
    have h := sum.le_tsum 0 (fun _ _ => by positivity)
    have one : (1:ℝ) ≤ C := by simpa [C] using h
    linarith
  refine ⟨C,Cp,?_⟩
  intro L
  have flip : (∑ j ∈ Finset.range (L+1), countScale (L-j))=
      ∑ l ∈ Finset.range (L+1), countScale l := by
    apply Finset.sum_bij (fun j _ => L-j)
    · intro j hj
      have pos := Finset.mem_range.mp hj
      exact Finset.mem_range.mpr (by omega)
    · intro j hj k hk eq
      have h₁ := Finset.mem_range.mp hj
      have h₂ := Finset.mem_range.mp hk
      omega
    · intro l hl
      have b := Finset.mem_range.mp hl
      exact ⟨L-l,Finset.mem_range.mpr (by omega),by omega⟩
    · intro _ _
      rfl
  rw [←flip]
  calc
    _ ≤ ∑ j ∈ Finset.range (L+1), countScale L*(((j:ℝ)+1)^2*r^j) := by
      apply Finset.sum_le_sum
      intro j hj
      have bound := countScale_ratio (by have q := Finset.mem_range.mp hj; omega : j ≤ L)
      simpa only [mul_assoc,r] using bound
    _ = countScale L*(∑ j ∈ Finset.range (L+1), ((j:ℝ)+1)^2*r^j) := by rw [Finset.mul_sum]
    _ ≤ _ := by
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (sum.sum_le_tsum _ (fun _ _ => by positivity)) (countScale_pos L).le

theorem countScale_eventually_ge (D : ℝ) : ∃ L₀ : ℕ, ∀ L ≥ L₀, D ≤ countScale L := by
  by_cases h : D ≤ 0
  · exact ⟨0,fun L _ => h.trans (countScale_pos L).le⟩
  have Dp : 0 < D := lt_of_not_ge h
  let r := 1/growth oddsBias
  have rp : 0 < r := by dsimp [r,growth]; positivity
  have rlt : r < 1 := by
    dsimp [r]
    rw [div_lt_iff₀ (by unfold growth; positivity),one_mul]
    exact growth_gt_one oddsBias_pos oddsBias_lt_one
  have sum := summable_polynomial_geometric rp.le rlt
  have small := sum.tendsto_atTop_zero.eventually (gt_mem_nhds (show (0:ℝ) < 1/D by positivity))
  obtain ⟨L₀,large⟩ := Filter.eventually_atTop.mp small
  refine ⟨L₀,?_⟩
  intro L hL
  have v := large L hL
  have root : (Real.sqrt ((L:ℝ)+1))^3 ≤ ((L:ℝ)+1)^2 := by
    have one : 1 ≤ Real.sqrt ((L:ℝ)+1) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show (1:ℝ) ≤ (L:ℝ)+1 by
        linarith [Nat.cast_nonneg (α:=ℝ) L])
    have t := mul_le_mul_of_nonneg_left one (show 0 ≤ (Real.sqrt ((L:ℝ)+1))^3 by positivity)
    have form : (Real.sqrt ((L:ℝ)+1))^4=((L:ℝ)+1)^2 := by rw [show 4=2*2 by decide,pow_mul,Real.sq_sqrt (by positivity)]
    rw [←form]
    nlinarith
  have reci : 1/countScale L ≤ ((L:ℝ)+1)^2*r^L := by
    unfold countScale
    rw [one_div_div,show r=1/growth oddsBias from rfl,div_pow,one_pow,mul_one_div]
    exact div_le_div_of_nonneg_right root (by unfold growth; positivity)
  have compare := reci.trans_lt v
  rw [div_lt_div_iff₀ (countScale_pos _) Dp,one_mul,one_mul] at compare
  exact compare.le

noncomputable def liveWithPrefix (Z : ℕ) (v : List Bool) : Finset ℕ := by
  classical
  exact (Finset.Icc 1 Z).filter (fun x => Live x ∧ shortcutWord v.length x=v)

@[simp] theorem mem_liveWithPrefix {Z x : ℕ} {v : List Bool} :
    x ∈ liveWithPrefix Z v ↔ 1 ≤ x ∧ x ≤ Z ∧ Live x ∧ shortcutWord v.length x=v := by
  classical
  simp only [liveWithPrefix,Finset.mem_filter,Finset.mem_Icc]
  tauto

def lowShellBound (k : ℕ) : ℕ := (2*(k+1))*2^(2*(k+1))

/-- All small binary shells can be charged to a fixed additive term for this depth. -/
theorem liveWithPrefix_upper :
    ∃ C > 0, ∀ (Z : ℕ) (v : List Bool),
      ((liveWithPrefix Z v).card:ℝ) ≤ lowShellBound v.length+
        C*((v.length:ℝ)+1)*originalWalk.weight v*countScale Z.log2 := by
  obtain ⟨C,Cp,bound⟩ := liveSourceSlice_upper
  obtain ⟨A,Ap,sum⟩ := countScale_sum_upper
  refine ⟨C*A,by positivity,?_⟩
  classical
  intro Z v
  let k := v.length
  let cut := 2*(k+1)
  let K := Finset.range (Z.log2+1)
  let g := C*((k:ℝ)+1)*originalWalk.weight v
  have g0 : 0 ≤ g := by dsimp [g]; have wp := originalWalk.weight_nonneg v; positivity
  have maps : (liveWithPrefix Z v : Set ℕ).MapsTo Nat.log2 ↑K := by
    intro x hx
    have info := mem_liveWithPrefix.mp hx
    have xp : x≠0 := by omega
    have zp : Z≠0 := by omega
    have log : x.log2 ≤ Z.log2 := (Nat.le_log2 zp).mpr ((Nat.log2_self_le xp).trans info.2.1)
    exact Finset.mem_range.mpr (by omega)
  have sub (l : ℕ) : ((liveWithPrefix Z v).filter (fun x => x.log2=l)) ⊆ liveSourceSlice l k v := by
    intro x hx
    obtain ⟨hs,eq⟩ := Finset.mem_filter.mp hx
    obtain ⟨one,upper,live,form⟩ := mem_liveWithPrefix.mp hs
    have xp : x≠0 := by omega
    exact mem_liveSourceSlice.mpr ⟨(Nat.le_log2 xp).mp eq.ge,
      (Nat.log2_lt xp).mp (by omega),live,form⟩
  have countFibers : ((liveWithPrefix Z v).card:ℝ) ≤ 
      ∑ l ∈ K, ((liveSourceSlice l k v).card:ℝ) := by
    rw [Finset.card_eq_sum_card_fiberwise maps,Nat.cast_sum]
    apply Finset.sum_le_sum
    intro l hl
    exact_mod_cast Finset.card_le_card (sub l)
  apply countFibers.trans
  have per (l : ℕ) :
      ((liveSourceSlice l k v).card:ℝ) ≤ (if l < cut then (2^cut:ℝ) else 0)+g*countScale l := by
    by_cases little : l < cut
    · have small : liveSourceSlice l k v ⊆ Finset.range (2^cut) := by
        intro x hx
        have up := (mem_liveSourceSlice.mp hx).2.1
        exact Finset.mem_range.mpr (up.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
      have h : ((liveSourceSlice l k v).card:ℝ) ≤ (2^cut:ℝ) := by
        exact_mod_cast (show _ ≤ 2^cut by simpa using Finset.card_le_card small)
      rw [ite_eq_left little]
      exact h.trans (le_add_of_nonneg_right (mul_nonneg g0 (countScale_pos _).le))
    · rw [ite_eq_right little,zero_add]
      exact bound l k v rfl (by dsimp [cut] at little; omega)
  apply (Finset.sum_le_sum (fun l _ => per l)).trans
  rw [Finset.sum_add_distrib,←Finset.mul_sum]
  have small : (∑ l ∈ K, if l < cut then (2^cut:ℝ) else 0) ≤ (cut:ℝ)*2^cut := by
    rw [←Finset.sum_filter]
    have sub : K.filter (fun l => l < cut) ⊆ Finset.range cut :=
      fun _ h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2
    have b : ((K.filter (fun l => l < cut)).card:ℝ) ≤ cut := by
      exact_mod_cast (show _ ≤ cut by simpa using Finset.card_le_card sub)
    simp only [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right b (by positivity)
  have large := mul_le_mul_of_nonneg_left (sum Z.log2) g0
  change _ ≤ (lowShellBound k:ℝ)+C*A*((k:ℝ)+1)*originalWalk.weight v*countScale Z.log2
  apply (add_le_add small large).trans
  have low_eq : (lowShellBound k:ℝ)=(cut:ℝ)*2^cut := by
    change ((cut*2^cut:ℕ):ℝ)=(cut:ℝ)*2^cut
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [low_eq]
  dsimp [g]
  exact le_of_eq (by ring)

#print axioms liveSourceSlice_upper
#print axioms countScale_sum_upper
#print axioms countScale_eventually_ge
#print axioms liveWithPrefix_upper

end CollatzConjecture.SparseBallot

/-! Transfer of the binary-prefix count through every row of the original registry. -/
namespace CollatzConjecture.SparseBallot

open scoped BigOperators
open TriplingOneFamilySparseRequests
open TriplingMersenneSupport (S paperRequests)
open FullHorizonOccupancy (Live)

set_option maxHeartbeats 3500000
set_option maxRecDepth 5000
attribute [local irreducible] TriplingMersenneSupport.paperRequests

noncomputable def sparseClass (Y h a : ℕ) : Finset ℕ := by
  classical
  exact (sparseParents Y).filter (fun B => B ≡ a [MOD 2^h])

@[simp] theorem mem_sparseClass {Y h a B : ℕ} :
    B ∈ sparseClass Y h a ↔ B ∈ sparseParents Y ∧ B ≡ a [MOD 2^h] := by
  classical
  simp only [sparseClass,Finset.mem_filter,mem_sparseParents]

private noncomputable def rowParents (r : RequestRay) (Y h a : ℕ) : Finset ℕ := by
  classical
  exact (sparseClass Y h a).filter (fun B => ∃ t, parent r t=B ∧ Live (source r t))

@[simp] private theorem mem_rowParents {r : RequestRay} {Y h a B : ℕ} :
    B ∈ rowParents r Y h a ↔ B ∈ sparseClass Y h a ∧ ∃ t, parent r t=B ∧ Live (source r t) := by
  classical
  simp only [rowParents,Finset.mem_filter,mem_sparseClass]

private theorem covers_rows (Y h a : ℕ) :
    sparseClass Y h a ⊆ (paperRequests.toFinset).biUnion (fun r => rowParents r Y h a) := by
  classical
  intro B hB
  have isSparse : S B := (mem_sparseParents.mp (mem_sparseClass.mp hB).1).2.2
  have flag : sparse Nat.size paperRequests B = true := isSparse
  have data := SparseShare.sparse_data B flag
  obtain ⟨i,t,r,_,atRow,p,drop⟩ := data
  have hr := List.mem_of_getElem? atRow
  have base := (SparseShare.paper_row_bounds hr).1
  have npos : 0 < source r t := by
    change 0 < r.sourceBase+r.sourceStride*t
    omega
  exact Finset.mem_biUnion.mpr ⟨r,List.mem_toFinset.mpr hr,
    mem_rowParents.mpr ⟨hB,t,p,(FullHorizonOccupancy.live_iff_drops npos).mpr drop⟩⟩

private theorem parent_stride_factor :
    ∃ V : ℕ, ∀ r ∈ paperRequests, ∃ e ≤ V, ∃ m : ℕ, Odd m ∧ r.parentStride=2^e*m := by
  classical
  have factorAt (r : RequestRay) (hr : r∈paperRequests) :
      ∃ e m : ℕ, Odd m ∧ r.parentStride=2^e*m := by
    have bounds := SparseShare.paper_row_bounds hr
    have positive : 0 < r.parentStride := by
      have src := bounds.2.1
      have cmp := bounds.2.2.1
      omega
    exact Nat.exists_eq_two_pow_mul_odd positive.ne'
  choose! e m odd shape using factorAt
  refine ⟨(paperRequests.toFinset).sup e,?_⟩
  intro r hr
  exact ⟨e r,Finset.le_sup (f := e) (List.mem_toFinset.mpr hr),m r,odd r hr,shape r hr⟩

private theorem source_positive_and_cap {r : RequestRay} (hr : r∈paperRequests) {Y t : ℕ}
    (Ylo : 51208120046 ≤ Y) (par : parent r t ≤ Y) : 1 ≤ source r t ∧ source r t ≤ 5*Y := by
  have row := SparseShare.paper_row_bounds hr
  have pos := row.1
  have ratio := row.2.2.1
  have base := row.2.2.2
  have price := Nat.mul_le_mul_right t ratio
  have fee : 27*(r.sourceStride*t) ≤ 128*(r.parentStride*t) := by
    simpa only [mul_assoc] using price
  change r.parentBase+r.parentStride*t ≤ Y at par
  change 1 ≤ r.sourceBase+r.sourceStride*t ∧ r.sourceBase+r.sourceStride*t ≤ 5*Y
  omega

private theorem same_row_prefix {r : RequestRay} {h k e m t u : ℕ} (ek : e+k ≤ h) (odd : Odd m)
    (shape : r.parentStride=2^e*m) (eq : parent r t ≡ parent r u [MOD 2^h]) :
    shortcutWord k (source r t)=shortcutWord k (source r u) := by
  have lower := (eq.of_dvd (Nat.pow_dvd_pow 2 ek))
  change r.parentBase+r.parentStride*t ≡ r.parentBase+r.parentStride*u [MOD 2^(e+k)] at lower
  have both := Nat.ModEq.add_left_cancel' r.parentBase lower
  rw [shape,pow_add,mul_assoc,mul_assoc] at both
  have reduced := Nat.ModEq.mul_left_cancel' (by positivity : (2:ℕ)^e≠0) both
  have cm : Nat.Coprime (2^k) m := (Nat.coprime_two_left.mpr odd).pow_left k
  have args := Nat.ModEq.cancel_left_of_coprime cm reduced
  apply (shortcutWord_eq_iff k _ _).mpr
  change r.sourceBase+r.sourceStride*t ≡ r.sourceBase+r.sourceStride*u [MOD 2^k]
  exact (args.mul_left r.sourceStride).add_left _

private theorem row_prefix_bound {r : RequestRay} (hr : r∈paperRequests) {Y h a V : ℕ}
    (Ylo : 51208120046 ≤ Y) (factor : ∃ e ≤ V, ∃ m : ℕ, Odd m ∧ r.parentStride=2^e*m) :
    ∃ v : List Bool, v.length=h-V ∧ (rowParents r Y h a).card ≤ (liveWithPrefix (5*Y) v).card := by
  classical
  let R := rowParents r Y h a
  let k := h-V
  by_cases nonempty : R.Nonempty
  · obtain ⟨B₀,hB₀⟩ := nonempty
    have pick (B : ℕ) (hB : B∈R) : ∃ t, parent r t=B ∧ Live (source r t) :=
      (mem_rowParents.mp hB).2
    choose! t eq good using pick
    let v := shortcutWord k (source r (t B₀))
    refine ⟨v,shortcutWord_length _ _,?_⟩
    have facts (B : ℕ) (hB : B ∈ R) : B ≤ Y ∧ B ≡ a [MOD 2^h] := by
      obtain ⟨inS,cls⟩ := mem_sparseClass.mp (mem_rowParents.mp hB).1
      exact ⟨(mem_sparseParents.mp inS).2.1,cls⟩
    have srcpos := (SparseShare.paper_row_bounds hr).2.1
    apply Finset.card_le_card_of_injOn (fun B => source r (t B))
    · intro B hB
      have cap : parent r (t B) ≤ Y := by rw [eq B hB]; exact (facts B hB).1
      have bound := source_positive_and_cap hr Ylo cap
      refine mem_liveWithPrefix.mpr ⟨bound.1,bound.2,good B hB,?_⟩
      change shortcutWord v.length (source r (t B))=v
      have length : v.length=k := shortcutWord_length _ _
      rw [length]
      by_cases low : h ≤ V
      · simp [v,k,Nat.sub_eq_zero_of_le low,shortcutWord]
      · obtain ⟨e,ele,m,od,sh⟩ := factor
        have ek : e+k ≤ h := by dsimp [k]; omega
        have compare : parent r (t B) ≡ parent r (t B₀) [MOD 2^h] := by
          rw [eq B hB,eq B₀ hB₀]
          exact (facts B hB).2.trans (facts B₀ hB₀).2.symm
        exact same_row_prefix ek od sh compare
    · intro B hB D hD equal
      change r.sourceBase+r.sourceStride*(t B)=r.sourceBase+r.sourceStride*(t D) at equal
      have e := Nat.eq_of_mul_eq_mul_left srcpos (Nat.add_left_cancel equal)
      exact (eq B hB).symm.trans (by rw [e,eq D hD])
  · refine ⟨List.replicate k false,by simp [k],?_⟩
    have empty : R=∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    change R.card ≤ _
    simp [empty]

/-- All rows, with a depth-dependent additive contribution from finitely many small source shells. -/
theorem sparseClass_upper :
    ∃ V R : ℕ, ∃ C > 0, ∀ (Y h a : ℕ), 51208120046 ≤ Y →
      let k := h-V
      ((sparseClass Y h a).card:ℝ) ≤ (R:ℝ)*lowShellBound k+
        C*((h:ℝ)+1)*oddsBias^h*countScale (Nat.log2 (5*Y)) := by
  classical
  obtain ⟨V,factors⟩ := parent_stride_factor
  obtain ⟨A,Ap,bound⟩ := liveWithPrefix_upper
  let F := paperRequests.toFinset
  let R := F.card
  let C := ((R:ℝ)+1)*A/oddsBias^V
  have p0 := oddsBias_pos
  have p1 := oddsBias_lt_one
  refine ⟨V,R,C,by positivity,?_⟩
  intro Y h a Ylo
  dsimp only
  let k := h-V
  let sc := countScale (Nat.log2 (5*Y))
  let g := (((h:ℝ)+1)*oddsBias^h)/oddsBias^V
  have g0 : 0 ≤ g := by dsimp [g]; positivity
  have poly : ((k:ℝ)+1)*oddsBias^k ≤ g := by
    dsimp [g]
    rw [le_div_iff₀ (by positivity)]
    have kk : (k:ℝ)+1 ≤ (h:ℝ)+1 := by
      exact_mod_cast (Nat.succ_le_succ (Nat.sub_le h V))
    have rate : oddsBias^(k+V) ≤ oddsBias^h := by
      obtain ⟨d,ed⟩ := Nat.exists_eq_add_of_le (show h ≤ k+V by dsimp [k]; omega)
      rw [ed,pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ p0.le p1.le)
    rw [pow_add] at rate
    calc
      _ = ((k:ℝ)+1)*(oddsBias^k*oddsBias^V) := by ring
      _ ≤ _ := mul_le_mul kk rate (by positivity) (by positivity)
  have per (r : RequestRay) (hr : r∈F) :
      ((rowParents r Y h a).card:ℝ) ≤ (lowShellBound k:ℝ)+A*g*sc := by
    have member := List.mem_toFinset.mp hr
    obtain ⟨v,len,cmp⟩ := row_prefix_bound member Ylo (factors r member)
    have cast : ((rowParents r Y h a).card:ℝ) ≤ (liveWithPrefix (5*Y) v).card := by exact_mod_cast cmp
    apply cast.trans
    have b := bound (5*Y) v
    change v.length=k at len
    rw [len] at b
    apply b.trans
    have weight := weight_le_power oddsBias p0 p1 oddsBias_half.le v
    change originalWalk.weight v ≤ oddsBias^v.length at weight
    rw [len] at weight
    have factor := (mul_le_mul_of_nonneg_left weight (by positivity : 0 ≤ (k:ℝ)+1)).trans poly
    have sc0 : 0 ≤ sc := (countScale_pos (Nat.log2 (5*Y))).le
    have hprod := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left factor Ap.le) sc0
    change (lowShellBound k:ℝ)+A*((k:ℝ)+1)*originalWalk.weight v*sc ≤ 
      (lowShellBound k:ℝ)+A*g*sc
    nlinarith only [hprod]
  have a₁ : (sparseClass Y h a).card ≤ ∑ r ∈ F, (rowParents r Y h a).card :=
    (Finset.card_le_card (covers_rows Y h a)).trans Finset.card_biUnion_le
  have a₂ : ((sparseClass Y h a).card:ℝ) ≤ ∑ r ∈ F, ((rowParents r Y h a).card:ℝ) := by exact_mod_cast a₁
  apply a₂.trans
  apply (Finset.sum_le_sum per).trans
  simp only [Finset.sum_const,nsmul_eq_mul]
  change (R:ℝ)*((lowShellBound k:ℝ)+A*g*sc) ≤ (R:ℝ)*lowShellBound k+C*((h:ℝ)+1)*oddsBias^h*sc
  have add := mul_le_mul_of_nonneg_right (show (R:ℝ) ≤ (R:ℝ)+1 by linarith) (by
    have s0 := (countScale_pos (Nat.log2 (5*Y))).le
    change 0 ≤ A*g*sc
    exact mul_nonneg (mul_nonneg Ap.le g0) s0)
  dsimp [C,g] at add ⊢
  linarith only [show (R:ℝ)*A*(((h:ℝ)+1)*oddsBias^h/oddsBias^V)*sc ≤ 
      ((R:ℝ)+1)*A/oddsBias^V*((h:ℝ)+1)*oddsBias^h*sc by
    convert add using 1 <;> ring]

#print axioms sparseClass_upper

end CollatzConjecture.SparseBallot

/-! Uniform dyadic anti-concentration of the original sparse parents. -/
namespace CollatzConjecture.SparseBallot

open scoped BigOperators Topology
open Filter

set_option maxHeartbeats 3500000

/-- For each depth one cutoff works for every residue of that depth. -/
theorem sparseClass_uniform_upper :
    ∃ C > 0, ∀ h : ℕ, ∃ Y₀ : ℕ, ∀ Y ≥ Y₀, ∀ a : ℕ,
      ((sparseClass Y h a).card:ℝ) ≤ C*((h:ℝ)+1)*oddsBias^h*(sparseParents Y).card := by
  obtain ⟨V,R,A,Ap,upper⟩ := sparseClass_upper
  obtain ⟨c,cp,lower⟩ := sparseParents_lower
  refine ⟨(1+A)/c,by positivity,?_⟩
  intro h
  let term := ((h:ℝ)+1)*oddsBias^h
  let small := (R:ℝ)*lowShellBound (h-V)
  have tp : 0 < term := by dsimp [term]; have p := oddsBias_pos; positivity
  obtain ⟨L₀,hscale⟩ := countScale_eventually_ge (small/term)
  refine ⟨max (2^99) (2^L₀),?_⟩
  intro Y hY a
  have huge : 2^99 ≤ Y := (le_max_left _ _).trans hY
  have cap : 51208120046 ≤ Y := (by decide : (51208120046:ℕ) ≤ 2^99).trans huge
  have lowScale : L₀ ≤ (5*Y).log2 := by
    have pos : 5*Y≠0 := by
      have p : 0 < Y := (by positivity : 0 < 2^99).trans_le huge
      positivity
    have power : 2^L₀ ≤ Y := (le_max_right _ _).trans hY
    exact (Nat.le_log2 pos).mpr (power.trans (by omega))
  let scale := countScale (Nat.log2 (5*Y))
  have dominates : small ≤ scale*term := (div_le_iff₀ tp).mp (hscale _ lowScale)
  have high : ((sparseClass Y h a).card:ℝ) ≤ small+A*term*scale := by
    simpa only [small,term,scale,mul_assoc] using upper Y h a cap
  have below : c*scale ≤ (sparseParents Y).card := lower Y huge
  calc
    _ ≤ (1+A)*term*scale := by linarith
    _ ≤ _ := by
      have positive : 0 ≤ (1+A)/c*term := by positivity
      have scaled := mul_le_mul_of_nonneg_left below positive
      change (1+A)*term*scale ≤ (1+A)/c*((h:ℝ)+1)*oddsBias^h*(sparseParents Y).card
      change (1+A)/c*term*(c*scale) ≤ (1+A)/c*term*(sparseParents Y).card at scaled
      have eq : (1+A)/c*term*(c*scale)=(1+A)*term*scale := by field_simp
      rw [eq] at scaled
      simpa only [term,mul_assoc] using scaled

noncomputable def sparseClassShare (Y h a : ℕ) : ℝ :=
  ((sparseClass Y h a).card:ℝ)/(sparseParents Y).card

theorem sparseClass_share_upper :
    ∃ C > 0, ∀ h, ∀ᶠ Y : ℕ in atTop, ∀ a, sparseClassShare Y h a ≤ C*((h:ℝ)+1)*oddsBias^h := by
  obtain ⟨C,Cp,counts⟩ := sparseClass_uniform_upper
  refine ⟨C,Cp,?_⟩
  intro h
  obtain ⟨Y₀,hY⟩ := counts h
  apply Filter.eventually_atTop.mpr
  refine ⟨Y₀,?_⟩
  intro Y large a
  unfold sparseClassShare
  by_cases zero : (sparseParents Y).card=0
  · rw [zero,Nat.cast_zero,div_zero]
    have hp := oddsBias_pos
    positivity
  · have p : 0 < ((sparseParents Y).card:ℝ) := by
      exact_mod_cast (Nat.pos_of_ne_zero zero)
    exact (div_le_iff₀ p).mpr (hY Y large a)

private theorem nonempty_residues (h : ℕ) : (Finset.range (2^h)).Nonempty :=
  ⟨0,Finset.mem_range.mpr (by positivity)⟩

noncomputable def maxSparseClassShare (Y h : ℕ) : ℝ :=
  (Finset.range (2^h)).sup' (nonempty_residues h) (sparseClassShare Y h)

/-- Taking the maximum over the original dyadic residue classes and the limit superior. -/
theorem sparseClass_limsup_upper :
    ∃ C > 0, ∀ h : ℕ, Filter.limsup (fun Y => maxSparseClassShare Y h) atTop ≤ 
      C*((h:ℝ)+1)*oddsBias^h := by
  obtain ⟨C,Cp,hC⟩ := sparseClass_share_upper
  refine ⟨C,Cp,?_⟩
  intro h
  have lower (Y : ℕ) : 0 ≤ maxSparseClassShare Y h := by
    have atZero : 0 ≤ sparseClassShare Y h 0 := by unfold sparseClassShare; positivity
    change 0 ≤ (Finset.range (2^h)).sup' (nonempty_residues h) (sparseClassShare Y h)
    exact atZero.trans (Finset.le_sup' (sparseClassShare Y h)
      (Finset.mem_range.mpr (by positivity : 0 < (2:ℕ)^h)))
  apply Filter.limsup_le_of_le (Filter.isCoboundedUnder_le_of_le atTop lower)
  filter_upwards [hC h] with Y bound
  exact (Finset.sup'_le_iff (nonempty_residues h) (sparseClassShare Y h)).mpr (fun a _ => bound a)

noncomputable def sparseCover (Y h : ℕ) (A : Finset ℕ) : Finset ℕ :=
  A.biUnion (sparseClass Y h)

theorem sparseCover_project {Y h d : ℕ} (A : Finset ℕ) (hd : h ≤ d) :
    sparseCover Y d A ⊆ sparseCover Y h A := by
  intro B hB
  obtain ⟨a,ha,eq⟩ := Finset.mem_biUnion.mp hB
  obtain ⟨sp,cls⟩ := mem_sparseClass.mp eq
  exact Finset.mem_biUnion.mpr ⟨a,ha,mem_sparseClass.mpr
    ⟨sp,cls.of_dvd (Nat.pow_dvd_pow 2 hd)⟩⟩

/-- Any bounded number of residue classes of depth tending to infinity has zero relative share. -/
theorem moving_classes_share_zero (depth : ℕ → ℕ) (A : ℕ → Finset ℕ)
    (deep : Tendsto depth atTop atTop) (M : ℕ) (cap : ∀ Y, (A Y).card ≤ M) :
    Tendsto (fun Y : ℕ => ((sparseCover Y (depth Y) (A Y)).card:ℝ)/(sparseParents Y).card)
      atTop (𝓝 0) := by
  obtain ⟨C,Cp,bounds⟩ := sparseClass_uniform_upper
  have p := oddsBias_pos
  have p1 := oddsBias_lt_one
  have pnorm : ‖oddsBias‖ < 1 := by
    simpa [Real.norm_eq_abs,abs_of_pos p] using p1
  have converge : Tendsto (fun h : ℕ => ((h:ℝ)+1)*oddsBias^h) atTop (𝓝 0) := by
    have one := summable_pow_mul_geometric_of_norm_lt_one 1 pnorm
    have zero := summable_geometric_of_lt_one p.le p1
    have eq : (fun h : ℕ => ((h:ℝ)+1)*oddsBias^h)=
        (fun h : ℕ => (h:ℝ)^1*oddsBias^h+oddsBias^h) := by funext h; ring
    rw [eq]
    exact (one.add zero).tendsto_atTop_zero
  have fast : Tendsto (fun h : ℕ => (M:ℝ)*C*(((h:ℝ)+1)*oddsBias^h)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds.mul converge :
      Tendsto (fun h : ℕ => (M:ℝ)*C*(((h:ℝ)+1)*oddsBias^h)) atTop (𝓝 ((M:ℝ)*C*0)))
  apply Metric.tendsto_nhds.mpr
  intro ε eps
  obtain ⟨h,hbound⟩ := Filter.eventually_atTop.mp (fast.eventually (gt_mem_nhds eps))
  have target : (M:ℝ)*C*(((h:ℝ)+1)*oddsBias^h) < ε := hbound h le_rfl
  obtain ⟨Y₀,counts⟩ := bounds h
  have first : ∀ᶠ Y : ℕ in atTop, Y₀ ≤ Y := Filter.eventually_ge_atTop _
  have second : ∀ᶠ Y : ℕ in atTop, h ≤ depth Y :=
    deep.eventually (Filter.eventually_ge_atTop h)
  filter_upwards [first,second] with Y large space
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  by_cases none : (sparseParents Y).card=0
  · rwa [none,Nat.cast_zero,div_zero]
  have den : 0 < ((sparseParents Y).card:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero none
  have moved : (sparseCover Y (depth Y) (A Y)).card ≤ ∑ a ∈ A Y, (sparseClass Y h a).card :=
    (Finset.card_le_card (sparseCover_project (A Y) space)).trans Finset.card_biUnion_le
  have movedR : ((sparseCover Y (depth Y) (A Y)).card:ℝ) ≤ 
      ∑ a ∈ A Y, ((sparseClass Y h a).card:ℝ) := by exact_mod_cast moved
  have whole : ((sparseCover Y (depth Y) (A Y)).card:ℝ) ≤ 
      ((A Y).card:ℝ)*(C*((h:ℝ)+1)*oddsBias^h*(sparseParents Y).card) := by
    apply movedR.trans
    simpa only [Finset.sum_const,nsmul_eq_mul] using
      (Finset.sum_le_sum (s := A Y) (fun a _ => counts Y large a))
  have aux := mul_le_mul_of_nonneg_right (show ((A Y).card:ℝ) ≤ M by exact_mod_cast cap Y)
    (show 0 ≤ C*((h:ℝ)+1)*oddsBias^h*(sparseParents Y).card by positivity)
  have max := whole.trans aux
  have lim : ((sparseCover Y (depth Y) (A Y)).card:ℝ)/(sparseParents Y).card ≤ 
      (M:ℝ)*C*(((h:ℝ)+1)*oddsBias^h) := by
    apply (div_le_iff₀ den).mpr
    simpa only [mul_assoc] using max
  exact lim.trans_lt target

noncomputable def sparseCoverVarying (Y : ℕ) (A : Finset (ℕ×ℕ)) : Finset ℕ :=
  A.biUnion (fun cell => sparseClass Y cell.1 cell.2)

/-- The same decay allows different depths in the same finite cover. -/
theorem varying_classes_share_zero (depth : ℕ → ℕ) (A : ℕ → Finset (ℕ×ℕ))
    (deep : Tendsto depth atTop atTop) (M : ℕ) (cap : ∀ Y, (A Y).card ≤ M)
    (allDepth : ∀ Y, ∀ cell ∈ A Y, depth Y ≤ cell.1) :
    Tendsto (fun Y : ℕ => ((sparseCoverVarying Y (A Y)).card:ℝ)/(sparseParents Y).card)
      atTop (𝓝 0) := by
  let centers := fun Y => (A Y).image Prod.snd
  have centers_cap (Y : ℕ) : (centers Y).card ≤ M := Finset.card_image_le.trans (cap Y)
  have fixed := moving_classes_share_zero depth centers deep M centers_cap
  have le_count (Y : ℕ) : (sparseCoverVarying Y (A Y)).card ≤ 
      (sparseCover Y (depth Y) (centers Y)).card := by
    apply Finset.card_le_card
    intro B hB
    obtain ⟨cell,hcell,h⟩ := Finset.mem_biUnion.mp hB
    obtain ⟨sp,cls⟩ := mem_sparseClass.mp h
    exact Finset.mem_biUnion.mpr ⟨cell.2,Finset.mem_image_of_mem _ hcell,
      mem_sparseClass.mpr ⟨sp,cls.of_dvd (Nat.pow_dvd_pow 2 (allDepth Y cell hcell))⟩⟩
  apply Metric.tendsto_nhds.mpr
  intro ε eps
  filter_upwards [Metric.tendsto_nhds.mp fixed ε eps] with Y hY
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at hY ⊢
  exact (div_le_div_of_nonneg_right (by exact_mod_cast le_count Y) (by positivity)).trans_lt hY

#print axioms sparseClass_uniform_upper
#print axioms sparseClass_share_upper
#print axioms sparseClass_limsup_upper
#print axioms moving_classes_share_zero
#print axioms varying_classes_share_zero

end CollatzConjecture.SparseBallot
