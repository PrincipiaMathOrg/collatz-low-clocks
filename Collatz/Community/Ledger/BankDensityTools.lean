import Mathlib

namespace CollatzConjecture.BankDensityTools
open Filter Topology
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

def sectionOf (P : ℕ → Prop) (N : ℕ) := (Finset.range N).filter P
def freq (P : ℕ → Prop) (N : ℕ) : ℝ := ((sectionOf P N).card : ℝ) / N
def Has (P : ℕ → Prop) (d : ℝ) := Tendsto (freq P) atTop (𝓝 d)

theorem mem {P : ℕ → Prop} {N z : ℕ} : z ∈ sectionOf P N ↔ z<N ∧ P z := by
  simp only [sectionOf,Finset.mem_filter,Finset.mem_range]

theorem mono {P Q : ℕ → Prop} (h : ∀ z, P z → Q z) (N : ℕ) : freq P N ≤ freq Q N := by
  have H : sectionOf P N ⊆ sectionOf Q N := fun z hz =>
    mem.mpr ⟨(mem.mp hz).1,h z (mem.mp hz).2⟩
  unfold freq
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card H) (by positivity)

theorem plus {P Q R : ℕ → Prop} {d e : ℝ} (p : Has P d) (q : Has Q e)
    (disj : ∀ z, P z → Q z → False) (union : ∀ z, R z ↔ P z ∨ Q z) : Has R (d+e) := by
  have F : freq R = fun N => freq P N + freq Q N := by
    funext N
    have H : sectionOf R N = sectionOf P N ∪ sectionOf Q N := by
      ext z
      simp only [mem,Finset.mem_union,union]
      tauto
    have D : Disjoint (sectionOf P N) (sectionOf Q N) := by
      exact Finset.disjoint_left.mpr fun z a b => disj z (mem.mp a).2 (mem.mp b).2
    unfold freq
    rw [H,Finset.card_union_of_disjoint D,Nat.cast_add,add_div]
  unfold Has at *
  rw [F]
  exact p.add q

theorem empty {P : ℕ → Prop} (h : ∀ z, ¬ P z) : Has P 0 := by
  have F : freq P = fun _ => 0 := by
    funext N
    have E : sectionOf P N = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz => h z (mem.mp hz).2
    simp [freq,E]
  unfold Has
  rw [F]
  exact tendsto_const_nhds

theorem finite (s : Finset ℕ) (P : ℕ → ℕ → Prop) (d : ℝ)
    (one : ∀ a ∈ s, Has (P a) d)
    (uniq : ∀ a ∈ s, ∀ b ∈ s, ∀ z, P a z → P b z → a=b) :
    Has (fun z => ∃ a ∈ s, P a z) (s.card*d) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,Nat.cast_zero,zero_mul]
    exact empty (by simp)
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    have sub : ∀ b ∈ s, b ∈ insert a s := fun b hb => Finset.mem_insert_of_mem hb
    have H := ih (fun b hb => one b (sub b hb))
      (fun b hb c hc => uniq b (sub b hb) c (sub c hc))
    apply plus (one a (Finset.mem_insert_self _ _)) H
    · rintro z hz ⟨b,hb,h⟩
      exact ha ((uniq a (Finset.mem_insert_self _ _) b (sub b hb) z hz h).symm ▸ hb)
    · intro z
      simp

private theorem full {P : ℕ → Prop} {m r : ℕ} (lt : r < m)
    (h : ∀ z, P z ↔ z%m=r) (k : ℕ) : (sectionOf P (m*k)).card = k := by
  have pos : 0 < m := Nat.zero_lt_of_lt lt
  let f := fun j : ℕ => r + m*j
  have same : sectionOf P (m*k) = (Finset.range k).image f := by
    ext z
    simp only [mem,h,Finset.mem_image,Finset.mem_range]
    constructor
    · rintro ⟨hz,hr⟩
      refine ⟨z/m,(Nat.div_lt_iff_lt_mul pos).mpr ?_,?_⟩
      · rwa [mul_comm]
      · unfold f
        rw [← hr,Nat.mod_add_div]
    · rintro ⟨j,hj,rfl⟩
      constructor
      · calc
          f j < m*(j+1) := by unfold f; rw [Nat.mul_succ]; omega
          _ ≤ m*k := Nat.mul_le_mul_left m hj
      · change (r + m*j)%m = r
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
  have injf : Function.Injective f := by
    intro x y he
    exact Nat.eq_of_mul_eq_mul_left pos (Nat.add_left_cancel he)
  rw [same,Finset.card_image_of_injective _ injf,Finset.card_range]

theorem progression {P : ℕ → Prop} {m r : ℕ} (lt : r < m)
    (h : ∀ z, P z ↔ z%m=r) : Has P (1/(m:ℝ)) := by
  have pos : 0 < m := Nat.zero_lt_of_lt lt
  have lim : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have c : Tendsto (fun _ : ℕ => (1:ℝ)/m) atTop (𝓝 (1/(m:ℝ))) := tendsto_const_nhds
  have lo := c.sub lim
  have hi := c.add lim
  rw [sub_zero] at lo
  rw [add_zero] at hi
  have B : ∀ᶠ n in atTop, 1/(m:ℝ)-1/n ≤ freq P n ∧ freq P n ≤ 1/(m:ℝ)+1/n := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have inc {a b : ℕ} (le : a ≤ b) : (sectionOf P a).card ≤ (sectionOf P b).card :=
      Finset.card_le_card fun _ hz => mem.mpr ⟨(mem.mp hz).1.trans_le le,(mem.mp hz).2⟩
    have l := inc (Nat.mul_div_le n m)
    have u := inc (show n ≤ m*(n/m+1) by
      rw [mul_comm]
      exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _ ) |>.le)
    rw [full lt h] at l u
    have dl : n ≤ m*((sectionOf P n).card+1) := by
      rw [mul_comm]
      exact ((Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_of_le l)).le
    have du : m*(sectionOf P n).card ≤ n+m := by
      refine (Nat.mul_le_mul_left m u).trans ?_
      rw [Nat.mul_succ]
      exact Nat.add_le_add_right (Nat.mul_div_le n m) m
    have L : (n:ℝ) ≤ m*(((sectionOf P n).card:ℝ)+1) := by exact_mod_cast dl
    have U : (m:ℝ)*(sectionOf P n).card ≤ n+(m:ℝ) := by exact_mod_cast du
    have pm : (0:ℝ) < m := by exact_mod_cast pos
    have pn : (0:ℝ) < n := by exact_mod_cast hn
    unfold freq
    constructor <;> field_simp <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi (B.mono fun _ h => h.1)
    (B.mono fun _ h => h.2)

#print axioms progression
theorem squeeze (P : ℕ → Prop) (F G : ℕ → ℕ → Prop) (d e : ℕ → ℝ) (L : ℝ)
    (low : ∀ t z, F t z → P z)
    (high : ∀ t z, P z → F t z ∨ G t z)
    (prefixes : ∀ t, Has (F t) (d t))
    (tails : ∀ t, Has (G t) (e t))
    (lim : Tendsto d atTop (𝓝 L)) (zero : Tendsto e atTop (𝓝 0)) :
    Has P L := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨t,ht⟩ := (lim.eventually (Ioi_mem_nhds ha)).exists
    have H : Tendsto (freq (F t)) atTop (𝓝 (d t)) := prefixes t
    filter_upwards [H.eventually (Ioi_mem_nhds ht)] with n hn
    exact lt_of_lt_of_le hn (mono (low t) n)
  · intro b hb
    have R := lim.add zero
    rw [add_zero] at R
    obtain ⟨t,ht⟩ := (R.eventually (Iio_mem_nhds hb)).exists
    have A : Tendsto (freq (F t)) atTop (𝓝 (d t)) := prefixes t
    have B : Tendsto (freq (G t)) atTop (𝓝 (e t)) := tails t
    have h : d t+e t < b := ht
    filter_upwards [(A.add B).eventually (Iio_mem_nhds h)] with n hn
    have sub : sectionOf P n ⊆ sectionOf (F t) n ∪ sectionOf (G t) n := by
      intro z hz
      obtain ⟨lt,p⟩ := mem.mp hz
      apply Finset.mem_union.mpr
      exact (high t z p).imp (fun u => mem.mpr ⟨lt,u⟩) (fun u => mem.mpr ⟨lt,u⟩)
    have C := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    apply lt_of_le_of_lt _ (show freq (F t) n + freq (G t) n < b from hn)
    unfold freq
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast C) (by positivity)

#print axioms squeeze
end
end CollatzConjecture.BankDensityTools
