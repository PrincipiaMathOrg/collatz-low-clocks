import Collatz.Community.Ledger.PairClockApplications

/-!
# Recognizing an actual shortcut orbit from a shifted power identity

Coprimality forces the required odd prefix at the starting point.
Neither endpoint needs a separate parity hypothesis.
-/

namespace CollatzConjecture.DefectBarrier

theorem plateau_merge (x y k : ℕ) (h : 2^k*(y+1) = 3^k*(x+1)) :
    shortcutStep^[k] x = y := by
  have hc : Nat.Coprime (2^k) (3^k) :=
    ((by decide : Nat.Coprime 2 3).pow_left k).pow_right k
  obtain ⟨n,hx⟩ : 2^k ∣ x+1 := hc.dvd_of_dvd_mul_left ⟨y+1,h.symm⟩
  rw [hx, mul_left_comm (3^k) (2^k)] at h
  have hy := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2:ℕ)^k) h
  simpa only [← hx, ← hy, Nat.add_sub_cancel] using shortcutIterate_two_pow_mul_sub_one k n

theorem plateau_merge_real (x y k : ℕ) (h : (y:ℝ)+1 = (3/2:ℝ)^k * (x+1)) :
    shortcutStep^[k] x = y := by
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm ((y:ℝ)+1)] at h
  apply plateau_merge
  exact_mod_cast h

#print axioms plateau_merge
#print axioms plateau_merge_real

end CollatzConjecture.DefectBarrier

namespace CollatzConjecture.DefectBarrier
open Finset

private theorem repeated_on_interval {α : Type*} (f : ℕ → α) (s : Finset α) (a n : ℕ)
    (size : s.card ≤ n) (mem : ∀ i, a ≤ i → i ≤ a+n → f i ∈ s) :
    ∃ i j, a ≤ i ∧ i < j ∧ j ≤ a+n ∧ f i = f j := by
  have lt : s.card < (Icc a (a+n)).card := by rw [Nat.card_Icc]; omega
  obtain ⟨i,hi,j,hj,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to (f:=f) lt
    (fun i hi => mem i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2)
  obtain ⟨ai,ib⟩ := mem_Icc.mp hi
  obtain ⟨aj,jb⟩ := mem_Icc.mp hj
  rcases lt_or_gt_of_ne ne with ij|ji
  · exact ⟨i,j,ai,ij,jb,eq⟩
  · exact ⟨j,i,aj,ji,ib,eq.symm⟩

/-- In QH steps a nondecreasing Q-valued coordinate and an H-valued
defect repeat simultaneously. The flat-edge law forces zero at that repeat. -/
theorem plateau_zero (q B : ℕ → ℝ) (a Q H : ℕ) (qs bs : Finset ℝ)
    (cq : qs.card ≤ Q) (cb : bs.card ≤ H)
    (mq : ∀ i, a ≤ i → i ≤ a+Q*H → q i ∈ qs)
    (mb : ∀ i, a ≤ i → i ≤ a+Q*H → B i ∈ bs)
    (mono : ∀ i, a ≤ i → i < a+Q*H → q i ≤ q (i+1))
    (flat : ∀ i, a ≤ i → i < a+Q*H → q i = q (i+1) → B (i+1) = (3/2)*B i) :
    ∃ i, a ≤ i ∧ i ≤ a+Q*H ∧ B i = 0 := by
  have mem (i : ℕ) (lo : a ≤ i) (hi : i ≤ a+Q*H) :
      (q i,B i) ∈ qs ×ˢ bs := mem_product.mpr ⟨mq i lo hi,mb i lo hi⟩
  have count : (qs ×ˢ bs).card ≤ Q*H := by rw [card_product]; exact Nat.mul_le_mul cq cb
  obtain ⟨i,j,ai,ij,jb,eq⟩ := repeated_on_interval (fun k => (q k,B k)) _ a (Q*H) count mem
  obtain ⟨qq,bb⟩ := Prod.mk.inj eq
  have chain (u v : ℕ) (au : a ≤ u) (uv : u ≤ v) (vb : v ≤ a+Q*H) : q u ≤ q v := by
    induction v, uv using Nat.le_induction with
    | base => exact le_rfl
    | succ v uv ih => exact (ih (by omega)).trans (mono v (by omega) (by omega))
  have constant (v : ℕ) (iv : i ≤ v) (vj : v ≤ j) : q v = q i :=
    le_antisymm (qq ▸ chain v j (by omega) vj jb) (chain i v ai iv (by omega))
  have grow (d : ℕ) (bound : i+d ≤ j) : B (i+d) = (3/2)^d * B i := by
    induction d with
    | zero => simp
    | succ d ih =>
      have law := flat (i+d) (by omega) (by omega)
        ((constant (i+d) (by omega) (by omega)).trans
          (constant (i+d+1) (by omega) (by omega)).symm)
      rw [Nat.add_succ,law,ih (by omega),pow_succ]
      ring
  have atJ := grow (j-i) (by omega)
  rw [show i+(j-i)=j by omega,←bb] at atJ
  have bigger : (1:ℝ)<(3/2)^(j-i) := one_lt_pow₀ (by norm_num) (by omega)
  refine ⟨i,ai,by omega,?_⟩
  apply (mul_eq_zero.mp (show ((3/2:ℝ)^(j-i)-1)*B i=0 by linarith only [atJ])).resolve_left
  linarith only [bigger]

/-- A sequence that takes at most Q values cannot increase strictly on
each edge through Q+1 samples. -/
theorem no_strict_samples (q : ℕ → ℝ) (Q : ℕ) (qs : Finset ℝ) (cq : qs.card ≤ Q)
    (f : ℕ → ℕ) (mq : ∀ j, j ≤ Q → q (f j) ∈ qs) :
    ¬ ∀ j, j < Q → q (f j) < q (f (j+1)) := by
  intro step
  obtain ⟨i,j,_,ij,jb,eq⟩ := repeated_on_interval (fun k => q (f k)) qs 0 Q cq
    (fun j _ hi => mq j (by omega))
  have chain (v : ℕ) (iv : i+1 ≤ v) (vb : v ≤ Q) : q (f i) < q (f v) := by
    induction v, iv using Nat.le_induction with
    | base => exact step i (by omega)
    | succ v _ ih => exact (ih (by omega)).trans (step v (by omega))
  exact (chain j ij (by omega)).ne eq

#print axioms plateau_zero
#print axioms no_strict_samples
end CollatzConjecture.DefectBarrier

/-!
# A segment spending at most one extra halving

At odd marks x with dates t use mᵢ=2^(tᵢ−i). The increment of m
is the exact forcing term when propagating mᵢ(xᵢ+1).
-/

namespace CollatzConjecture.DefectBarrier
noncomputable section

def val (x : ℕ → ℕ) (m : ℕ → ℝ) (i : ℕ) := m i * ((x i : ℝ)+1)

structure Lane (x : ℕ → ℕ) (m : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < m i
  move : ∀ i, m (i+1) = m i ∨ 2*m i ≤ m (i+1)
  step : ∀ i, val x m (i+1) = 3/2 * val x m i + (m (i+1) - m i)

variable {x y : ℕ → ℕ} {m n : ℕ → ℝ} {a b : ℕ}

theorem Lane.mono (h : Lane x m) : Monotone m := by
  refine monotone_nat_of_le_succ fun i => ?_
  rcases h.move i with h0 | h1
  · exact h0.ge
  · linarith [h.pos i]

theorem Lane.one (h : Lane x m) (hab : a ≤ b) (hb : m b ≤ 2*m a) :
    (m b = m a ∧ val x m b = (3/2)^(b-a)*val x m a) ∨
    (m b = 2*m a ∧ ∃ k : ℕ, val x m b = (3/2)^(b-a)*val x m a + (3/2)^k*m a) := by
  induction b, hab using Nat.le_induction with
  | base => exact Or.inl ⟨rfl, by simp⟩
  | succ b ab ih =>
    have le := h.mono (Nat.le_succ b)
    have prev := ih (le.trans hb)
    rw [h.step b, show b+1-a = b-a+1 by omega, pow_succ]
    rcases h.move b with h0|h1
    · rw [h0, sub_self, add_zero]
      rcases prev with ⟨hm,hu⟩ | ⟨hm,k,hu⟩
      · exact Or.inl ⟨hm, by rw [hu]; ring⟩
      · exact Or.inr ⟨hm,k+1,by rw [hu, pow_succ]; ring⟩
    · have he : m (b+1) = 2*m a := by linarith [h.mono ab]
      rcases prev with ⟨hm,hu⟩ | ⟨hm,k,hu⟩
      · exact Or.inr ⟨he,0,by rw [he, hm, hu]; ring⟩
      · linarith [h.pos a]

def lag (m n : ℕ → ℝ) (i : ℕ) := n i / m i
def err (x y : ℕ → ℕ) (m n : ℕ → ℝ) (c : ℝ) (i : ℕ) :=
  lag m n i * ((y i : ℝ)+1) - c*((x i : ℝ)+1)

theorem aligned (h : Lane x m) (i : ℕ) (c : ℝ) :
    err x y m n c i = 0 ↔ val y n i = c * val x m i := by
  unfold err lag val
  rw [sub_eq_zero, div_mul_eq_mul_div, div_eq_iff (h.pos i).ne']
  ring_nf

def meet (u v : ℕ) := ∃ i j : ℕ, shortcutStep^[i] u = shortcutStep^[j] v

theorem relative (u v i j : ℕ)
    (h : (3/2:ℝ)^i * (v+1:ℝ) = (3/2:ℝ)^j * (u+1:ℝ)) : meet u v := by
  rcases le_total i j with hi|hj
  · rw [← Nat.add_sub_of_le hi, pow_add, mul_assoc] at h
    exact ⟨j-i,0,plateau_merge_real _ _ _ (mul_left_cancel₀ (by positivity) h)⟩
  · rw [← Nat.add_sub_of_le hj, pow_add, mul_assoc] at h
    exact ⟨0,i-j,(plateau_merge_real _ _ _ (mul_left_cancel₀ (by positivity) h.symm)).symm⟩

/-- Across an isolated extra half, two alignment points force either
a strict increase in lag or actual coalescence of the original orbits. -/
theorem single (h : Lane x m) (g : Lane y n) {c : ℝ} (hc : 0 < c)
    (ab : a ≤ b) (jump : m b = 2*m a)
    (ea : err x y m n c a = 0) (eb : err x y m n c b = 0)
    (le : lag m n b ≤ lag m n a) : meet (x a) (y a) := by
  have hx := h.pos a
  have hy := g.pos a
  have aa := (aligned h a c).mp ea
  have bb := (aligned h b c).mp eb
  have jn : n b ≤ 2*n a := by
    unfold lag at le
    rw [jump,div_le_div_iff₀ (by positivity) hx] at le
    exact (mul_le_mul_iff_left₀ hx).mp (by linarith)
  rcases h.one ab jump.le with ⟨e,_⟩ | ⟨_,k,hk⟩
  · linarith
  rw [hk] at bb
  rcases g.one ab jn with ⟨_,e⟩ | ⟨_,l,hl⟩
  · rw [aa,bb] at e
    have : 0 < c*(3/2:ℝ)^k*m a := by positivity
    linarith
  rw [aa,bb] at hl
  have rel : (3/2:ℝ)^l*n a = c*((3/2:ℝ)^k*m a) := by linarith
  apply relative (x a) (y a) k l
  apply mul_left_cancel₀ hy.ne'
  unfold val at aa
  calc
    _ = (3/2:ℝ)^k*(n a*((y a:ℝ)+1)) := by ring
    _ = ((3/2:ℝ)^l*n a)*((x a:ℝ)+1) := by rw [aa,rel]; ring
    _ = _ := by ring

theorem plateau (h : Lane x m) (g : Lane y n) (c : ℝ) (i : ℕ)
    (hm : m (i+1) = m i) (eq : lag m n i = lag m n (i+1)) :
    err x y m n c (i+1) = (3/2) * err x y m n c i := by
  have hp := h.pos i
  have hn : n (i+1) = n i := by
    unfold lag at eq
    rw [hm] at eq
    exact (div_left_inj₀ hp.ne').mp eq.symm
  have hx := h.step i
  have hy := g.step i
  rw [hm,sub_self,add_zero] at hx
  rw [hn,sub_self,add_zero] at hy
  unfold err lag
  rw [hm,hn]
  unfold val at hx hy
  rw [hm] at hx
  rw [hn] at hy
  field_simp
  linear_combination 2*hy - 2*c*hx

#print axioms single

/-- Q+1 blocks with constant excess and one doubling between consecutive
blocks. Only on the blocks do the two finite range assumptions matter. -/
theorem train (h : Lane x m) (g : Lane y n) {c : ℝ} (hc : 0 < c)
    (Q H : ℕ) (qs bs : Finset ℝ) (cq : qs.card ≤ Q) (cb : bs.card ≤ H)
    (s : ℕ → ℕ)
    (flat : ∀ j, j ≤ Q → ∀ i, s j ≤ i → i ≤ s j + Q*H → m i = m (s j))
    (space : ∀ j, j < Q → s j + Q*H < s (j+1))
    (jump : ∀ j, j < Q → m (s (j+1)) = 2 * m (s j))
    (mq : ∀ j, j ≤ Q → ∀ i, s j ≤ i → i ≤ s j + Q*H → lag m n i ∈ qs)
    (mb : ∀ j, j ≤ Q → ∀ i, s j ≤ i → i ≤ s j + Q*H → err x y m n c i ∈ bs) :
    ∃ a, meet (x a) (y a) := by
  have pts (j : ℕ) : ∃ i, j ≤ Q →
      s j ≤ i ∧ i ≤ s j + Q*H ∧ err x y m n c i = 0 := by
    by_cases hj : j ≤ Q
    · have eq (i : ℕ) (h1 : s j ≤ i) (h2 : i < s j + Q*H) : m (i+1) = m i :=
        (flat j hj _ (by omega) h2).trans (flat j hj i h1 h2.le).symm
      obtain ⟨i,hi⟩ := plateau_zero (lag m n) (err x y m n c) (s j) Q H qs bs cq cb
        (mq j hj) (mb j hj) (fun i h1 h2 => by
          unfold lag
          rw [eq i h1 h2]
          exact div_le_div_of_nonneg_right (g.mono (Nat.le_succ i)) (h.pos i).le)
        (fun i h1 h2 => plateau h g c i (eq i h1 h2))
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun hh => (hj hh).elim⟩
  choose f hf using pts
  have mem (j : ℕ) (hj : j ≤ Q) := mq j hj _ (hf j hj).1 (hf j hj).2.1
  have fm (j : ℕ) (hj : j ≤ Q) := flat j hj _ (hf j hj).1 (hf j hj).2.1
  have ex := no_strict_samples (lag m n) Q qs cq f mem
  push Not at ex
  obtain ⟨j,hj,le⟩ := ex
  have prev := hf j hj.le
  have nxt := hf (j+1) hj
  refine ⟨f j,single h g hc (prev.2.1.trans ((space j hj).le.trans nxt.1)) ?_
    prev.2.2 nxt.2.2 le⟩
  rw [fm (j+1) hj, fm j hj.le, jump j hj]

#print axioms train

/-- s is cumulative excess above one step per odd visit. -/
structure Excess (x : ℕ → ℕ) (s : ℕ → ℕ) : Prop where
  inc : Monotone s
  mark : ∀ i, 2^(s (i+1) - s i + 1)*x (i+1) = 3*x i+1

def mass (s : ℕ → ℕ) (i : ℕ) : ℝ := 2^s i

variable {s t : ℕ → ℕ}

theorem Excess.lane (h : Excess x s) : Lane x (mass s) := by
  refine ⟨fun i => by unfold mass; positivity, ?_, ?_⟩
  · intro i
    rcases (h.inc (Nat.le_succ i)).eq_or_lt with he|hl
    · left
      simp [mass,he]
    · right
      unfold mass
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by norm_num) hl
  · intro i
    have hn : (2:ℝ)^(s (i+1) - s i + 1)*(x (i+1):ℝ) = 3*(x i:ℝ)+1 := by
      exact_mod_cast h.mark i
    have he : (2:ℝ)^s i * (2^(s (i+1)-s i+1)*(x (i+1):ℝ)) =
        2^s i * (3*(x i:ℝ)+1) := by rw [hn]
    rw [← mul_assoc, ← pow_add, ← Nat.add_assoc, Nat.add_sub_of_le (h.inc (Nat.le_succ i)),
      pow_succ] at he
    unfold val mass
    linarith

theorem Excess.reach (h : Excess x s) (i : ℕ) : ∃ k, shortcutStep^[k] (x 0) = x i := by
  induction i with
  | zero => exact ⟨0,rfl⟩
  | succ i ih =>
    obtain ⟨k,hk⟩ := ih
    have hd := h.mark i
    rw [pow_succ',mul_assoc] at hd
    have no : ¬ Even (x i) := by rw [Nat.even_iff]; omega
    refine ⟨s (i+1) - s i + 1 + k, ?_⟩
    rw [Function.iterate_add_apply,hk,Function.iterate_succ_apply,shortcutStep,
      ite_eq_right no, show (3*x i+1)/2=2^(s (i+1)-s i)*x (i+1) by omega,
      shortcutIterate_two_pow_mul]

/-- Finite witness for merger, with no aperiodicity, limit or divergence
hypothesis and no restriction on the output gap alphabet. -/
theorem train_merge (h : Excess x s) (g : Excess y t) {c : ℝ} (hc : 0 < c)
    (Q H : ℕ) (qs bs : Finset ℝ) (cq : qs.card ≤ Q) (cb : bs.card ≤ H)
    (u : ℕ → ℕ)
    (flat : ∀ j, j ≤ Q → ∀ i, u j ≤ i → i ≤ u j + Q*H → s i = s (u j))
    (space : ∀ j, j < Q → u j + Q*H < u (j+1))
    (jump : ∀ j, j < Q → s (u (j+1)) = s (u j)+1)
    (mq : ∀ j, j ≤ Q → ∀ i, u j ≤ i → i ≤ u j + Q*H → lag (mass s) (mass t) i ∈ qs)
    (mb : ∀ j, j ≤ Q → ∀ i, u j ≤ i → i ≤ u j + Q*H →
      err x y (mass s) (mass t) c i ∈ bs) :
    ∃ k l : ℕ, shortcutStep^[k] (x 0) = shortcutStep^[l] (y 0) := by
  obtain ⟨a,k,l,eq⟩ := train h.lane g.lane hc Q H qs bs cq cb u
    (fun j hj i h₁ h₂ => by simp only [mass,flat j hj i h₁ h₂]) space
    (fun j hj => by simp only [mass,jump j hj,pow_succ']) mq mb
  obtain ⟨v,hv⟩ := h.reach a
  obtain ⟨w,hw⟩ := g.reach a
  exact ⟨k+v,l+w,by rw [Function.iterate_add_apply, Function.iterate_add_apply,
    hv,hw,eq]⟩

#print axioms train_merge
end
end CollatzConjecture.DefectBarrier
