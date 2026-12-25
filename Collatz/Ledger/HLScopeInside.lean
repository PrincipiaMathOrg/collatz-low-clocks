import Collatz.Ledger.HLScopeOuter

/-! # Decoding inverse affine branches at an outer complex root -/

namespace CollatzConjecture.HLScopeOuter

variable {a b z t : ℂ} {m h : ℝ} {W : ℕ → ℂ} {B : ℕ → Prop}

def Choices (B : ℕ → Prop) (W : ℕ → ℂ) (t a b : ℂ) : Prop :=
  ∀ i, B i ∧ W i=t+a*W (i+1) ∨ ¬B i ∧ W i=t+b*W (i+1)

private theorem bound (ph : 0 < h) (sh : h ≤ 1) (sa : ‖a‖ ≤ h/2)
    (sb : ‖b‖ ≤ h/2) (f : (Set.range W).Finite) (w : Choices B W t a b) (i : ℕ) :
    (1-h)*‖t‖ ≤ ‖W i‖ ∧ ‖W i‖ ≤ (1+h)*‖t‖ := by
  obtain ⟨_,⟨j,rfl⟩,M⟩ := Set.exists_max_image _ (fun x => ‖x‖) f
    (show (Set.range W).Nonempty from ⟨W 0,0,rfl⟩)
  have step (k : ℕ) : ‖W k-t‖ ≤ h/2*‖W j‖ := by
    have c := M (W (k+1)) ⟨_,rfl⟩
    rcases w k with ⟨_,e⟩|⟨_,e⟩ <;>
      rw [e,add_sub_cancel_left,norm_mul] <;> gcongr
  have u : ‖W j‖ ≤ 2*‖t‖ := by
    have r := (abs_norm_sub_norm_le (W j) t).trans (step j)
    linarith only [(abs_le.mp r).2,mul_le_mul_of_nonneg_right sh (norm_nonneg (W j))]
  have q := (abs_norm_sub_norm_le (W i) t).trans (step i)
  have r := mul_le_mul_of_nonneg_left u (show 0 ≤ h/2 by positivity)
  constructor <;> linarith only [(abs_le.mp q).1,(abs_le.mp q).2,r]

private theorem distinguish (pt : t ≠ 0) (ph : 0 < h) (sh : h ≤ 1)
    (sa : ‖a‖ ≤ h/2) (sb : ‖b‖ ≤ h/2) (pa : a≠0)
    (q : 1+h < m*(1-h)) (sep : m*‖a‖≤‖b‖)
    (f : (Set.range W).Finite) (w : Choices B W t a b) (i j : ℕ) :
    a*W i ≠ b*W j := by
  have low := (bound ph sh sa sb f w j).1
  have high := (bound ph sh sa sb f w i).2
  have k : ‖a‖*‖W i‖ < ‖b‖*‖W j‖ := by
    calc
      _ < ‖a‖*(m*(1-h)*‖t‖) := mul_lt_mul_of_pos_left
        (high.trans_lt (mul_lt_mul_of_pos_right q (norm_pos_iff.mpr pt))) (norm_pos_iff.mpr pa)
      _ = m*‖a‖*((1-h)*‖t‖) := by ring
      _ ≤ ‖b‖*‖W j‖ := (mul_le_mul_of_nonneg_right sep
        (mul_nonneg (sub_nonneg.mpr sh) (norm_nonneg _))).trans
        (mul_le_mul_of_nonneg_left low (norm_nonneg _))
  intro h
  rw [← norm_mul,← norm_mul,h] at k
  exact lt_irrefl _ k

theorem separated (m0 : 1 < m) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {t a b : ℂ} {W : ℕ → ℂ} {B : ℕ → Prop},
      t ≠ 0 → a ≠ 0 → b ≠ 0 → ‖a‖ ≤ ε → ‖b‖ ≤ ε →
      (m*‖a‖≤‖b‖ ∨ m*‖b‖≤‖a‖) →
      (Set.range W).Finite → Choices B W t a b →
      ∃ i j : ℕ, i<j ∧ ∀ n, B (i+n) ↔ B (j+n) := by
  let h := (m-1)/(2*(m+1))
  have v : 0 < 2*(m+1) := by linarith
  have ph : 0 < h := div_pos (by linarith) v
  have e : h*(2*(m+1))=m-1 := div_mul_cancel₀ _ v.ne'
  have sh : h ≤ 1 := (div_le_iff₀ v).mpr (by linarith)
  have q : 1+h < m*(1-h) := by linarith only [m0,e]
  refine ⟨h/2,by positivity,?_⟩
  intro t a b W B pt pa pb sa sb sep f w
  have dis (i j : ℕ) : a*W i ≠ b*W j := by
    rcases sep with u|u
    · exact distinguish pt ph sh sa sb pa q u f w i j
    have w' : Choices (fun i => ¬ B i) W t b a :=
      fun i => (w i).symm.imp id (fun p => ⟨not_not.mpr p.1,p.2⟩)
    exact (distinguish pt ph sh sb sa pb q u f w' j i).symm
  have step (i j : ℕ) (h : W i=W j) : (B i ↔ B j) ∧ W (i+1)=W (j+1) := by
    rcases w i with ⟨u,p⟩|⟨u,p⟩ <;> rcases w j with ⟨v,r⟩|⟨v,r⟩ <;>
      rw [p,r] at h <;> replace h := add_left_cancel h
    · exact ⟨iff_of_true u v,mul_left_cancel₀ pa h⟩
    · exact (dis _ _ h).elim
    · exact (dis _ _ h.symm).elim
    exact ⟨iff_of_false u v,mul_left_cancel₀ pb h⟩
  have f' := f.to_subtype
  obtain ⟨i,j,n,d⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun k : ℕ => (⟨W k,k,rfl⟩ : Set.range W))
  have next (k : ℕ) : W (i+k)=W (j+k) := by
    induction k with
    | zero => exact congrArg Subtype.val d
    | succ k ih =>
      rw [← Nat.add_assoc,← Nat.add_assoc]
      exact (step _ _ ih).2
  rcases lt_or_gt_of_ne n with l|l
  · exact ⟨i,j,l,fun k => (step _ _ (next k)).1⟩
  exact ⟨j,i,l,fun k => (step _ _ (next k)).1.symm⟩

private theorem small {M L : ℕ} (p : 0 < L)
    (a : 2^M < ‖z‖^L) {ε : ℝ} (pe : 0 < ε) :
    ∃ N, ∀ (u d : ℕ), N ≤ u → L*d ≤ M*u → ‖(2:ℂ)^d/z^u‖ ≤ ε := by
  have pos : 1 < ‖z‖^L/2^M := (one_lt_div (by positivity)).mpr a
  obtain ⟨N,h⟩ := pow_unbounded_of_one_lt ((1/ε)^L) pos
  refine ⟨N,fun u d le w => ?_⟩
  have k := h.trans_le (pow_le_pow_right₀ pos.le le)
  rw [div_pow,one_pow,div_pow,div_lt_div_iff₀ (by positivity) (by positivity),one_mul] at k
  rw [norm_div,norm_pow,norm_pow]
  simp only [Complex.norm_ofNat]
  by_contra! bad
  have nz : 0 < ‖z‖ := by
    by_contra! no
    rw [le_antisymm no (norm_nonneg _),zero_pow p.ne'] at a
    exact (not_lt_of_ge (by positivity)) a
  rw [lt_div_iff₀ (by positivity)] at bad
  have t := pow_lt_pow_left₀ bad (by positivity) p.ne'
  rw [mul_pow,← pow_mul,Nat.mul_comm u L,pow_mul,← pow_mul (2:ℝ),Nat.mul_comm d L] at t
  have b := t.trans_le (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) w)
  rw [pow_mul (2:ℝ)] at b
  rw [mul_comm _ (ε^L)] at k
  exact (not_lt_of_ge b.le) k

variable {s M : ℕ}

private theorem ratio {r : ℝ} (p : 0 < r) (h : r ≠ 1) :
    ∃ m : ℝ, 1 < m ∧ ∀ j : ℕ, 0 < j → m ≤ r^j ∨ m*r^j ≤ 1 := by
  rcases lt_or_gt_of_ne h with a|a
  · refine ⟨1/r,(one_lt_div p).mpr a,fun j pj => Or.inr ?_⟩
    have v : r^j ≤ r := by
      simpa using pow_le_pow_of_le_one p.le a.le (show 1≤j from pj)
    exact (mul_le_mul_of_nonneg_left v (by positivity : 0≤1/r)).trans
      (by rw [div_mul_cancel₀ _ p.ne'])
  exact ⟨r,a,fun j pj => Or.inl (by
    simpa using pow_le_pow_right₀ a.le (show 1≤j from pj))⟩

theorem cutoff (q : 2^M < ‖z‖^(s*M+1)) (r : ‖z‖^s ≠ 2) :
    ∃ N : ℕ, ∀ {u d j : ℕ} {t : ℂ} {W : ℕ → ℂ} {B : ℕ → Prop},
      N ≤ u → 0 < j → (s*M+1)*d ≤ M*u → (s*M+1)*(d+j) ≤ M*(u+s*j) →
      t ≠ 0 → (Set.range W).Finite →
      Choices B W t (2^d/z^u) (2^(d+j)/z^(u+s*j)) →
      ∃ i j : ℕ, i<j ∧ ∀ n, B (i+n) ↔ B (j+n) := by
  have nz : z ≠ 0 := by
    intro h
    rw [h,norm_zero,zero_pow (by omega)] at q
    exact (not_lt_of_ge (by positivity)) q
  have pz : 0 < ‖z‖ := norm_pos_iff.mpr nz
  obtain ⟨m,h,g⟩ := ratio (r:=2/‖z‖^s) (by positivity)
    (fun v => r ((div_eq_one_iff_eq (by positivity)).mp v).symm)
  obtain ⟨ε,pe,b⟩ := separated h
  obtain ⟨N,k⟩ := small (by omega) q pe
  refine ⟨N,?_⟩
  intro u d j t W B n pj lu lv pt f w
  have x : 2^d/z^u ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero _ nz)
  have y : 2^(d+j)/z^(u+s*j) ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero _ nz)
  apply b pt x y (k _ _ n lu) (k _ _ (by omega) lv) _ f w
  have norm : ‖2^(d+j)/z^(u+s*j)‖=(2/‖z‖^s)^j*‖2^d/z^u‖ := by
    rw [pow_add,pow_add,pow_mul,div_eq_mul_inv,mul_inv]
    simp only [norm_mul,norm_inv,norm_div,norm_pow,Complex.norm_ofNat,div_pow,div_eq_mul_inv]
    ring
  rw [norm]
  rcases g j pj with a|a
  · exact Or.inl (mul_le_mul_of_nonneg_right a (norm_nonneg _))
  right
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right a (norm_nonneg _)).trans (by rw [one_mul])

#print axioms separated
#print axioms cutoff

end CollatzConjecture.HLScopeOuter
