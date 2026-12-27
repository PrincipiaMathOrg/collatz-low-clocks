import Collatz.Ledger.HLScopeFilter

/-!
# Comparing independent long trains of odd shortcut steps

The row coordinate V=2x+1 obeys 2^(g+1) V' = 3^g (V+1) after g
odd steps and one even step. Weighted sums of the row starts can be
recovered from k columns of cumulative spacings. No affine visitor,
common spacing, or bound on the number of odd steps is assumed.
-/

namespace CollatzConjecture.HLScopeColumns

open Finset

structure Rows (n k : ℕ) (V G : ℕ → ℕ → ℕ) (A D : ℕ → ℕ) : Prop where
  zero : ∀ i < n, G i 0 = 0
  band : ∀ i < n, ∀ j ≤ k, A j ≤ G i j ∧ G i j ≤ A j + D j
  step : ∀ i < n, ∀ j < k, ∃ g, G i (j+1) = G i j + g ∧
    2^(g+1) * V i (j+1) = 3^g * (V i j + 1)

structure Spread (n M L : ℕ) (X : ℕ → ℕ) : Prop where
  pos : 0 < X 0
  sep : ∀ i, i+1 < n → M * X i ≤ X (i+1)
  small : ∀ i < n, M * X i ≤ L

variable {n k M L : ℕ} {X : ℕ → ℕ} {V G : ℕ → ℕ → ℕ} {A D : ℕ → ℕ}

def total (X d : ℕ → ℕ) (n : ℕ) := ∑ i ∈ range n, d i * X i

private theorem next_total (X d : ℕ → ℕ) (n : ℕ) :
    total X d (n+1) = total X d n + d n * X n := sum_range_succ _ n

variable (p : Spread n M L X)

include p in
private theorem partial_lt {d : ℕ → ℕ} (b : ∀ i < n, d i < M) (m : ℕ) (hm : m < n) :
    total X d m < X m := by
  induction m with
  | zero => simpa [total] using p.pos
  | succ m ih =>
    rw [next_total]
    calc
      _ < X m + d m * X m := Nat.add_lt_add_right (ih (by omega)) _
      _ = (d m+1) * X m := by ring
      _ ≤ M * X m := Nat.mul_le_mul_right _ (b m (by omega))
      _ ≤ X (m+1) := p.sep _ hm

include p in
private theorem total_lt {d : ℕ → ℕ} (b : ∀ i < n, d i < M) (hn : 0 < n) : total X d n < L := by
  cases n with
  | zero => omega
  | succ m =>
    rw [next_total]
    calc
      _ < X m + d m * X m := Nat.add_lt_add_right (partial_lt p b m (by omega)) _
      _ = (d m+1) * X m := by ring
      _ ≤ M * X m := Nat.mul_le_mul_right _ (b m (by omega))
      _ ≤ L := p.small _ (by omega)

include p in
private theorem digits_unique {b c : ℕ → ℕ} (hb : ∀ i < n, b i < M) (hc : ∀ i < n, c i < M)
    (m : ℕ) (hm : m ≤ n) (eq : total X b m = total X c m) :
    ∀ i < m, b i = c i := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [next_total,next_total] at eq
    have s := partial_lt p hb m (by omega)
    have t := partial_lt p hc m (by omega)
    have same : b m = c m := by
      rcases lt_trichotomy (b m) (c m) with a|a|a
      · have v := Nat.mul_le_mul_right (X m) (show b m+1 ≤ c m from a)
        rw [Nat.succ_mul] at v
        omega
      · exact a
      · have v := Nat.mul_le_mul_right (X m) (show c m+1 ≤ b m from a)
        rw [Nat.succ_mul] at v
        omega
    rw [same] at eq
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with q|q
    · exact ih (by omega) (Nat.add_right_cancel eq) _ q
    · rwa [q]

def raw (G : ℕ → ℕ → ℕ) (A D : ℕ → ℕ) (i j : ℕ) :=
  2^G i j * 3^(A j + D j - G i j)

def coeff (G : ℕ → ℕ → ℕ) (A D : ℕ → ℕ) (i j : ℕ) :=
  2^(G i j - A j) * 3^(A j + D j - G i j)

def feature (G : ℕ → ℕ → ℕ) (A D d : ℕ → ℕ) (n j : ℕ) :=
  ∑ i ∈ range n, d i * coeff G A D i j

def state (V G : ℕ → ℕ → ℕ) (A D d : ℕ → ℕ) (n j : ℕ) :=
  ∑ i ∈ range n, d i * raw G A D i j * V i j

variable (h : Rows n k V G A D)
include h

private theorem coeff_bound {i j : ℕ} (hi : i < n) (hj : j ≤ k) :
    coeff G A D i j ≤ 3^D j := by
  obtain ⟨l,u⟩ := h.band i hi j hj
  unfold coeff
  calc
    _ ≤ 3^(G i j-A j) * 3^(A j+D j-G i j) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide) _)
    _ = _ := by rw [← pow_add,show G i j-A j+(A j+D j-G i j)=D j by omega]

theorem feature_lt (hn : 0 < n) {d : ℕ → ℕ} (b : ∀ i < n, d i < M)
    (j : ℕ) (hj : j < k) : feature G A D d n j < n*M*3^D j := by
  have l : feature G A D d n j < ∑ _i ∈ range n, M * 3^D j := by
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hn.ne')
    intro i hi
    have m := mem_range.mp hi
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (coeff_bound h m hj.le))
      (Nat.mul_lt_mul_of_pos_right (b i m) (by positivity))
  simpa [mul_assoc] using l

private theorem raw_eq {i j : ℕ} (hi : i < n) (hj : j ≤ k) :
    raw G A D i j = 2^A j * coeff G A D i j := by
  have z := (h.band i hi j hj).1
  rw [raw,coeff,← mul_assoc,← pow_add,Nat.add_sub_of_le z]

private theorem raw_step {i j : ℕ} (hi : i < n) (hj : j < k) :
    3^(A (j+1)+D (j+1)) * raw G A D i j * (V i j + 1) =
      2 * 3^(A j+D j) * raw G A D i (j+1) * V i (j+1) := by
  have s := (h.band i hi j hj.le).2
  have t := (h.band i hi (j+1) hj).2
  obtain ⟨g,q,r⟩ := h.step i hi j hj
  have eq : 3^(A (j+1)+D (j+1)) * 3^(A j+D j-G i j) =
      3^(A j+D j) * 3^(A (j+1)+D (j+1)-G i (j+1)) * 3^g := by
    rw [← pow_add,← pow_add,← pow_add]
    congr 1
    omega
  unfold raw
  calc
    _ = 3^(A (j+1)+D (j+1)) * 3^(A j+D j-G i j) * 2^G i j * (V i j+1) := by ring
    _ = 3^(A j+D j) * 3^(A (j+1)+D (j+1)-G i (j+1)) * 2^G i j *
        (3^g * (V i j+1)) := by rw [eq]; ring
    _ = _ := by rw [← r,q,pow_add,pow_succ]; ring

private theorem state_step (d : ℕ → ℕ) {j : ℕ} (hj : j < k) :
    3^(A (j+1)+D (j+1)) * (state V G A D d n j + 2^A j * feature G A D d n j) =
      2 * 3^(A j+D j) * state V G A D d n (j+1) := by
  unfold state feature
  rw [Finset.mul_sum,← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have m := mem_range.mp hi
  calc
    _ = d i * (3^(A (j+1)+D (j+1)) * raw G A D i j * (V i j+1)) := by
      rw [raw_eq h m hj.le]
      ring
    _ = _ := by rw [raw_step h m hj]; ring

private theorem state_dvd (d : ℕ → ℕ) : 2^A k ∣ state V G A D d n k := by
  apply Finset.dvd_sum
  intro i hi
  rw [raw_eq h (mem_range.mp hi) le_rfl]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_right _ _) _) _

private theorem state_zero (d : ℕ → ℕ) :
    state V G A D d n 0 = 3^(A 0+D 0) * total (fun i => V i 0) d n := by
  rw [state,total,Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [raw,h.zero i (mem_range.mp hi),pow_zero,Nat.sub_zero]
  ring

theorem recover {b c : ℕ → ℕ} (eq : ∀ j < k, feature G A D b n j = feature G A D c n j) :
    total (fun i => V i 0) b n ≡ total (fun i => V i 0) c n [MOD 2^(k + A k)] := by
  have back (u j : ℕ) (v : u+j=k) :
      state V G A D b n j ≡ state V G A D c n j [MOD 2^(u + A k)] := by
    induction u generalizing j with
    | zero =>
      rw [zero_add, show j=k by omega]
      exact (state_dvd h b).modEq_zero_nat.trans (state_dvd h c).zero_modEq_nat
    | succ u ih =>
      have t : j < k := by omega
      have m := ((ih (j+1) (by omega)).mul_left (3^(A j+D j))).mul_left' 2
      rw [← mul_assoc,← mul_assoc (2:ℕ) (3^(A j+D j)) (state V G A D c n (j+1)),
        ← state_step h b t,← state_step h c t,eq j t,
        ← pow_succ',show u + A k + 1=u.succ+A k by omega] at m
      exact Nat.ModEq.add_right_cancel' _ (Nat.ModEq.cancel_left_of_coprime
        (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _) m)
  have m := back k 0 rfl
  rw [state_zero h,state_zero h] at m
  exact Nat.ModEq.cancel_left_of_coprime
    (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _) m

theorem count (hn : 0 < n) (sp : Spread n M (2^(k+A k)) (fun i => V i 0)) :
    M^n ≤ ∏ j : Fin k, n*M*3^D j := by
  let digit (d : Fin n → Fin M) (i : ℕ) := if hi : i<n then (d ⟨i,hi⟩).val else 0
  have b (d : Fin n → Fin M) (i : ℕ) (hi : i<n) : digit d i < M := by
    dsimp [digit]
    rw [dite_eq_left hi]
    exact (d _).isLt
  let f : (Fin n → Fin M) → ((j : Fin k) → Fin (n*M*3^D j)) :=
    fun d j => ⟨feature G A D (digit d) n j,feature_lt h hn (b d) _ j.isLt⟩
  have inj : Function.Injective f := by
    intro d d' v
    have a := recover h (b:=digit d) (c:=digit d') fun j t =>
      congrArg Fin.val (congrFun v ⟨j,t⟩)
    unfold Nat.ModEq at a
    rw [Nat.mod_eq_of_lt (total_lt sp (b d) hn),
      Nat.mod_eq_of_lt (total_lt sp (b d') hn)] at a
    have eq := digits_unique sp (b d) (b d') n le_rfl a
    ext i
    simpa [digit,i.isLt] using eq i i.isLt
  simpa only [Fintype.card_fun,Fintype.card_pi,Fintype.card_fin] using
    Fintype.card_le_of_injective f inj

theorem count_uniform {W : ℕ} (hn : 0 < n)
    (sp : Spread n M (2^(k+A k)) (fun i => V i 0))
    (bound : ∀ j < k, D j ≤ W) : M^n ≤ (n*M*3^W)^k := by
  apply (count h hn sp).trans
  calc
    _ ≤ ∏ _j : Fin k, n*M*3^W := by
      apply Finset.prod_le_prod
      intro j _
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (bound j j.isLt))
    _ = _ := by simp

#print axioms recover
#print axioms count
#print axioms count_uniform

end CollatzConjecture.HLScopeColumns
