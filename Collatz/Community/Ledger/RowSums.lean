import Mathlib
/-!
Counting correction vectors of overlapping rows as in n-6f14ec9354.
All intervals are finite. The integers A,B in the application are 8^L,9^L.
-/

namespace CollatzConjecture.RowSums

private theorem count {N M : Nat} (f : Nat → Nat) (bnd : ∀ i, i < N → f i < M)
    (inj : ∀ i j, i < N → j < N → f i = f j → i = j) : N ≤ M := by
  have hn : ((List.range N).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ List.pairwise_lt_range
    intro a b ha hb h e
    exact (Nat.ne_of_lt h) (inj a b (List.mem_range.mp ha) (List.mem_range.mp hb) e)
  have hs : (List.range N).map f ⊆ List.range M := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (bnd i (List.mem_range.mp hi))
  simpa using hn.length_le_of_subset hs

def pack (b : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f n + b * pack b f n

private theorem join_lt {x b y m : Nat} (hx : x < b) (hy : y < m) :
    x + b*y < b*m := by
  have e := Nat.mul_le_mul_left b hy
  rw [Nat.mul_succ] at e
  omega

private theorem split {x y b u v : Nat} (hx : x < b) (hy : y < b)
    (e : x+b*u = y+b*v) : x = y ∧ u = v := by
  have a := congrArg (· % b) e
  have c := congrArg (· / b) e
  have hb : 0 < b := by omega
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at a
  simp only [Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy] at c
  omega

private theorem pack_lt {b n : Nat} {f : Nat → Nat} (hf : ∀ i, i < n → f i < b) :
    pack b f n < b^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, Nat.pow_succ, Nat.mul_comm _ b]
    exact join_lt (hf n (by omega)) (ih (fun i hi => hf i (by omega)))

private theorem unpack {b n : Nat} {f g : Nat → Nat}
    (hf : ∀ i, i < n → f i < b) (hg : ∀ i, i < n → g i < b)
    (e : pack b f n = pack b g n) : ∀ i, i < n → f i = g i := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h := split (hf n (by omega)) (hg n (by omega)) e
    intro i hi
    by_cases ht : i = n
    · subst i; exact h.1
    exact ih (fun j hj => hf j (by omega)) (fun j hj => hg j (by omega)) h.2 i (by omega)

/-- The k digits of the number r give the weights on consecutive entries of f. -/
def agg (D : Nat) (f : Nat → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, r => agg D f n (r/D) + f n * (r%D)

private theorem small {D k : Nat} {z : Nat → Nat} (hz : 0 < z 0)
    (hg : ∀ i, i < k → D * z i ≤ z (i+1)) (hd : 0 < D) (r : Nat) :
    agg D z k r < z k := by
  induction k generalizing r with
  | zero => exact hz
  | succ k ih =>
    rw [agg]
    have h := join_lt (ih (fun i hi => hg i (by omega)) (r/D)) (Nat.mod_lt r hd)
    rw [Nat.mul_comm (z k) D] at h
    exact Nat.lt_of_lt_of_le h (hg k (by omega))

private theorem unique {D k : Nat} {z : Nat → Nat} (hz : 0 < z 0)
    (hg : ∀ i, i < k → D * z i ≤ z (i+1)) (hd : 0 < D)
    {r s : Nat} (hr : r < D^k) (hs : s < D^k) (e : agg D z k r = agg D z k s) :
    r = s := by
  induction k generalizing r s with
  | zero => simp only [Nat.pow_zero] at *; omega
  | succ k ih =>
    have h : ∀ i, i < k → D * z i ≤ z (i+1) := fun i hi => hg i (by omega)
    have t := split (small hz h hd (r/D)) (small hz h hd (s/D)) e
    rw [Nat.pow_succ] at hr hs
    have ht := ih h ((Nat.div_lt_iff_lt_mul hd).mpr hr) ((Nat.div_lt_iff_lt_mul hd).mpr hs) t.1
    have er := Nat.mod_add_div r D
    rw [ht, t.2, Nat.mod_add_div] at er
    exact er.symm

private theorem bound {D k C : Nat} (hd : 0 < D) (r : Nat) (f : Nat → Nat)
    (hf : ∀ i, i < k → f i ≤ C) : agg D f k r ≤ C * (k*(D-1)) := by
  induction k generalizing r with
  | zero => simp [agg]
  | succ k ih =>
    rw [agg, Nat.succ_mul, Nat.mul_add]
    exact Nat.add_le_add (ih (r/D) (fun i hi => hf i (by omega)))
      (Nat.mul_le_mul (hf k (by omega)) (by have := Nat.mod_lt r hd; omega))

private theorem scaled {D k a b : Nat} {f g p : Nat → Nat}
    (h : ∀ i, i < k → a * f i = b * g i + p i) (r : Nat) :
    a * agg D f k r = b * agg D g k r + agg D p k r := by
  induction k generalizing r with
  | zero => simp [agg]
  | succ k ih =>
    have u := ih (fun i hi => h i (by omega)) (r/D)
    have v := h k (by omega)
    simp only [agg]
    grind

private theorem cancel {A B w : Nat} (hc : A.Coprime B)
    (s t e : Nat → Nat)
    (hs : ∀ j, j < w → A * s (j+1) = B * s j + e j)
    (ht : ∀ j, j < w → A * t (j+1) = B * t j + e j) :
    A^w ∣ s 0 - t 0 := by
  induction w generalizing s t e with
  | zero => simp
  | succ w ih =>
    have h := ih (fun i => s (i+1)) (fun i => t (i+1)) (fun i => e (i+1))
      (fun j hj => hs (j+1) (by omega)) (fun j hj => ht (j+1) (by omega))
    apply (hc.pow_left (w+1)).dvd_of_dvd_mul_left
    rw [Nat.pow_succ, Nat.mul_comm _ A, Nat.mul_sub, ← Nat.add_sub_add_right _ (e 0) _,
      ← hs 0 (by omega), ← ht 0 (by omega), ← Nat.mul_sub]
    exact Nat.mul_dvd_mul (Nat.dvd_refl A) h

/-- Finite injection of all weight vectors into w consecutive weighted corrections. -/
theorem overlap {A B D k w : Nat} {z c : Nat → Nat}
    (hc : A.Coprime B) (hz : 0 < z 0) (hd : 0 < D)
    (grow : ∀ i, i < k → D*z i ≤ z (i+1))
    (budget : z k ≤ A^w)
    (rec : ∀ i, i < k+w-1 → A*z (i+1) = B*z i + c i)
    {r s : Nat} (hr : r < D^k) (hs : s < D^k)
    (eq : ∀ j, j < w → agg D (fun i => c (i+j)) k r = agg D (fun i => c (i+j)) k s) :
    r = s := by
  let S := fun m j => agg D (fun i => z (i+j)) k m
  let E := fun j => agg D (fun i => c (i+j)) k s
  have step (m j : Nat) (hj : j < w) :
      A*S m (j+1) = B*S m j + agg D (fun i => c (i+j)) k m := by
    apply scaled
    intro i hi
    rw [← Nat.add_assoc]
    exact rec (i+j) (by omega)
  have ur : ∀ j, j < w → A*S r (j+1) = B*S r j + E j :=
    fun j hj => (step r j hj).trans (by rw [eq j hj])
  have us : ∀ j, j < w → A*S s (j+1) = B*S s j + E j := step s
  have h1 : S r 0 < A^w := Nat.lt_of_lt_of_le (small hz grow hd r) budget
  have h2 : S s 0 < A^w := Nat.lt_of_lt_of_le (small hz grow hd s) budget
  have e1 := Nat.eq_zero_of_dvd_of_lt (cancel hc (S r) (S s) E ur us) (by omega)
  have e2 := Nat.eq_zero_of_dvd_of_lt (cancel hc (S s) (S r) E us ur) (by omega)
  apply unique hz grow hd hr hs
  exact (show S r 0 = S s 0 by omega)

/-- The correction vector is determined by the total weight, and a code
with `m` possible values per column. This bounds the number of weights. -/
theorem vector_count {A B D k w m : Nat} {z c : Nat → Nat}
    (hc : A.Coprime B) (hz : 0 < z 0) (hd : 0 < D)
    (grow : ∀ i, i < k → D*z i ≤ z (i+1))
    (budget : z k ≤ A^w)
    (rec : ∀ i, i < k+w-1 → A*z (i+1) = B*z i + c i)
    (code : Nat → Nat → Nat) (size : ∀ r j, j < w → code r j < m)
    (decode : ∀ r s j, j < w →
      agg D (fun _ => 1) k r = agg D (fun _ => 1) k s →
      code r j = code s j →
      agg D (fun i => c (i+j)) k r = agg D (fun i => c (i+j)) k s) :
    D^k ≤ (k*(D-1)+1) * m^w := by
  let mass := fun r => agg D (fun _ => 1) k r
  have bm (r) : mass r < k*(D-1)+1 := by
    have b := bound (k := k) (C := 1) hd r (fun _ => 1) (fun _ _ => Nat.le_refl _)
    simpa [mass] using Nat.lt_succ_of_le b
  let out := fun r => mass r + (k*(D-1)+1)*pack m (code r) w
  apply count out
  · exact fun i _ => join_lt (bm i) (pack_lt (size i))
  intro i j hi hj he
  have h := split (bm i) (bm j) he
  apply overlap hc hz hd grow budget rec hi hj
  exact fun l hl => decode i j l hl h.1 (unpack (size i) (size j) h.2 l hl)

def dot (v f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => dot v f i + v i*f i

private theorem agg_dot {v : Nat → Nat} {f : Nat → Nat → Nat} {D k r : Nat}
    (s : Nat) :
    agg D (fun i => dot v (f i) s) k r =
      dot v (fun j => agg D (fun i => f i j) k r) s := by
  induction s with
  | zero =>
    induction k generalizing r with
    | zero => simp [agg, dot]
    | succ k ih => rw [agg, ih]; simp only [dot, Nat.zero_mul, Nat.add_zero]
  | succ s ih =>
    have h := scaled (a := 1) (b := v s) (D := D) (k := k)
      (f := fun i => dot v (f i) (s+1)) (g := fun i => f i s)
      (p := fun i => dot v (f i) s) (fun i _ => by simp [dot, Nat.add_comm]) r
    rw [Nat.one_mul, ih, Nat.add_comm (v s * _)] at h
    exact h

/-- A translated box of correction values: the variable part has one
coordinate at most C and s further binary coordinates. In a suffix list,
subtract its minimum correction and use one indicator per other correction. -/
theorem suffix_count {A B D k w s C : Nat} {z c : Nat → Nat}
    (hc : A.Coprime B) (hz : 0 < z 0) (hd : 0 < D)
    (grow : ∀ i, i < k → D*z i ≤ z (i+1))
    (budget : z k ≤ A^w)
    (rec : ∀ i, i < k+w-1 → A*z (i+1) = B*z i + c i)
    (u b : Nat) (v f : Nat → Nat) (g : Nat → Nat → Nat)
    (hf : ∀ i, i < k+w-1 → f i ≤ C)
    (hg : ∀ i, i < k+w-1 → ∀ l, l < s → g i l ≤ 1)
    (decomp : ∀ i, i < k+w-1 → c i = u*f i + (b + dot v (g i) s)) :
    D^k ≤ (k*(D-1)+1) * ((C*(k*(D-1))+1) * (k*(D-1)+1)^s)^w := by
  let T := k*(D-1)
  let F := fun r j => agg D (fun i => f (i+j)) k r
  let G := fun r j l => agg D (fun i => g (i+j) l) k r
  let code := fun r j => F r j + (C*T+1)*pack (T+1) (G r j) s
  have bf (r j) (hj : j < w) : F r j < C*T+1 :=
    Nat.lt_succ_of_le (bound hd r _ (fun i hi => hf (i+j) (by omega)))
  have bg (r j) (hj : j < w) (l) (hl : l < s) : G r j l < T+1 := by
    have h := bound (k := k) hd r _ (fun i hi => hg (i+j) (by omega) l hl)
    rw [Nat.one_mul] at h
    exact Nat.lt_succ_of_le h
  have form (r j) (hj : j < w) :
      agg D (fun i => c (i+j)) k r =
        u*F r j + (b*agg D (fun _ => 1) k r + dot v (G r j) s) := by
    have h := scaled (D := D) (k := k) (a := 1) (b := u) (f := fun i => c (i+j))
      (g := fun i => f (i+j)) (p := fun i => b + dot v (g (i+j)) s)
      (fun i hi => by rw [Nat.one_mul]; exact decomp (i+j) (by omega)) r
    have h' := scaled (D := D) (k := k) (a := 1) (b := b)
      (f := fun i => b + dot v (g (i+j)) s) (g := fun _ => 1)
      (p := fun i => dot v (g (i+j)) s) (fun i _ => by simp) r
    rw [Nat.one_mul] at h'
    rw [Nat.one_mul, h', agg_dot (f := fun i => g (i+j))] at h
    exact h
  apply vector_count hc hz hd grow budget rec code
  · exact fun r j hj => join_lt (bf r j hj) (pack_lt (bg r j hj))
  intro r r' j hj hm he
  have e := split (bf r j hj) (bf r' j hj) he
  have a := unpack (bg r j hj) (bg r' j hj) e.2
  have hd' : ∀ n, n ≤ s → dot v (G r j) n = dot v (G r' j) n := by
    intro n
    induction n with
    | zero => intro; rfl
    | succ n ih =>
      intro hn
      rw [dot, dot, ih (by omega), a n (by omega)]
  rw [form r j hj, form r' j hj, hm, e.1, hd' s (Nat.le_refl _)]


/-- Obtain the preceding count from the actual affine recurrence and
a size bound on the first value. For 9/8 take A = 8^L, B = 9^L,
D = H+1, and M = 1 for normalized or 3 for unnormalized states. -/
theorem initial_count {A B D k w s C M : Nat} {z c : Nat → Nat}
    (hc : A.Coprime B) (ha : 0 < A) (hz : 0 < z 0) (hd : 0 < D)
    (hw : 0 < w) (hdA : A*D ≤ B)
    (rec : ∀ i, i < k+w-1 → A*z (i+1) = B*z i + c i)
    (carry : ∀ i, i < k → c i + A*M ≤ B*M)
    (size : B^k*(z 0 + M) ≤ A^k*A^w)
    (u b : Nat) (v f : Nat → Nat) (g : Nat → Nat → Nat)
    (hf : ∀ i, i < k+w-1 → f i ≤ C)
    (hg : ∀ i, i < k+w-1 → ∀ l, l < s → g i l ≤ 1)
    (decomp : ∀ i, i < k+w-1 → c i = u*f i + (b + dot v (g i) s)) :
    D^k ≤ (k*(D-1)+1) * ((C*(k*(D-1))+1) * (k*(D-1)+1)^s)^w := by
  have grow : ∀ i, i < k → D*z i ≤ z (i+1) := by
    intro i hi
    apply Nat.le_of_mul_le_mul_left _ ha
    rw [← Nat.mul_assoc, rec i (by omega)]
    exact Nat.le_trans (Nat.mul_le_mul_right (z i) hdA) (Nat.le_add_right _ _)
  have hh : ∀ n, n ≤ k → A^n*(z n + M) ≤ B^n*(z 0 + M) := by
    intro n
    induction n with
    | zero => intro; exact Nat.le_refl _
    | succ n ih =>
      intro hn
      have step : A*(z (n+1) + M) ≤ B*(z n + M) := by
        rw [Nat.mul_add, rec n (by omega), Nat.mul_add B, Nat.add_assoc]
        exact Nat.add_le_add_left (carry n hn) _
      rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc]
      apply Nat.le_trans (Nat.mul_le_mul_left _ step)
      rw [Nat.mul_left_comm, Nat.mul_comm (B^n), Nat.mul_assoc]
      exact Nat.mul_le_mul_left B (ih (by omega))
  have bud : z k ≤ A^w := by
    have h := Nat.le_trans (hh k (Nat.le_refl _)) size
    exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_mul_le_mul_left h (Nat.pow_pos ha))
  exact suffix_count hc hz hd grow bud rec u b v f g hf hg decomp

#print axioms initial_count

#print axioms overlap
#print axioms suffix_count

end CollatzConjecture.RowSums
