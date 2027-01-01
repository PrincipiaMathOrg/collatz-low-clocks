import Collatz.Ledger.OddBlockDescent

/-!
# Equal packet sums that keep propagating

For q x(i+1) = p x(i) + b(i), p odd > q even > 0, a family of finite
subsets whose sums on b stay within distance q of each other must give
distinct sums on x. The bound uses only a finite window of rows.
-/

namespace CollatzConjecture.PacketCollision

open Finset

variable {p q M i j n K : ℕ} {x b : ℕ → ℕ} {A B : Finset ℕ}

structure Stream (p q M : ℕ) (x b : ℕ → ℕ) : Prop where
  odd : p % 2 = 1
  even : q % 2 = 0
  lower : 0 < q
  larger : q < p
  pos : 0 < x 0
  bound : ∀ i, b i ≤ M
  eq : ∀ i, q * x (i+1) = p * x i + b i

def row (x : ℕ → ℕ) (i : ℕ) (A : Finset ℕ) : ℕ := ∑ j ∈ A, x (i+j)
def weight (p q K : ℕ) (A : Finset ℕ) : ℕ := ∑ j ∈ A, p^j * q^(K-j)

theorem weight_parity (hp : p%2=1) (hq : q%2=0)
    (ha : ∀ j ∈ A, j ≤ K) : weight p q K A % 2 = if K ∈ A then 1 else 0 := by
  classical
  unfold weight
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a A h ih =>
    have he : ∀ j ∈ A, j ≤ K := fun j hj => ha j (mem_insert_of_mem hj)
    rw [sum_insert h, Nat.add_mod, ih he]
    by_cases e : K = a
    · subst a
      simp [h, Nat.pow_mod p K 2, hp]
    · have hlt : a < K := lt_of_le_of_ne (ha a (mem_insert_self _ _)) (Ne.symm e)
      have ht : q^(K-a) % 2 = 0 := by
        rw [Nat.pow_mod, hq, zero_pow (by omega : K-a ≠ 0)]
        rfl
      rw [Nat.mul_mod, ht]
      simp [e]
      split <;> decide

theorem weight_split (p q K : ℕ) (A : Finset ℕ) (ha : ∀ j ∈ A, j ≤ K+1) :
    weight p q (K+1) A = q * weight p q K (A.erase (K+1)) +
      if K+1 ∈ A then p^(K+1) else 0 := by
  have helper : weight p q (K+1) (A.erase (K+1)) = q * weight p q K (A.erase (K+1)) := by
    unfold weight
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro j hj
    have hne := (mem_erase.mp hj).1
    have hjK := ha j (mem_of_mem_erase hj)
    have le : j ≤ K := by omega
    rw [show K+1-j = K-j+1 by omega, pow_succ]
    ring
  by_cases he : K+1 ∈ A
  · rw [ite_eq_left he, ← helper]
    unfold weight
    simpa using (Finset.sum_erase_add _ (fun j => p^j * q^(K+1-j)) he).symm
  · rw [ite_eq_right he, add_zero, ← helper, erase_eq_of_notMem he]

theorem weight_last (hp : p%2=1) (hq : q%2=0)
    (ha : ∀ j ∈ A, j ≤ K) (hb : ∀ j ∈ B, j ≤ K)
    (h : weight p q K A = weight p q K B) : K ∈ A ↔ K ∈ B := by
  have e : weight p q K A % 2 = weight p q K B % 2 := congrArg (fun u => u%2) h
  rw [weight_parity hp hq ha, weight_parity hp hq hb] at e
  split_ifs at e <;> simp_all

theorem weight_inj (hp : p%2=1) (hq : q%2=0) (hq0 : 0<q)
    (ha : ∀ j ∈ A, j ≤ K) (hb : ∀ j ∈ B, j ≤ K)
    (h : weight p q K A = weight p q K B) : A = B := by
  induction K generalizing A B with
  | zero =>
    have mem := weight_last hp hq ha hb h
    ext j
    by_cases e : j = 0
    · subst j; exact mem
    · constructor
      · intro hj; have := ha _ hj; omega
      · intro hj; have := hb _ hj; omega
  | succ K ih =>
    have mem := weight_last hp hq ha hb h
    rw [weight_split _ _ _ _ ha, weight_split _ _ _ _ hb, if_congr mem rfl rfl] at h
    have h' := Nat.eq_of_mul_eq_mul_left hq0 (Nat.add_right_cancel h)
    have t : A.erase (K+1) = B.erase (K+1) := ih
      (by intro j hj; obtain ⟨e,jA⟩ := mem_erase.mp hj; have := ha _ jA; omega)
      (by intro j hj; obtain ⟨e,jB⟩ := mem_erase.mp hj; have := hb _ jB; omega) h'
    ext j
    by_cases e : j = K+1
    · subst j; exact mem
    · simpa [mem_erase, e] using (Finset.ext_iff.mp t j)

variable (h : Stream p q M x b)
include h

theorem grow (i : ℕ) : i < x i := by
  induction i with
  | zero => exact h.pos
  | succ i ih =>
    have gt : q * x i < p * x i := Nat.mul_lt_mul_of_pos_right h.larger (by omega)
    have t : q * x i < q * x (i+1) := by rw [h.eq]; omega
    have := Nat.lt_of_mul_lt_mul_left t
    omega

theorem estimate (i j : ℕ) :
    p^j*x i ≤ q^j*x (i+j) ∧ q^j*(x (i+j)+M) ≤ p^j*(x i+M) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e := h.eq (i+j)
    have step : q*(x (i+j+1)+M) ≤ p*(x (i+j)+M) := by
      have t := Nat.mul_le_mul_right M h.larger
      have g := h.bound (i+j)
      rw [Nat.succ_mul] at t
      rw [Nat.mul_add, e, Nat.mul_add]
      nlinarith only [t, g]
    rw [← Nat.add_assoc, pow_succ, pow_succ]
    constructor
    · calc
        _ = p * (p ^ j * x i) := by ring
        _ ≤ p * (q ^ j * x (i+j)) := Nat.mul_le_mul_left _ ih.1
        _ = q ^ j * (p * x (i+j)) := by ring
        _ ≤ q ^ j * (q * x (i+j+1)) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := by ring
    · calc
        _ = q ^ j * (q * (x (i+j+1)+M)) := by ring
        _ ≤ q ^ j * (p * (x (i+j)+M)) := Nat.mul_le_mul_left _ step
        _ = p * (q ^ j * (x (i+j)+M)) := by ring
        _ ≤ p * (p ^ j * (x i+M)) := Nat.mul_le_mul_left _ ih.2
        _ = _ := by ring


theorem row_estimate (i : ℕ) (ha : ∀ j ∈ A, j ≤ K) :
    weight p q K A * x i ≤ q^K * row x i A ∧
    q^K * row x i A ≤ weight p q K A * (x i + M) := by
  unfold weight row
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
  constructor
  · apply sum_le_sum
    intro j hj
    have t := Nat.mul_le_mul_left (q^(K-j)) (estimate h i j).1
    rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (ha j hj)] at t
    rw [mul_comm (p^j)]
    exact t
  · apply sum_le_sum
    intro j hj
    have t := Nat.mul_le_mul_left (q^(K-j)) (estimate h i j).2
    rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (ha j hj)] at t
    rw [mul_comm (p^j)]
    exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans t

theorem row_eqn (i : ℕ) (A : Finset ℕ) :
    q * row x (i+1) A = p * row x i A + row b i A := by
  unfold row
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [show i+1+j = i+j+1 by omega, h.eq]

theorem propagate (e : row x i A = row x i B)
    (lo : row b i A < row b i B + q) (hi : row b i B < row b i A + q) :
    row x (i+1) A = row x (i+1) B := by
  have t := row_eqn h i A
  have u := row_eqn h i B
  rw [e] at t
  rcases lt_trichotomy (row x (i+1) A) (row x (i+1) B) with l|r|l
  · have v := Nat.mul_le_mul_left q l
    rw [Nat.mul_succ] at v
    omega
  · exact r
  · have v := Nat.mul_le_mul_left q l
    rw [Nat.mul_succ] at v
    omega

theorem le_weight (e : row x i A = row x i B)
    (ha : ∀ j ∈ A, j ≤ K) (hb : ∀ j ∈ B, j ≤ K)
    (big : weight p q K B * M < x i) :
    weight p q K A ≤ weight p q K B := by
  have t := (row_estimate h i ha).1
  rw [e] at t
  have u := t.trans (row_estimate h i hb).2
  by_contra! bad
  have v := Nat.mul_le_mul_right (x i) bad
  rw [Nat.succ_mul] at v
  rw [Nat.mul_add] at u
  omega

theorem collision (ha : ∀ j ∈ A, j ≤ K) (hb : ∀ j ∈ B, j ≤ K)
    (e : row x 0 A = row x 0 B)
    (big : max (weight p q K A) (weight p q K B) * M < x n)
    (lo : ∀ i < n, row b i A < row b i B + q)
    (hi : ∀ i < n, row b i B < row b i A + q) : A = B := by
  have eqn : ∀ i ≤ n, row x i A = row x i B := by
    intro i
    induction i with
    | zero => exact fun _ => e
    | succ i ih =>
      intro t
      exact propagate h (ih (by omega)) (lo i t) (hi i t)
  have g := eqn n le_rfl
  exact weight_inj h.odd h.even h.lower ha hb (le_antisymm
    (le_weight h g ha hb ((Nat.mul_le_mul_right M (le_max_right _ _)).trans_lt big))
    (le_weight h g.symm hb ha ((Nat.mul_le_mul_right M (le_max_left _ _)).trans_lt big)))

theorem separated (ha : ∀ j ∈ A, j ≤ K) (hb : ∀ j ∈ B, j ≤ K)
    (e : row x 0 A = row x 0 B)
    (lo : ∀ i, row b i A < row b i B + q)
    (hi : ∀ i, row b i B < row b i A + q) : A = B :=
  collision h ha hb e (grow h _) (fun i _ => lo i) (fun i _ => hi i)

/-- A family of choices with row diameter below the modulus injects into
the possible initial subset sums. -/
theorem count (F : Finset (Finset ℕ)) (sub : ∀ A ∈ F, A ⊆ range n)
    (spread : ∀ A ∈ F, ∀ B ∈ F, ∀ i, row b i A < row b i B + q) :
    F.card ≤ row x 0 (range n) + 1 := by
  rw [← card_range (row x 0 (range n) + 1)]
  refine card_le_card_of_injOn (row x 0) ?_ ?_
  · intro A a
    apply mem_range.mpr
    exact Nat.lt_succ_of_le (sum_le_sum_of_subset (sub A a))
  · intro A a B b e
    exact separated (K:=n) h
      (fun _ hj => (mem_range.mp (sub A a hj)).le)
      (fun _ hj => (mem_range.mp (sub B b hj)).le)
      e (spread A a B b) (spread B b A a)

theorem total (n : ℕ) : row x 0 (range n) + 1 ≤ q * x n := by
  induction n with
  | zero =>
    simp [row]
    exact Nat.mul_pos h.lower h.pos
  | succ n ih =>
    have t := Nat.mul_le_mul_right (x n) h.larger
    rw [Nat.succ_mul] at t
    unfold row at *
    rw [sum_range_succ, zero_add, h.eq]
    omega

omit h in
theorem powers {a b C n : ℕ} (ha : 0 < a) (hab : a < b) (hn : a*C<n) :
    C*a^n < b^n := by
  have e (k : ℕ) : (a+k)*a^k ≤ a*b^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      calc
        _ ≤ (a+k)*a^k*(a+1) := by
          have t : 0 ≤ k*a^k := Nat.zero_le _
          nlinarith only [t]
        _ ≤ (a+k)*a^k*b := Nat.mul_le_mul_left _ hab
        _ ≤ a*b^k*b := Nat.mul_le_mul_right _ ih
        _ = _ := by ring
  have t := Nat.mul_lt_mul_of_pos_right (show a*C<a+n by omega) (pow_pos ha n)
  rw [mul_assoc] at t
  exact Nat.lt_of_mul_lt_mul_left (t.trans_le (e n))

theorem small (rate : p^2 < 2*q^2) (hn : p^2*(q*(x 0+M)) < n) :
    q * x (2*n) < 2^n := by
  have hp : 0 < p := h.lower.trans h.larger
  have u := powers (pow_pos hp 2) rate hn
  rw [mul_pow, ← pow_mul, ← pow_mul] at u
  have t := (estimate h 0 (2*n)).2
  rw [zero_add] at t
  apply Nat.lt_of_mul_lt_mul_left (a:=q^(2*n))
  calc
    _ = q * (q^(2*n) * x (2*n)) := by ring
    _ ≤ q * (p^(2*n) * (x 0+M)) := Nat.mul_le_mul_left _
      ((Nat.mul_le_mul_left _ (Nat.le_add_right _ M)).trans t)
    _ = (q*(x 0+M))*p^(2*n) := by ring
    _ < _ := by rw [mul_comm (q^(2*n))]; exact u

def picks (f : Fin n × Bool → ℕ) (u : Fin n → Bool) : Finset ℕ :=
  univ.image fun j => f (j,u j)

omit h in
theorem picks_inj {f : Fin n × Bool → ℕ} (hf : Function.Injective f) :
    Function.Injective (picks f) := by
  intro u v e
  funext j
  have t : f (j,u j) ∈ picks f v := by
    rw [← e]
    exact mem_image.mpr ⟨j, mem_univ _, rfl⟩
  obtain ⟨k,_,hk⟩ := mem_image.mp t
  obtain ⟨rfl,g⟩ := Prod.mk.inj (hf hk)
  exact g.symm

omit h in
theorem picks_row (b : ℕ → ℕ) {f : Fin n × Bool → ℕ} (hf : Function.Injective f)
    (i : ℕ) (u : Fin n → Bool) :
    row b i (picks f u) = ∑ j : Fin n, b (i+f (j,u j)) := by
  unfold row picks
  rw [Finset.sum_image]
  intro j _ k _ e
  exact (Prod.mk.inj (hf e)).1

def variation (b : ℕ → ℕ) (i : ℕ) (f : Fin n × Bool → ℕ) : ℕ :=
  ∑ j : Fin n, Nat.dist (b (i+f (j,true))) (b (i+f (j,false)))

omit h in
theorem variation_le (b : ℕ → ℕ) {f : Fin n × Bool → ℕ} (hf : Function.Injective f)
    (i : ℕ) (u v : Fin n → Bool) :
    row b i (picks f u) ≤ row b i (picks f v) + variation b i f := by
  rw [picks_row b hf, picks_row b hf]
  unfold variation
  rw [← sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  unfold Nat.dist
  cases u j <;> cases v j <;> omega

/-- Every sufficiently large matching has a later row with large total
variation. The matching need not consist of adjacent pairs. -/
theorem matching (rate : p^2 < 2*q^2) (hn : p^2*(q*(x 0+M)) < n)
    (f : Fin n × Bool → ℕ) (hf : Function.Injective f) (lt : ∀ j, f j < 2*n) :
    ∃ i, q ≤ variation b i f := by
  by_contra! bad
  let F := univ.image (picks f)
  have sub : ∀ A ∈ F, A ⊆ range (2*n) := by
    intro A a
    obtain ⟨u,_,rfl⟩ := mem_image.mp a
    intro j hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (lt _)
  have spread : ∀ A ∈ F, ∀ B ∈ F, ∀ i, row b i A < row b i B + q := by
    intro A a B d i
    obtain ⟨u,_,rfl⟩ := mem_image.mp a
    obtain ⟨v,_,rfl⟩ := mem_image.mp d
    exact (variation_le b hf i u v).trans_lt (Nat.add_lt_add_left (bad i) _)
  have r := ((count h F sub spread).trans (total h (2*n))).trans_lt (small h rate hn)
  unfold F at r
  rw [card_image_of_injective _ (picks_inj hf), card_univ] at r
  simp at r


/-- Exact agreement of row sums for the first n times forces agreement of
the initial sums modulo q^n when p and q are coprime. -/
theorem congr (cop : Nat.Coprime q p)
    (same : ∀ i < n, row b i A = row b i B) :
    q^n ∣ row x 0 A - row x 0 B := by
  have t : ∀ k ≤ n, q^k * (row x k A - row x k B) =
      p^k * (row x 0 A - row x 0 B) := by
    intro k
    induction k with
    | zero => intro; simp
    | succ k ih =>
      intro d
      have v : q * (row x (k+1) A - row x (k+1) B) =
          p * (row x k A - row x k B) := by
        rw [Nat.mul_sub, row_eqn h, row_eqn h, same k d, Nat.mul_sub]
        omega
      rw [pow_succ, pow_succ, mul_assoc, v]
      calc
        _ = p * (q^k * (row x k A - row x k B)) := by ring
        _ = _ := by rw [ih (by omega)]; ring
  apply ((cop.pow_left n).pow_right n).dvd_of_dvd_mul_left
  exact ⟨_,(t n le_rfl).symm⟩

theorem same_start (cop : Nat.Coprime q p)
    (same : ∀ i < n, row b i A = row b i B)
    (price : max (row x 0 A) (row x 0 B) < q^n) : row x 0 A = row x 0 B := by
  have t := congr h cop same
  have u := congr (A:=B) (B:=A) h cop (fun i g => (same i g).symm)
  rcases lt_trichotomy (row x 0 A) (row x 0 B) with l|r|l
  · have := Nat.le_of_dvd (by omega) u; omega
  · exact r
  · have := Nat.le_of_dvd (by omega) t; omega

/-- A large enough difference between two rational digit polynomials rules
out an exact match of the corresponding initial packet sums. -/
theorem prefix_gap (cop : Nat.Coprime q p)
    (ha : ∀ j ∈ A, j ≤ K) (hb : ∀ j ∈ B, j ≤ K)
    (price : max (row x 0 A) (row x 0 B) < q^n)
    (gap : weight p q K B * (x 0+M) < weight p q K A * x 0) :
    ∃ i < n, row b i A ≠ row b i B := by
  by_contra! bad
  have g := same_start h cop bad price
  have u := (row_estimate h 0 ha).1
  rw [g] at u
  exact gap.not_ge (u.trans (row_estimate h 0 hb).2)

/-- A short exact match followed by a longer approximate match is enough. -/
theorem mixed (cop : Nat.Coprime q p) {r : ℕ}
    (ha : ∀ j ∈ A, j ≤ K) (hb : ∀ j ∈ B, j ≤ K)
    (same : ∀ i < r, row b i A = row b i B)
    (price : max (row x 0 A) (row x 0 B) < q^r)
    (big : max (weight p q K A) (weight p q K B) * M < x n)
    (lo : ∀ i, r ≤ i → i < n → row b i A < row b i B + q)
    (hi : ∀ i, r ≤ i → i < n → row b i B < row b i A + q) : A = B := by
  have hq := h.lower
  apply collision h ha hb (same_start h cop same price) big
  · intro i d
    by_cases t : i < r
    · rw [same i t]; omega
    · exact lo i (by omega) d
  · intro i d
    by_cases t : i < r
    · rw [same i t]; omega
    · exact hi i (by omega) d

def TwelveOrTwentyOne (x : ℕ → ℕ) : Prop :=
  ∀ i, OddBlockDescent.A (x i) (x (i+1)) ∨
    ∃ t, OddBlockDescent.Two (x i) t ∧ OddBlockDescent.One t (x (i+1))

def digit (x : ℕ → ℕ) (i : ℕ) : ℕ := if 8*x (i+1) = 9*x i+5 then 0 else 1

omit h in
theorem hart (g : TwelveOrTwentyOne x) :
    Stream 9 8 1 (fun i => (x i+5)/2) (digit x) := by
  refine ⟨by decide, by decide, by decide, by decide, by omega, ?_, ?_⟩
  · intro i
    unfold digit
    split <;> omega
  · intro i
    unfold digit
    rcases g i with eq | ⟨t,⟨o,e1,_⟩,⟨_,e2,o'⟩⟩
    · obtain ⟨o,e,o'⟩ := OddBlockDescent.A.iff_eq.mp eq
      split <;> omega
    · split <;> omega

omit h in
theorem hart_matching (g : TwelveOrTwentyOne x)
    (hn : 648*((x 0+5)/2+1)<n)
    (f : Fin n × Bool → ℕ) (hf : Function.Injective f) (lt : ∀ j, f j < 2*n) :
    ∃ i, 8 ≤ variation (digit x) i f :=
  matching (hart g) (by decide) (by dsimp; omega) f hf lt

def Matchable (b : ℕ → ℕ) (q : ℕ) : Prop :=
  ∀ N, ∃ n > N, ∃ f : Fin n × Bool → ℕ, Function.Injective f ∧
    (∀ j, f j < 2*n) ∧ ∀ i, variation b i f < q

omit h in
theorem hart_impossible (g : TwelveOrTwentyOne x) : ¬ Matchable (digit x) 8 := by
  intro t
  obtain ⟨_,hn,f,hf,lt,low⟩ := t (648*((x 0+5)/2+1))
  obtain ⟨i,e⟩ := hart_matching g hn f hf lt
  exact e.not_gt (low i)

#print axioms weight_parity
#print axioms weight_split
#print axioms weight_last
#print axioms weight_inj
#print axioms grow
#print axioms estimate
#print axioms row_estimate
#print axioms row_eqn
#print axioms propagate
#print axioms le_weight
#print axioms collision
#print axioms separated
#print axioms count
#print axioms total
#print axioms powers
#print axioms small
#print axioms picks_inj
#print axioms picks_row
#print axioms variation_le
#print axioms matching
#print axioms congr
#print axioms same_start
#print axioms prefix_gap
#print axioms mixed
#print axioms hart
#print axioms hart_matching
#print axioms hart_impossible

end CollatzConjecture.PacketCollision
