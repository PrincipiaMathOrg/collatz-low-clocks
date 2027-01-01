import Collatz.Basic

/-!
# A reversal forces changes in separated bands of binary odd steps

For an odd state the permitted steps are H(x) = (3x+1)/2 and L(x) = (3x+1)/4.
A constant band at distance k gives an approximation with denominator dividing
3^k on the future side or 4^k on the past side.  At a reversal z = 2^r x + t,
the precision makes this an exact equation.  The direction of the inequality
is essential: the future z approximation would have to lie strictly below
the smallest inverse image with its denominator.
-/

namespace CollatzConjecture.BinaryReversal

variable {k h r q s : ℕ} {x y z w t f g : ℤ}

/-- k odd steps, without imposing additional size conditions. -/
inductive Path : ℕ → ℤ → ℤ → Prop
  | nil {x : ℤ} : Path 0 x x
  | cons {k : ℕ} {x y z c : ℤ} (hc : c = 2 ∨ c = 4) (he : c*y = 3*x+1)
      (rest : Path k y z) : Path (k+1) x z

def High (k : ℕ) (x y : ℤ) := 2^k * (y+1) = 3^k * (x+1)
def Low (k : ℕ) (x y : ℤ) := 4^k * (y-1) = 3^k * (x-1)
def Flat (k : ℕ) (x y : ℤ) := High k x y ∨ Low k x y

/-- Numerator over 3^k of an inverse word applied to either center. -/
inductive Front : ℕ → ℤ → Prop
  | seed {v : ℤ} (h : v = -1 ∨ v = 1) : Front 0 v
  | step {k : ℕ} {v c : ℤ} (hc : c = 2 ∨ c = 4) (p : Front k v) :
      Front (k+1) (c*v-3^k)

theorem Front.bounds (a : Front k f) :
    (3:ℤ)^k - 2*4^k ≤ f ∧ f ≤ 3^k := by
  induction a with
  | seed hv => simp only [pow_zero]; omega
  | @step k v c hc p ih =>
    rw [pow_succ, pow_succ]
    have : (3:ℤ)^k ≤ 4^k := by gcongr; norm_num
    have := show 0 ≤ (3:ℤ)^k by positivity
    rcases hc with rfl | rfl <;> omega

/-- A factor of three can be removed by discarding a step that fixed the center. -/
theorem Front.shrink (a : Front (k+1) f) (hd : (3:ℤ) ∣ f) :
    ∃ v, Front k v ∧ f = 3*v := by
  induction k generalizing f with
  | zero =>
    cases a with
    | @step _ v c hc p =>
      cases p with
      | seed hv =>
        simp only [pow_zero] at *
        rcases hc with rfl | rfl <;> rcases hv with rfl | rfl
        · exact ⟨-1, .seed (.inl rfl), by norm_num⟩
        · norm_num at hd
        · norm_num at hd
        · exact ⟨1, .seed (.inr rfl), by norm_num⟩
  | succ k ih =>
    cases a with
    | @step _ v c hc p =>
      have hv : 3 ∣ v := by
        rw [pow_succ] at hd
        rcases hc with rfl | rfl <;> omega
      obtain ⟨b, hb, rfl⟩ := ih p hv
      exact ⟨c*b-3^k, .step hc hb, by rw [pow_succ]; ring⟩

theorem Front.cancel (a : Front (s+q) f) (hd : (3:ℤ)^s ∣ f) :
    ∃ v, Front q v ∧ f = 3^s*v := by
  induction s generalizing f with
  | zero => exact ⟨f, by simpa using a, by simp⟩
  | succ s ih =>
    rw [Nat.succ_add] at a
    rw [pow_succ'] at hd
    obtain ⟨v,hv,rfl⟩ := a.shrink (dvd_trans (dvd_mul_right _ _) hd)
    have hp : (3:ℤ)^s ∣ v := (mul_dvd_mul_iff_left (by norm_num : (3:ℤ) ≠ 0)).mp hd
    obtain ⟨b,hb,rfl⟩ := ih hv hp
    exact ⟨b, hb, by rw [pow_succ',mul_assoc]⟩

theorem Front.least (a : Front (s+q) f) (hd : (3:ℤ)^s ∣ f) :
    (3:ℤ)^s * (3^q - 2*4^q) ≤ f := by
  obtain ⟨v,hv,rfl⟩ := a.cancel hd
  exact mul_le_mul_of_nonneg_left hv.bounds.1 (by positivity)

theorem Path.front (a : Path k x y) (hc : f = -1 ∨ f = 1)
    (hd : (2:ℤ)^h ∣ y-f) :
    ∃ v, Front k v ∧ (2:ℤ)^(k+h) ∣ 3^k*x-v := by
  induction a with
  | nil => exact ⟨f, .seed hc, by simpa using hd⟩
  | @cons k x y z c he eq rest ih =>
    obtain ⟨v,hv,qv⟩ := ih hd
    refine ⟨c*v-3^k, .step he hv, ?_⟩
    rw [Nat.succ_add, pow_succ' (2:ℤ), pow_succ (3:ℤ)]
    have ident : (3:ℤ)^k * 3*x-(c*v-3^k) = c*(3^k*y-v) := by
      linear_combination -(3:ℤ)^k * eq
    rw [ident]
    exact mul_dvd_mul (by rcases he with rfl|rfl <;> norm_num) qv

private theorem cop2 (k l : ℕ) : IsCoprime ((2:ℤ)^k) (3^l) := by
  have p : IsCoprime (2:ℤ) 3 := ⟨-1,1,by norm_num⟩
  exact p.pow_left.pow_right

private theorem cop4 (k l : ℕ) : IsCoprime ((4:ℤ)^k) (3^l) := by
  have p : IsCoprime (4:ℤ) 3 := ⟨1,-1,by norm_num⟩
  exact p.pow_left.pow_right

theorem High.start (a : High k x y) : (2:ℤ)^k ∣ x+1 := by
  apply (cop2 k k).dvd_of_dvd_mul_left
  unfold High at a
  rw [← a]
  exact dvd_mul_right _ _

theorem High.finish (a : High k x y) : (3:ℤ)^k ∣ y+1 := by
  apply (cop2 k k).symm.dvd_of_dvd_mul_left
  unfold High at a
  rw [a]
  exact dvd_mul_right _ _

theorem Low.start (a : Low k x y) : (2:ℤ)^k ∣ x-1 := by
  have d : (2:ℤ)^k ∣ 4^k := pow_dvd_pow_of_dvd (by norm_num) _
  apply (cop2 k k).dvd_of_dvd_mul_left
  unfold Low at a
  rw [← a]
  exact dvd_mul_of_dvd_left d _

theorem Low.finish (a : Low k x y) : (3:ℤ)^k ∣ y-1 := by
  apply (cop4 k k).symm.dvd_of_dvd_mul_left
  unfold Low at a
  rw [a]
  exact dvd_mul_right _ _

theorem front_of_band (p : Path k z w) (a : Flat h w y) :
    ∃ g, Front k g ∧ (2:ℤ)^(k+h) ∣ 3^k*z-g := by
  rcases a with a|a
  · exact p.front (.inl rfl) (by simpa using a.start)
  · exact p.front (.inr rfl) a.start

theorem Front.low_high (s q : ℕ) : Front (s+q) ((3:ℤ)^s*(3^q-2*4^q)) := by
  have b (i : ℕ) : Front i (-(3:ℤ)^i) := by
    induction i with
    | zero => simpa using Front.seed (v := -1) (.inl rfl)
    | succ i ih =>
      convert Front.step (c:=2) (.inl rfl) ih using 1
      rw [pow_succ]; ring
  induction q with
  | zero => simpa using b s
  | succ q ih =>
    rw [Nat.add_succ]
    convert Front.step (c:=4) (.inr rfl) ih using 1
    rw [pow_add, pow_succ, pow_succ]; ring

theorem front_of_low_high (a : Low q x y) (b : High (s+h) y w) :
    (2:ℤ)^(s+q+h) ∣ 3^(s+q)*x - 3^s*(3^q-2*4^q) := by
  have eq : (3:ℤ)^(s+q)*x - 3^s*(3^q-2*4^q) = 3^s*(4^q*(y+1)) := by
    rw [pow_add]
    unfold Low at a
    linear_combination -(3:ℤ)^s * a
  rw [eq,show s+q+h=q+(s+h) by omega,pow_add]
  apply dvd_mul_of_dvd_right
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (by norm_num) _) b.start

/-- Reversal at two odd entries. -/
structure Flip (r : ℕ) (x z t : ℤ) : Prop where
  rel : z = 2^r*x+t
  pos : 0<t
  gap : 3*t+1 < 2^r

private theorem box {P Q R A B t : ℤ} (hp : 0<P) (hq : P≤Q)
    (ht : 0<t) (hr : 3*t+1<R)
    (a : P-2*Q ≤ A ∧ A ≤ P) (b : P-2*Q ≤ B ∧ B ≤ P) :
    |B-R*A-P*t| < 4*Q*R := by
  have ha := mul_le_mul_of_nonneg_left a.1 (show 0≤R by omega)
  have hb := mul_le_mul_of_nonneg_left a.2 (show 0≤R by omega)
  have hc := mul_le_mul_of_nonneg_left hq (show 0≤R by omega)
  have hd := mul_le_mul_of_nonneg_left (show t≤R by omega) hp.le
  have he := mul_nonneg hp.le ht.le
  have hg := mul_le_mul_of_nonneg_left (show 2≤R by omega) (show 0≤Q by omega)
  rw [abs_lt]
  constructor <;> linarith

private theorem zero {M a : ℤ} (h : M ∣ a) (e : |a|<M) : a=0 := by
  by_contra hn
  apply (not_le.mpr e)
  apply Int.le_of_dvd (abs_pos.mpr hn)
  rcases le_or_gt 0 a with p | p
  · rwa [abs_of_nonneg p]
  · rw [abs_of_neg p]
    exact dvd_neg.mpr h

theorem Flip.exact_front (i : Flip r x z t) (a : Front k f) (b : Front k g)
    (u : (2:ℤ)^(k+(k+r+2)) ∣ 3^k*x-f)
    (v : (2:ℤ)^(k+(k+r+2)) ∣ 3^k*z-g) :
    g = 2^r*f+3^k*t := by
  have d : (2:ℤ)^(k+(k+r+2)) ∣ g-2^r*f-3^k*t := by
    have he : g-2^r*f-3^k*t = 2^r*(3^k*x-f)-(3^k*z-g) := by
      rw [i.rel]; ring
    rw [he]
    exact dvd_sub (dvd_mul_of_dvd_right u _) v
  have p : (2:ℤ)^(k+(k+r+2)) = 4*4^k*2^r := by
    rw [show k+(k+r+2)=2+2*k+r by omega,pow_add,pow_add,pow_mul]
    norm_num
  rw [p] at d
  have l : (3:ℤ)^k ≤ 4^k := by gcongr; norm_num
  have h := zero d (box (by positivity) l i.pos i.gap a.bounds b.bounds)
  omega

/-- A future L-only profile at x cannot meet the z band. -/
theorem Flip.future_low (i : Flip r x z t)
    (l : Low (k+(k+r+2)) x y) (pz : Path k z w) {u : ℤ}
    (h : Flat (k+r+2) w u) : False := by
  obtain ⟨g,b,hg⟩ := front_of_band pz h
  have a : Front k ((3:ℤ)^k) := by
    clear l pz h b hg
    induction k with
    | zero => simpa using Front.seed (v := 1) (.inr rfl)
    | succ j ih =>
      convert Front.step (c:=4) (.inr rfl) ih using 1
      rw [pow_succ]; ring
  have d : (2:ℤ)^(k+(k+r+2)) ∣ 3^k*x-3^k := by
    rw [← mul_sub_one]
    exact dvd_mul_of_dvd_right l.start _
  have he := i.exact_front a b d hg
  have hx := mul_lt_mul_of_pos_right (show (1:ℤ)<2^r by
    have := i.gap; have := i.pos; omega) (show 0<(3:ℤ)^k by positivity)
  have := mul_pos (show 0<(3:ℤ)^k by positivity) i.pos
  linarith [b.bounds.2]

/-- The x path starts with q lower steps, then H through the far end of the band.
No constant z band at that distance is possible. -/
theorem Flip.future_low_high (i : Flip r x z t)
    (l : Low q x y) {v u : ℤ} (a : High (s+(s+q+r+2)) y v)
    (p : Path (s+q) z w) (b : Flat (s+q+r+2) w u) : False := by
  obtain ⟨g,hg,zg⟩ := front_of_band p b
  have he := i.exact_front (Front.low_high s q) hg (front_of_low_high l a) zg
  have dvd : (3:ℤ)^s ∣ g := by
    rw [he,pow_add (3:ℤ) s q]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
  have le := hg.least dvd
  have bnd : (3:ℤ)^s*(3^q-2*4^q) ≤ -3^(s+q) := by
    rw [pow_add, ← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hq : (3:ℤ)^q ≤ 4^q := by gcongr; norm_num
    omega
  have hr : 0 < (2:ℤ)^r - 1 := by have := i.pos; have := i.gap; omega
  have e := mul_le_mul_of_nonneg_left bnd hr.le
  have j := mul_lt_mul_of_pos_right (show t < (2:ℤ)^r-1 by
    have := i.pos; have := i.gap; omega) (show 0<(3:ℤ)^(s+q) by positivity)
  linarith only [he,le,e,j]

private theorem Path.past_aux (p : Path k w z)
    (d : (3:ℤ)^h ∣ 4^s*w-f)
    (lo : -(4:ℤ)^s ≤ f) (hi : f ≤ 2*6^s-4^s) :
    ∃ g, -(4:ℤ)^(s+k) ≤ g ∧ g ≤ 2*6^(s+k)-4^(s+k) ∧
      (3:ℤ)^(h+k) ∣ 4^(s+k)*z-g := by
  induction p generalizing s h f with
  | nil => exact ⟨f,lo,hi,d⟩
  | @cons k x y z c hc he rest ih =>
    obtain ⟨a,ha,hm⟩ : ∃ a:ℤ, (a=1 ∨ a=2) ∧ a*c=4 := by
      rcases hc with rfl|rfl
      · exact ⟨2,.inr rfl,by norm_num⟩
      · exact ⟨1,.inl rfl,by norm_num⟩
    have eq : 4*y = a*(3*x+1) := by rw [←hm,mul_assoc,he]
    have db : (3:ℤ)^(h+1) ∣ 4^(s+1)*y-a*(3*f+4^s) := by
      have e : (4:ℤ)^(s+1)*y-a*(3*f+4^s) = a*(3*(4^s*x-f)) := by
        rw [pow_succ]
        linear_combination (4:ℤ)^s * eq
      rw [e,pow_succ']
      exact dvd_mul_of_dvd_right (mul_dvd_mul (dvd_refl _) d) _
    have b : -(4:ℤ)^(s+1) ≤ a*(3*f+4^s) ∧ a*(3*f+4^s) ≤ 2*6^(s+1)-4^(s+1) := by
      rw [pow_succ,pow_succ]
      have h₀ : 0 ≤ (4:ℤ)^s := by positivity
      have h₁ : 0 ≤ (6:ℤ)^s := by positivity
      have h₂ : (4:ℤ)^s ≤ 6^s := by gcongr; norm_num
      rcases ha with rfl|rfl <;> omega
    rw [show s+(k+1)=s+1+k by omega,show h+(k+1)=h+1+k by omega]
    exact ih db b.1 b.2

theorem Path.past (p : Path k w z) (a : Flat h y w) :
    ∃ g, -(4:ℤ)^k ≤ g ∧ g ≤ 2*6^k-4^k ∧ (3:ℤ)^(h+k) ∣ 4^k*z-g := by
  rcases a with a|a
  · simpa using p.past_aux (s:=0) (f:=-1) (h:=h) (by simpa using a.finish)
      (by norm_num) (by norm_num)
  · simpa using p.past_aux (s:=0) (f:=1) (h:=h) (by simpa using a.finish)
      (by norm_num) (by norm_num)


/-- A constant H past at x forces changes in every z past band. -/
theorem Flip.past_high (i : Flip r x z t)
    (a : High ((k+r+2)+k) y x) (b : Path k w z) {u : ℤ}
    (f : Flat (k+r+2) u w) : False := by
  obtain ⟨g,lo,hi,hg⟩ := b.past f
  have dv : (3:ℤ)^((k+r+2)+k) ∣ g+4^k*(2^r-t) := by
    have e : g+4^k*(2^r-t) = 4^k*2^r*(x+1)-(4^k*z-g) := by rw [i.rel]; ring
    rw [e]
    exact dvd_sub (dvd_mul_of_dvd_right a.finish _) hg
  have pos : 0 < g+4^k*(2^r-t) := by
    have h := mul_lt_mul_of_pos_left (show (1:ℤ)<2^r-t by
      have := i.pos; have := i.gap; omega) (show 0<(4:ℤ)^k by positivity)
    linarith
  have hn := Int.le_of_dvd pos dv
  rw [show k+r+2+k=2+2*k+r by omega,pow_add,pow_add,pow_mul] at hn
  norm_num at hn
  have h₀ : (6:ℤ)^k ≤ 9^k := by gcongr; norm_num
  have h₁ : (4:ℤ)^k ≤ 9^k := by gcongr; norm_num
  have h₂ : (2:ℤ)^r ≤ 3^r := by gcongr; norm_num
  have h₃ : 1 ≤ (3:ℤ)^r := one_le_pow₀ (by norm_num)
  have h₄ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have h₅ := mul_le_mul_of_nonneg_left h₃ (by positivity : 0≤(9:ℤ)^k)
  have h₆ := mul_pos (show 0<(4:ℤ)^k by positivity) i.pos
  linarith [show 0<(9:ℤ)^k by positivity, show 0<(4:ℤ)^k by positivity]

/-- L steps occupy one interval (possibly empty or extending outside the window).
Thus the word is H* L* H*. -/
def OneInterval (X : ℕ → ℤ) (a b len : ℕ) : Prop :=
  ∀ i, i < len → (if a ≤ i ∧ i < b then (4:ℤ) else 2)*X (i+1) = 3*X i+1

variable {X Z : ℕ → ℤ} {a b c d n N : ℕ}

theorem OneInterval.path (p : OneInterval X a b n) (i k : ℕ) (bound : i+k ≤ n) :
    Path k (X i) (X (i+k)) := by
  induction k generalizing i with
  | zero => exact .nil
  | succ k ih =>
    rw [show i+(k+1)=i+1+k by omega]
    exact .cons (c:=if a ≤ i ∧ i < b then 4 else 2)
      (by split <;> omega) (p i (by omega)) (ih (i+1) (by omega))

theorem OneInterval.high (p : OneInterval X a b n) (i k : ℕ) (bound : i+k ≤ n)
    (away : ∀ j, i ≤ j → j < i+k → ¬(a ≤ j ∧ j < b)) : High k (X i) (X (i+k)) := by
  induction k with
  | zero => simp [High]
  | succ k ih =>
    have eq := p (i+k) (by omega)
    rw [ite_eq_right (away _ (by omega) (by omega))] at eq
    have h := ih (by omega) (by intros; apply away <;> omega)
    unfold High at h ⊢
    rw [pow_succ,pow_succ,show i+(k+1)=i+k+1 by omega]
    linear_combination (2:ℤ)^k * eq + 3 * h

theorem OneInterval.low (p : OneInterval X a b n) (i k : ℕ) (bound : i+k ≤ n)
    (hit : ∀ j, i ≤ j → j < i+k → a ≤ j ∧ j < b) : Low k (X i) (X (i+k)) := by
  induction k with
  | zero => simp [Low]
  | succ k ih =>
    have eq := p (i+k) (by omega)
    rw [ite_eq_left (hit _ (by omega) (by omega))] at eq
    have h := ih (by omega) (by intros; apply hit <;> omega)
    unfold Low at h ⊢
    rw [pow_succ,pow_succ,show i+(k+1)=i+k+1 by omega]
    linear_combination (4:ℤ)^k * eq + 3 * h

theorem OneInterval.flat (p : OneInterval X a b n) (i k : ℕ) (bound : i+k ≤ n)
    (ha : a ≤ i ∨ i+k ≤ a) (hb : b ≤ i ∨ i+k ≤ b) : Flat k (X i) (X (i+k)) := by
  by_cases h : a ≤ i ∧ i+k ≤ b
  · exact .inr (p.low i k bound (by intros; omega))
  · exact .inl (p.high i k bound (by intros; omega))

private def Free (k r a : ℕ) := a ≤ k ∨ k+(k+r+2) ≤ a

private def Good (k r a b c : ℕ) := Free k r a ∧ Free k r b ∧ Free k r c

set_option maxHeartbeats 800000 in
private theorem pick (r a b c : ℕ) :
    ∃ k, k+(k+r+2) ≤ 15*(r+2) ∧ Good k r a b c := by
  by_cases h : Good 0 r a b c
  · exact ⟨0, by omega, h⟩
  by_cases h' : Good (r+2) r a b c
  · exact ⟨r+2, by omega, h'⟩
  by_cases h'' : Good (3*(r+2)) r a b c
  · exact ⟨3*(r+2), by omega, h''⟩
  refine ⟨7*(r+2), by omega, ?_⟩
  unfold Good Free at *
  omega

/-- An inversion z = 2^r x + t, with 0 < 3t < 2^r-1, forces a run of H
bracketed by two L steps in at least one of the two windows. -/
theorem window (e : N = 15*(r+2)) (px : OneInterval X a b (2*N))
    (pz : OneInterval Z c d (2*N)) (i : Flip r (X N) (Z N) t) : False := by
  by_cases ha : N ≤ a
  · obtain ⟨k,bd,hc,hd,he⟩ := pick r (N-c) (N-d) 0
    unfold Free at hc hd he
    let j := N-(k+r+2+k)
    have h := px.high j (k+r+2+k) (by omega) (by intros; omega)
    have p := pz.path (j+(k+r+2)) k (by omega)
    have f := pz.flat j (k+r+2) (by omega) (by omega) (by omega)
    rw [show j+(k+r+2+k)=N by omega] at h
    rw [show j+(k+r+2)+k=N by omega] at p
    exact i.past_high h p f
  · obtain ⟨k,bd,hb,hc,hd⟩ := pick r (b-N) (c-N) (d-N)
    unfold Free at hb hc hd
    have p := pz.path N k (by omega)
    have f := pz.flat (N+k) (k+r+2) (by omega) (by omega) (by omega)
    by_cases h : N+k+(k+r+2) ≤ b
    · exact i.future_low (px.low N (k+(k+r+2)) (by omega) (by intros; omega)) p f
    · let q := b-N
      let s := k-q
      have hk : s+q=k := by omega
      have l := px.low N q (by omega) (by intros; omega)
      have a' := px.high (N+q) (s+(s+q+r+2)) (by omega) (by intros; omega)
      rw [←hk] at p f
      exact i.future_low_high l a' p f

#print axioms window
#print axioms Front.bounds
#print axioms Front.shrink
#print axioms Front.cancel
#print axioms Front.least
#print axioms Path.front
#print axioms Flip.future_low
#print axioms Flip.future_low_high
#print axioms Path.past
#print axioms Flip.past_high

end CollatzConjecture.BinaryReversal
