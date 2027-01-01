import Collatz.Community.Ledger.B09RunRank
import Collatz.Community.Ledger.B09OddPrice

/-!
B09 first triple, on the progression of C7 and C9.
The arithmetic tests combine forward and inverse trajectories, earlier
comparisons and a finite search for agreement with any smaller value.
The parity bound holds for every choice of the three search depths.
-/
/-! C7's interval argument adapted for all forward and reverse
representatives of C9's triple, with two extra congruence tests. -/
namespace CollatzConjecture.B09TripleBase
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1100000

def Earlier (P : ℕ → Prop) (V : ℕ) :=
  ∀ v : ℕ, v%8=5 → v < V → (P (3*v) ↔ P v)

def Fits (V m : ℕ) : Prop :=
  4*V ≤ 3*m+3 ∧ (m%3=1 → 3*V ≤ 2*m+1) ∧
  (m%3=2 → 4*V ≤ 2*m+2) ∧ (m%24=15 → 3*V ≤ m)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem down {n m : ℕ} (odd : n%2=1) (eq : 4*m=3*n+1) : P n ↔ P m :=
  (odd_label inv (y:=2*m) odd (by omega)).trans (double_label inv _)

theorem splitOdd {n : ℕ} (odd : n%2=1) :
    (P n ↔ P (n/2)) ∨ (P n ↔ P (2*n+1)) := by
  rcases B09RunRank.fork inv odd with h|h
  · exact Or.inl h
  exact Or.inr (h.2.trans (odd_label inv (by omega) (by omega)).symm)

private theorem one {n V : ℕ} (prior : Earlier P V) (pos : 0 < n)
    (trit : n%3=1) (le : 2*n+1 < 3*V) :
    ∃ m, 0 < m ∧ 4*m ≤ 3*n+1 ∧ (P n ↔ P m) := by
  by_cases e : n%2=0
  · refine ⟨n/2,by omega,by omega,?_⟩
    exact (iff_of_eq (congrArg P (show n=2*(n/2) by omega))).trans (double_label inv _)
  by_cases o : n%4=1
  · exact ⟨(3*n+1)/4,by omega,by omega,down inv (by omega) (by omega)⟩
  rcases splitOdd inv (n:=n) (by omega) with h|h
  · exact ⟨n/2,by omega,by omega,h⟩
  let u := (2*n+1)/3
  have eq : 2*n+1=3*u := by unfold u;omega
  rw [eq] at h
  exact ⟨u,by omega,by omega,h.trans (prior u (by omega) (by omega))⟩

theorem interval {n V : ℕ} (prior : Earlier P V) (pos : 0 < n)
    (small : 3*n+3 < 4*V) : P n ↔ P 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases base : n=1
    · subst n;exact Iff.rfl
    have lower (m : ℕ) (p : 0 < m) (lt : m < n) := ih m lt p (by omega)
    by_cases e : n%2=0
    · rw [show n=2*(n/2) by omega,double_label inv]
      exact lower _ (by omega) (by omega)
    by_cases o : n%4=1
    · exact (down inv (m:=(3*n+1)/4) (by omega) (by omega)).trans
        (lower _ (by omega) (by omega))
    by_cases t : n%3=2
    · exact (odd_label inv (x:=(2*n-1)/3) (by omega) (by omega)).symm.trans
        (lower _ (by omega) (by omega))
    by_cases s : n%3=1
    · obtain ⟨m,p,b,h⟩ := one inv prior pos s (by omega)
      exact h.trans (lower m p (by omega))
    by_cases u : n%8=7
    · have h := prior (n/3) (by omega) (by omega)
      rw [show 3*(n/3)=n by omega] at h
      exact h.trans (lower _ (by omega) (by omega))
    let a := n/8
    have eq : n=8*a+3 := by unfold a;omega
    have h : P n ↔ P (9*a+4) :=
      (odd_label inv (y:=12*a+5) (by omega) (by omega)).trans
        ((odd_label inv (y:=2*(9*a+4)) (by omega) (by omega)).trans (double_label inv _))
    by_cases z : a=0
    · rw [z] at h
      exact h.trans ((double_label inv 2).trans (double_label inv 1))
    obtain ⟨m,p,b,j⟩ := one inv prior (n:=9*a+4) (by omega) (by omega) (by omega)
    exact h.trans (j.trans (lower m p (by omega)))

theorem necessary {V n : ℕ} (prior : Earlier P V) (pos : 0 < n)
    (bad : ¬(P n ↔ P 1)) : Fits V n := by
  have low (m : ℕ) (p : 0 < m) (l : 3*m+3 < 4*V) := interval inv prior p l
  have a : 4*V ≤ 3*n+3 := by
    by_contra! lt
    exact bad (low n pos lt)
  refine ⟨a,?_,?_,?_⟩
  · intro tr
    by_contra! lt
    by_cases sm : n=1
    · subst n;exact bad Iff.rfl
    obtain ⟨m,p,b,h⟩ := one inv prior pos tr lt
    exact bad (h.trans (low m p (by omega)))
  · intro tr
    by_contra! lt
    have h : P ((2*n-1)/3) ↔ P n := odd_label inv (by omega) (by omega)
    exact bad (h.symm.trans (low _ (by omega) (by omega)))
  · intro tr
    by_contra! lt
    have h := prior (n/3) (by omega) (by omega)
    rw [show 3*(n/3)=n by omega] at h
    exact bad (h.trans (low _ (by omega) (by omega)))

end CollatzConjecture.B09TripleBase

/-! Low-cost tests on the current value of a triple trajectory.
The first three pull back by one odd step. The last two follow the
left arm of a paid row by one or five steps. -/
namespace CollatzConjecture.B09TripleExtra
open AdjacentSmoothTransport B09BottomDescent B09TripleBase
set_option autoImplicit false

def More (V H m : ℕ) : Prop :=
  (m%36=23 → 9*V+1 ≤ 2*m) ∧
  (m%9=8 → 3*V ≤ m+1) ∧
  (m%9=2 → 9*V ≤ 4*m+1) ∧
  (m%2592=737 → 36*V ≤ m+19) ∧
  (m%2592=2195 → 9*H ≤ m+1 ∨ 192*V ≤ m+109)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem extra {V m H : ℕ} (prior : Earlier P V) (paid : Paid P H)
    (cost : 7*V < H) (bad : ¬(P m ↔ P 1)) : More V H m := by
  have pull (e : m%3=2) : Fits V ((2*m-1)/3) := by
    have h : P ((2*m-1)/3) ↔ P m := odd_label inv (by omega) (by omega)
    exact necessary inv prior (by omega) (fun ok => bad (h.symm.trans ok))
  have row (c : ℕ) (pos : 0 < c) (hc : Bottom c) (lt : c < H) (eq : 9*c-1=m)
      (z : ℕ) (pz : 0 < z) (link : P c ↔ P z) : Fits V z := by
    have h := paid c pos hc lt
    rw [eq] at h
    exact necessary inv prior pz (fun ok => bad (h.symm.trans (link.trans ok)))
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro h
    have z := (pull (by omega)).2.2.2 (by omega)
    omega
  · intro h
    have z := (pull (by omega)).2.2.1 (by omega)
    omega
  · intro h
    have z := (pull (by omega)).2.1 (by omega)
    omega
  · intro h
    by_contra! small
    let c := (m+1)/9
    have eq : m=9*c-1 ∧ c%288=82 ∧ 0 < c ∧ c < H := by unfold c;omega
    have link : P c ↔ P (c/2) := by
      simpa only [shortcutStep_of_mod_two_eq_zero (by omega : c%2=0)] using inv c
    have f := row c eq.2.2.1 (Or.inr (Or.inr eq.2.1)) eq.2.2.2 eq.1.symm
      (c/2) (by omega) link
    have z := f.2.2.1 (by omega)
    omega
  · intro h
    by_cases cut : 9*H ≤ m+1
    · exact Or.inl cut
    right
    let s := m/2592
    have eq : m=9*(244+288*s)-1 := by unfold s;omega
    have link : P (244+288*s) ↔ P (23+27*s) := by
      rw [show 244+288*s=2*(2*(61+72*s)) by omega,double_label inv,double_label inv]
      have h : P (61+72*s) ↔ P (2*(2*(23+27*s))) := odd_label inv (by omega) (by omega)
      rwa [double_label inv,double_label inv] at h
    have f := row (244+288*s) (by omega) (Or.inr (Or.inl (by omega)))
      (by omega) eq.symm (23+27*s) (by omega) link
    have z := f.2.2.1 (by omega)
    omega

end CollatzConjecture.B09TripleExtra

/-! Odd-step counts forced by a lower bound on the rank of a label class. -/
namespace CollatzConjecture.B09TripleAdd
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false

/-- The extra unit on each odd step already has a factor of three
in the leading multiplier. This bounds the entire additive error. -/
theorem prefixUpper (K n : ℕ) :
    3 * 2^K * (shortcutStep^[K] n) ≤
      3^shortcutOddCount K n * (3*n + 2^K) := by
  induction K generalizing n with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    have step : 2 * (3 * shortcutStep n + 2^k) ≤
        3^(n%2) * (3*n + 2^k * 2) := by
      have pos : 0 < (2 : ℕ)^k := by positivity
      rw [shortcutStep_eq_ite_mod]
      rcases Nat.mod_two_eq_zero_or_one n with e|e <;> rw [e] <;> simp <;> omega
    rw [Function.iterate_succ_apply, shortcutOddCount_succ_mod, pow_succ (2:ℕ) k, pow_add (3:ℕ)]
    have h := Nat.mul_le_mul_left (3^shortcutOddCount k (shortcutStep n)) step
    nlinarith only [ih (shortcutStep n), h]

end CollatzConjecture.B09TripleAdd

/-!
Count dense parity words on an odd affine progression via the index.
The constants are independent of both slope and intercept. The weight
and summation argument is adapted from B09Weight.
-/
namespace CollatzConjecture.B09OddWeight
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option exponentiation.threshold 1024

def weight (K n : ℕ) : ℕ :=
  29^shortcutOddCount K n * 17^(K-shortcutOddCount K n)

private theorem odd_le (k n : ℕ) : shortcutOddCount k n ≤ k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [shortcutOddCount_succ_mod]
    have := ih (shortcutStep n)
    omega

private theorem periodic (k n t : ℕ) :
    shortcutOddCount k (n+2^k*t) = shortcutOddCount k n := by
  induction k generalizing n t with
  | zero => rfl
  | succ k ih =>
    rw [shortcutOddCount_succ_mod,shortcutOddCount_succ_mod,pow_succ',Nat.mul_assoc,
        shortcutStep_add_two_mul]
    rw [show (if n%2=0 then 1 else 3)*(2^k*t) =
      2^k*((if n%2=0 then 1 else 3)*t) by ac_rfl, ih]
    omega

private theorem last (k n : ℕ) :
    shortcutOddCount (k+1) n = shortcutOddCount k n + shortcutStep^[k] n % 2 := by
  induction k generalizing n with
  | zero => exact shortcutOddCount_succ_mod 0 n
  | succ k ih =>
    rw [shortcutOddCount_succ_mod, ih, shortcutOddCount_succ_mod (k:=k) (n:=n),
        Function.iterate_succ_apply]
    omega

private theorem extend (k n : ℕ) :
    weight (k+1) n = weight k n * (if shortcutStep^[k] n%2=0 then 17 else 29) := by
  unfold weight
  rw [last]
  have h := odd_le k n
  rcases Nat.mod_two_eq_zero_or_one (shortcutStep^[k] n) with e|e
  · rw [e,add_zero,ite_eq_left rfl,show k+1-shortcutOddCount k n=k-shortcutOddCount k n+1 by omega,
        pow_succ]
    ac_rfl
  · rw [e,ite_eq_right (by decide : ¬(1:ℕ)=0),show k+1-(shortcutOddCount k n+1)=k-shortcutOddCount k n by omega,
        pow_succ]
    ac_rfl

private theorem pair (k n u : ℕ) (hu : u%2=1) :
    weight (k+1) n + weight (k+1) (n+2^k*u) = weight k n * 46 := by
  have w : weight k (n+2^k*u) = weight k n := by
    unfold weight
    rw [periodic]
  have odd : 3^shortcutOddCount k n * u % 2=1 := by
    rw [Nat.mul_mod,hu,Nat.pow_mod]
    simp
  rw [extend, extend, w, shortcutIterate_add_two_pow_mul]
  split_ifs <;> omega

private theorem scale (f : ℕ → ℕ) (n m : ℕ) :
    (∑ i ∈ Finset.range n, f i)*m = ∑ i ∈ Finset.range n, f i*m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,Nat.add_mul,ih]

/-- Multiplication by an odd number preserves the parity word counts. -/
theorem oneBlock (k u b : ℕ) (hu : u%2=1) :
    (∑ i ∈ Finset.range (2^k), weight k (u*i+b)) = 46^k := by
  induction k with
  | zero => simp [weight,shortcutOddCount]
  | succ k ih =>
    rw [pow_succ (2:ℕ),Nat.mul_two,Finset.sum_range_add,← Finset.sum_add_distrib,
        pow_succ (46:ℕ),← ih,scale]
    apply Finset.sum_congr rfl
    intro i _
    rw [show u*(2^k+i)+b=u*i+b+2^k*u by ring]
    exact pair k _ _ hu

private theorem swap (x a b : ℕ) : (x^a)^b = (x^b)^a := by
  rw [←Nat.pow_mul,←Nat.pow_mul,Nat.mul_comm a b]

private theorem heavy {K a d : ℕ} (le : a ≤ K) (high : 2^K ≤ d^2*3^a) :
    (17^K)^72 * (2^K)^35 ≤ (d^2)^35 * (29^a * 17^(K-a))^72 := by
  have fixed := Nat.pow_le_pow_left (by decide +kernel : (17:ℕ)^72 * 3^35 ≤ 29^72) a
  rw [Nat.mul_pow,swap 17 72 a,swap 3 35 a,swap 29 72 a] at fixed
  have cost : (17^K)^72 * (3^a)^35 ≤ (29^a * 17^(K-a))^72 := by
    calc
      _ = (17^a*17^(K-a))^72 * (3^a)^35 := by rw [← Nat.pow_add,Nat.add_sub_of_le le]
      _ = ((17^a)^72 * (3^a)^35) * (17^(K-a))^72 := by rw [Nat.mul_pow]; ac_rfl
      _ ≤ (29^a)^72 * (17^(K-a))^72 := Nat.mul_le_mul_right _ fixed
      _ = _ := (Nat.mul_pow _ _ _).symm
  calc
    _ ≤ (17^K)^72 * (d^2*3^a)^35 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left high _)
    _ = (d^2)^35 * ((17^K)^72 * (3^a)^35) := by rw [Nat.mul_pow,Nat.mul_left_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ cost

private theorem compare (S K m d : ℕ) (hd : 1 ≤ d)
    (lower : (17^K)^72 * (2^K)^35 ≤ (d^2)^35 * m^72)
    (upper : S*m ≤ 46^K) : S^20 ≤ d^20 * (2^K)^19 := by
  have fixed := Nat.pow_le_pow_left (by decide +kernel : (46:ℕ)^360 ≤ 17^360 * 2^517) K
  rw [Nat.mul_pow,swap 46 360 K,swap 17 360 K,swap 2 517 K] at fixed
  have big : S^360 * ((17^K)^360*(2^K)^175) ≤ 
      (d^360*(2^K)^342)*((17^K)^360*(2^K)^175) := by
    calc
      _ = S^360 * ((17^K)^72 * (2^K)^35)^5 := by
        rw [Nat.mul_pow,← Nat.pow_mul (17^K) 72 5,← Nat.pow_mul (2^K) 35 5]
      _ ≤ S^360 * ((d^2)^35 * m^72)^5 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower _)
      _ = (d^2)^175 * (S*m)^360 := by
        rw [Nat.mul_pow,Nat.mul_pow,← Nat.pow_mul (d^2) 35 5,← Nat.pow_mul m 72 5]
        change S^360 * ((d^2)^175*m^360) = (d^2)^175 * (S^360*m^360)
        exact Nat.mul_left_comm _ _ _
      _ ≤ d^360 * (46^K)^360 := by
        apply Nat.mul_le_mul _ (Nat.pow_le_pow_left upper _)
        rw [← Nat.pow_mul]
        exact Nat.pow_le_pow_right hd (by decide)
      _ ≤ d^360 * ((17^K)^360*(2^K)^517) := Nat.mul_le_mul_left _ fixed
      _ = _ := by
        rw [show (2^K:ℕ)^517=(2^K)^342*(2^K)^175 from Nat.pow_add _ 342 175]
        ac_rfl
  have small := Nat.le_of_mul_le_mul_right big (by positivity)
  by_contra! gt
  have bad := Nat.pow_lt_pow_left gt (by decide : (18:ℕ) ≠ 0)
  rw [Nat.mul_pow,← Nat.pow_mul d 20 18,← Nat.pow_mul (2^K) 19 18,
      ← Nat.pow_mul S 20 18] at bad
  exact (Nat.not_lt_of_ge small) bad

/-- The weight budget is independent of the affine arguments. -/
theorem count (K u b d : ℕ) (hu : u%2=1) (hd : 1 ≤ d) (f : ℕ → ℕ)
    (hf : ∀ i, f i=0 ∨ (f i=1 ∧ 2^K ≤ d^2 * 3^shortcutOddCount K (u*i+b))) :
    (∑ i ∈ Finset.range (2^K), f i)^20 ≤ d^20 * (2^K)^19 := by
  let Good (m : ℕ) : Prop := (17^K)^72 * (2^K)^35 ≤ (d^2)^35 * m^72
  have ex : ∃ m, Good m := by
    have h : 1 ≤ d^2 := Nat.pow_pos hd
    have e : 2^K ≤ d^2*3^K := by
      have p := Nat.mul_le_mul_right (3^K) h
      rw [one_mul] at p
      exact (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) K).trans p
    exact ⟨_,heavy (le_refl K) e⟩
  classical
  let m := Nat.find ex
  apply compare _ _ m d hd (Nat.find_spec ex)
  rw [scale,←oneBlock K u b hu]
  apply Finset.sum_le_sum
  intro i _
  rcases hf i with h | ⟨h,g⟩
  · rw [h,zero_mul]; exact Nat.zero_le _
  · rw [h,one_mul]
    exact Nat.find_min' ex (heavy (odd_le K (u*i+b)) g)

/-- Shift the intercept to count the upper half for free. -/
theorem upperBlock (K u b d : ℕ) (hu : u%2=1) (hd : 1 ≤ d) (f : ℕ → ℕ)
    (hf : ∀ i, f i=0 ∨ (f i=1 ∧ ∀ k : ℕ, 2^k ≤ i →
      2^k ≤ d^2*3^shortcutOddCount k (u*i+b))) :
    (∑ i ∈ Finset.range (2^K), f (2^K+i))^20 ≤ d^20 * (2^K)^19 := by
  apply count K u (u*2^K+b) d hu hd (fun i => f (2^K+i))
  intro i
  rcases hf (2^K+i) with zero|⟨one,word⟩
  · exact Or.inl zero
  have h := word K (by omega)
  rw [show u*(2^K+i)+b=u*i+(u*2^K+b) by ring] at h
  exact Or.inr ⟨one,h⟩

private theorem combine {a b X : ℕ} (ha : a^20 ≤ 5^20*X) (hb : b^20 ≤ 4^20*X) :
    (a+b)^20 ≤ 9^20*X := by
  by_cases h : 4*a ≤ 5*b
  · apply Nat.le_of_mul_le_mul_left (c:=4^20) _ (by positivity)
    calc
      _ = (4*(a+b))^20 := (Nat.mul_pow _ _ _).symm
      _ ≤ (9*b)^20 := Nat.pow_le_pow_left (by omega) _
      _ = 9^20*b^20 := Nat.mul_pow _ _ _
      _ ≤ 9^20*(4^20*X) := Nat.mul_le_mul_left _ hb
      _ = _ := Nat.mul_left_comm _ _ _
  · apply Nat.le_of_mul_le_mul_left (c:=5^20) _ (by positivity)
    calc
      _ = (5*(a+b))^20 := (Nat.mul_pow _ _ _).symm
      _ ≤ (9*a)^20 := Nat.pow_le_pow_left (by omega) _
      _ = 9^20*a^20 := Nat.mul_pow _ _ _
      _ ≤ 9^20*(5^20*X) := Nat.mul_le_mul_left _ ha
      _ = _ := Nat.mul_left_comm _ _ _

/-- The coefficient for the exact dyadic interval is 5d/4. -/
theorem dyadic (K u b d : ℕ) (hu : u%2=1) (hd : 1 ≤ d) (f : ℕ → ℕ)
    (hf : ∀ i, f i=0 ∨ (f i=1 ∧ ∀ k : ℕ, 2^k ≤ i →
      2^k ≤ d^2*3^shortcutOddCount k (u*i+b))) :
    (4*(∑ i ∈ Finset.range (2^K), f i))^20 ≤ (5*d)^20 * (2^K)^19 := by
  induction K with
  | zero =>
    have h : f 0 ≤ 1 := by rcases hf 0 with e|⟨e,_⟩ <;> omega
    simp only [pow_zero,Finset.sum_range_one,one_pow,mul_one]
    exact Nat.pow_le_pow_left (by omega) _
  | succ K ih =>
    have hi := upperBlock K u b d hu hd f hf
    have hb : (4*(∑ i ∈ Finset.range (2^K), f (2^K+i)))^20 ≤ 4^20*(d^20*(2^K)^19) := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left (4^20) hi
    rw [Nat.mul_pow 5 d,Nat.mul_assoc] at ih
    rw [pow_succ (2:ℕ) K, Nat.mul_two, Finset.sum_range_add, Nat.mul_add]
    apply (combine ih hb).trans
    calc
      _ ≤ (5^20*2^19)*(d^20*(2^K)^19) := Nat.mul_le_mul_right _ (by decide +kernel)
      _ = _ := by
        rw [←Nat.two_mul, Nat.mul_pow 5 d, Nat.mul_pow 2 (2^K)]
        ac_rfl

private theorem extendBlock {a b X q : ℕ} (pos : 0 < q)
    (ha : a^20 ≤ q^20 * X) (hb : b^20 ≤ 4^20 * X) :
    (a+b)^20 ≤ (q+4)^20 * X := by
  by_cases h : 4*a ≤ q*b
  · apply Nat.le_of_mul_le_mul_left (c:=4^20) _ (by positivity)
    calc
      _ = (4*(a+b))^20 := (Nat.mul_pow _ _ _).symm
      _ ≤ ((q+4)*b)^20 := Nat.pow_le_pow_left (by nlinarith only [h]) _
      _ = (q+4)^20*b^20 := Nat.mul_pow _ _ _
      _ ≤ (q+4)^20*(4^20*X) := Nat.mul_le_mul_left _ hb
      _ = _ := Nat.mul_left_comm _ _ _
  · apply Nat.le_of_mul_le_mul_left (c:=q^20) _ (by positivity)
    calc
      _ = (q*(a+b))^20 := (Nat.mul_pow _ _ _).symm
      _ ≤ ((q+4)*a)^20 := Nat.pow_le_pow_left (by nlinarith only [h]) _
      _ = (q+4)^20*a^20 := Nat.mul_pow _ _ _
      _ ≤ (q+4)^20*(q^20*X) := Nat.mul_le_mul_left _ ha
      _ = _ := Nat.mul_left_comm _ _ _

private theorem blocks (K u b d : ℕ) (hu : u%2=1) (hd : 1 ≤ d) (f : ℕ → ℕ)
    (hf : ∀ i, f i=0 ∨ (f i=1 ∧ ∀ k : ℕ, 2^k ≤ i →
      2^k ≤ d^2*3^shortcutOddCount k (u*i+b))) (s : ℕ) :
    (4*(∑ i ∈ Finset.range ((s+1)*2^K), f i))^20 ≤
      (4*s+5)^20 * (d^20*(2^K)^19) := by
  induction s with
  | zero =>
    simpa only [zero_add,one_mul,Nat.mul_zero,Nat.mul_pow 5 d,Nat.mul_assoc] using
      dyadic K u b d hu hd f hf
  | succ s ih =>
    let z := (s+1)*2^K
    have le : 2^K ≤ z := by unfold z; rw [Nat.add_mul,one_mul];omega
    have block : (∑ i ∈ Finset.range (2^K), f (z+i))^20 ≤ d^20 * (2^K)^19 := by
      apply count K u (u*z+b) d hu hd (fun i => f (z+i))
      intro i
      rcases hf (z+i) with h|⟨h,t⟩
      · exact Or.inl h
      have a := t K (by omega)
      rw [show u*(z+i)+b=u*i+(u*z+b) by ring] at a
      exact Or.inr ⟨h,a⟩
    have hb : (4*(∑ i ∈ Finset.range (2^K), f (z+i)))^20 ≤ 4^20*(d^20*(2^K)^19) := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left _ block
    rw [show (s+1+1)*2^K=z+2^K by unfold z;ring,
      show 4*(s+1)+5=4*s+5+4 by omega,Finset.sum_range_add,Nat.mul_add]
    exact extendBlock (by omega) ih hb

private theorem scale16 (L : ℕ) (h : 16 ≤ L) : ∃ K : ℕ, 16*2^K ≤ L ∧ L < 32*2^K := by
  induction L with
  | zero => omega
  | succ L ih =>
    by_cases eq : L+1=16
    · exact ⟨0,by rw [pow_zero];omega,by rw [pow_zero];omega⟩
    obtain ⟨K,a,b⟩ := ih (by omega)
    by_cases e : L+1 < 32*2^K
    · exact ⟨K,by omega,e⟩
    exact ⟨K+1,by rw [pow_succ];omega,by rw [pow_succ];omega⟩

/-- Cover by 17 to 32 equal-length blocks, paying a larger coefficient
only on the first. The final constant is the same as in the dyadic case. -/
theorem totalUpTo (L u b d : ℕ) (hu : u%2=1) (hd : 1 ≤ d) (f : ℕ → ℕ)
    (hf : ∀ i, f i=0 ∨ (f i=1 ∧ ∀ k : ℕ, 2^k ≤ i →
      2^k ≤ d^2*3^shortcutOddCount k (u*i+b))) :
    (4*(∑ i ∈ Finset.range L, f i))^20 ≤ (5*d)^20 * L^19 := by
  rw [Nat.mul_pow 5 d]
  by_cases small : L < 16
  · have h : (∑ i ∈ Finset.range L, f i) ≤ L := by
      have e : (∑ i ∈ Finset.range L, f i) ≤ ∑ _i ∈ Finset.range L, (1:ℕ) := by
        apply Finset.sum_le_sum
        intro i _
        rcases hf i with a|⟨a,_⟩ <;> omega
      simpa using e
    have pos : 1 ≤ d^20 := Nat.pow_pos hd
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 h) _).trans
    rw [Nat.mul_pow,show L^20=L*L^19 from pow_succ' L 19,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨K,a,b'⟩ := scale16 L (by omega)
  let s := L/2^K
  have sp : s*2^K ≤ L := Nat.div_mul_le_self _ _
  have more : L < (s+1)*2^K := by
    have pos : 0 < (2:ℕ)^K := by positivity
    exact (Nat.div_lt_iff_lt_mul pos).mp (by unfold s;omega)
  have slo : 16 ≤ s := (Nat.le_div_iff_mul_le (by positivity : 0 < (2:ℕ)^K)).mpr a
  have shi : s < 32 := (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:ℕ)^K)).mpr b'
  have fit : (4*s+5)^20 ≤ 5^20*s^19 := by
    clear * - slo shi
    interval_cases s <;> decide +kernel
  have le : (∑ n ∈ Finset.range L, f n) ≤ ∑ n ∈ Finset.range ((s+1)*2^K), f n := by
    have e := Finset.sum_range_add f L ((s+1)*2^K-L)
    rw [Nat.add_sub_of_le more.le] at e
    rw [e]
    exact Nat.le_add_right _ _
  apply (Nat.pow_le_pow_left (Nat.mul_le_mul_left 4 le) _).trans
  apply (blocks K u b d hu hd f hf s).trans
  calc
    _ ≤ (5^20*s^19)*(d^20*(2^K)^19) := Nat.mul_le_mul_right _ fit
    _ = (5^20*d^20)*(s*2^K)^19 := by
      rw [Nat.mul_pow s, Nat.mul_assoc, Nat.mul_assoc (5^20) (d^20), Nat.mul_left_comm (s^19) (d^20)]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left sp _)

theorem profileNine (M : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i, f i = 0 ∨ (f i = 1 ∧ ∀ k : ℕ, 2^k ≤ i →
      2^k ≤ 9 * 3^shortcutOddCount k (81*i+53))) :
    (4*(∑ i ∈ Finset.range M, f i))^20 ≤ 15^20 * M^19 :=
  totalUpTo M 81 53 3 (by decide) (by decide) f hf

end CollatzConjecture.B09OddWeight

/-! C8, for the C7/C9 first failed triple. K,D,R control the forward steps,
reverse runs, and meetings with earlier values respectively. -/
namespace CollatzConjecture.B09TripleWindow
open AdjacentSmoothTransport B09BottomDescent B09TripleBase
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

def Back (H v D m : ℕ) : Prop :=
  ∀ a b : ℕ, a ≤ D → b ≤ D → ∀ q : ℕ, 2^a*m+1=3^b*q →
    Fits v (2^b*q-1) ∧
      (∀ c, 2^b*q=9*c → Bottom c → c < H → Fits v c)

/-- The budget test is needed for just the two extra paid residues.
A collision is enough regardless of which of the two paths is longer. -/
def Trace (H v R m : ℕ) : Prop :=
  (7*v < H → B09TripleExtra.More v H m) ∧
    (∀ n : ℕ, 0 < n → n ≤ 3*v → ∀ p : ℕ, p ≤ R → shortcutStep^[p] n=m → Fits v n)

def Screen (H K D R i : ℕ) : Prop :=
  let v := 8*i+5
  ∀ k : ℕ, 2^k ≤ 3*v ∨ k ≤ K →
    let m := shortcutStep^[k] (3*v)
    Fits v m ∧ Back H v D m ∧ Trace H v R m

open scoped Classical in
noncomputable def targets (H V K D R : ℕ) : Finset ℕ :=
  (Finset.range ((V+3)/8)).filter (Screen H K D R)

private theorem head (i : ℕ) : shortcutStep^[3] (3*(8*i+5))=81*i+53 := by
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply,shortcutStep,Nat.even_iff]
  split_ifs <;> omega

theorem density {H K D R i : ℕ} (test : Screen H K D R i)
    {k : ℕ} (high : 2^k ≤ i) : 2^k ≤ 9 * 3^shortcutOddCount k (81*i+53) := by
  have h := (test (k+3) (.inl (by rw [pow_add];omega))).1.1
  rw [Function.iterate_add_apply,head] at h
  have ip := lt_of_lt_of_le (by positivity : 0 < (2:ℕ)^k) high
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 32*i+17)
  calc
    2^k * (32*i+17) ≤ 2^k * (3*shortcutStep^[k] (81*i+53)) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = 3*2^k*shortcutStep^[k] (81*i+53) := by ring
    _ ≤ 3^shortcutOddCount k (81*i+53)*(3*(81*i+53)+2^k) := B09TripleAdd.prefixUpper k _
    _ ≤ 3^shortcutOddCount k (81*i+53)*(9*(32*i+17)) := Nat.mul_le_mul_left _ (by omega)
    _ = 9 * 3^shortcutOddCount k (81*i+53) * (32*i+17) := by ring

theorem count (H V K D R : ℕ) :
    (4*(targets H V K D R).card)^20 ≤ 15^20 * ((V+3)/8)^19 := by
  classical
  let f : ℕ → ℕ := fun i => if Screen H K D R i then 1 else 0
  have hf : ∀ i, f i=0 ∨ (f i=1 ∧ ∀ k : ℕ, 2^k ≤ i →
      2^k ≤ 9 * 3^shortcutOddCount k (81*i+53)) := by
    intro i
    by_cases h : Screen H K D R i
    · exact Or.inr ⟨ite_eq_left h,fun _ s => density h s⟩
    · exact Or.inl (ite_eq_right h)
  have eq : (targets H V K D R).card =
      ∑ i ∈ Finset.range ((V+3)/8), f i := by
    unfold targets
    simp [f,← Finset.sum_filter]
  rw [eq]
  exact B09OddWeight.profileNine _ f hf

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

theorem first {H i : ℕ} (paid : Paid P H) (prior : Earlier P (8*i+5))
    (fail : ¬(P (3*(8*i+5)) ↔ P 1)) (K D R : ℕ) : Screen H K D R i := by
  let v := 8*i+5
  have fit (m : ℕ) (pos : 0 < m) (same : P (3*v) ↔ P m) : Fits v m :=
    B09TripleBase.necessary inv prior pos (fun h => fail (same.trans h))
  intro k _
  have p := shortcutIterate_pos (by omega : 0 < 3*v) k
  have s := invariantLabel_iterate inv k (3*v)
  refine ⟨fit _ p s,?_,?_,?_⟩
  · intro a b _ _ q e
    have pq : 1 < 3^b*q := by
      have := Nat.mul_pos (by positivity : 0 < (2:ℕ)^a) p
      change 2^a*shortcutStep^[k] (3*v)+1=3^b*q at e
      omega
    have qp := Nat.pos_of_mul_pos_left (by omega : 0 < 3^b*q)
    have pos : 1 < 2^b*q := by
      by_cases z : b=0
      · subst b;simpa using pq
      have h := Nat.mul_le_mul_left (2^b) qp
      have e2 : (2:ℕ)^1 ≤ 2^b := Nat.pow_le_pow_right (by decide) (by omega)
      simp only [pow_one] at e2
      omega
    have z : P (3*v) ↔ P (2^b*q-1) := by
      rw [shortcutLabel_two_pow_mul_sub_one inv,←e,Nat.add_sub_cancel,shortcutLabel_two_pow_mul inv]
      exact s
    refine ⟨fit _ (by omega) z,?_⟩
    intro c eq bot below
    rw [eq] at z
    exact fit _ (by omega : 0 < c) (z.trans (paid c (by omega) bot below).symm)
  · intro cost
    exact B09TripleExtra.extra inv prior paid cost (fun ok => fail (s.trans ok))
  · intro n pos _ t _ hit
    apply fit n pos
    have r := invariantLabel_iterate inv t n
    rw [hit] at r
    exact s.trans r.symm

/-- A finite list sufficient for every triple through V. -/
theorem reduce {H V K D R : ℕ} (paid : Paid P H)
    (rest : ∀ i ∈ targets H V K D R, P (3*(8*i+5)) ↔ P 1) :
    Earlier P (V+1) := by
  classical
  intro v
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    intro bit lt
    have prior : Earlier P v := fun u r l => ih u l r (by omega)
    have good := B09TripleBase.interval inv prior (n:=v) (by omega) (by omega)
    refine Iff.trans ?_ good.symm
    obtain ⟨i,rfl⟩ : ∃ i : ℕ, v=8*i+5 := ⟨v/8,by omega⟩
    by_contra fail
    apply fail
    apply rest i
    rw [targets,Finset.mem_filter,Finset.mem_range]
    exact ⟨by omega,first inv paid prior fail K D R⟩

/-- C7's 13V bound for every original B09 caller. -/
def bound (W : ℕ) : ℕ := (3*W+5)/8

theorem link {W : ℕ} (size : 32 ≤ W) (trit : W%3=2) (swap : P W ↔ P (3*W-1))
    (prior : Earlier P (bound W+1)) : P (W-1) ↔ P W := by
  have low (m : ℕ) (p : 0 < m) (l : 3*m+3 < 4*((3*W+5)/8+1)) :=
    B09TripleBase.interval inv prior p l
  by_cases e : W%2=0
  · have ok : P W ↔ P 1 := by
      rw [show W=2*(W/2) by omega,double_label inv]
      by_contra bad
      have test := (B09TripleBase.necessary inv prior (by omega) bad).2.1 (by omega)
      unfold bound at test
      omega
    rcases splitOdd inv (n:=W-1) (by omega) with h|h
    · exact h.trans ((low _ (by omega) (by omega)).trans ok.symm)
    exact h.trans ((odd_label inv (y:=3*W-1) (by omega) (by omega)).trans swap.symm)
  by_cases ex : W%8=1
  · obtain ⟨s,rfl⟩ : ∃ s : ℕ, W=8*s+1 := ⟨W/8,by omega⟩
    rw [show 8*s+1-1=2*(2*(2*s)) by omega,double_label inv,double_label inv,double_label inv]
    refine (low _ (by omega) (by omega)).trans ?_
    symm
    by_cases odd : s%2=1
    · rw [swap,show 3*(8*s+1)-1=2*(12*s+1) by omega,double_label inv,
          down inv (n:=12*s+1) (m:=9*s+1) (by omega) (by omega),
          show 9*s+1=2*((9*s+1)/2) by omega,double_label inv,
          ← odd_label inv (x:=3*s) (y:=(9*s+1)/2) (by omega) (by omega)]
      exact low _ (by omega) (by omega)
    rw [down inv (n:=8*s+1) (m:=6*s+1) (by omega) (by omega),
        down inv (n:=6*s+1) (m:=9*(s/2)+1) (by omega) (by omega)]
    by_contra h
    have test := (B09TripleBase.necessary inv prior (by omega) h).2.1 (by omega)
    unfold bound at test
    omega
  exact B09OddPrice.immediate inv swap (by omega)

theorem b09 {j K D R : ℕ} (paid : Paid P (b9 j))
    (rest : ∀ i ∈ targets (b9 j) (bound (48341+59049*j)) K D R,
      P (3*(8*i+5)) ↔ P 1) : Q P (b9 j) := by
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*j)=48341+59049*j-1 by omega,
    show 2+(48339+59049*j)=48341+59049*j by omega]
  exact link inv (by omega) (by omega)
    (B09OddPrice.transfer inv paid (by omega) (by unfold b9;omega)) (reduce inv paid rest)

#print axioms B09OddWeight.totalUpTo
#print axioms first
#print axioms reduce
#print axioms count
#print axioms b09
end CollatzConjecture.B09TripleWindow

/-! The two exceptional subprogressions in C7/C9's small interval.
Use the representative below the tripling fork. After a fixed number
of steps it has odd slope in the progression index. -/
namespace CollatzConjecture.B09ShortExtra
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000

def Base (P : ℕ → Prop) (W : ℕ) := ∀ m : ℕ, 0 < m → 8*m < 3*W → (P m ↔ P 1)

def Hard (K i W n : ℕ) :=
  ∀ k : ℕ, 2^k ≤ i ∨ k ≤ K → 3*W ≤ 8*shortcutStep^[k] n

def A (K i : ℕ) := Hard K i (579782+472392*i) (531441*i+652256)
def B (K i : ℕ) := Hard K i (6366584+3779136*i) (4782969*i+8057708)

open scoped Classical in
noncomputable def left (J K : ℕ) :=
  (Finset.range (J/8)).filter (A K)

open scoped Classical in
noncomputable def right (J K : ℕ) :=
  (Finset.range (J/64)).filter (B K)

noncomputable def targets (J K : ℕ) : Finset ℕ :=
  ((left J K).image (fun i => 8*i+9)) ∪ ((right J K).image (fun i => 64*i+107))

private theorem dense {K i W n : ℕ} (pos : 0 < W)
    (cost : 2*(3*n+i) ≤ 9*W) (a : Hard K i W n) {k : ℕ} (h : 2^k ≤ i) :
    2^k ≤ 2^2*3^shortcutOddCount k n := by
  have le := a k (.inl h)
  let m := shortcutStep^[k] n
  change 3*W ≤ 8*m at le
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 3*m)
  calc
    2^k*(3*m) = 3*2^k*shortcutStep^[k] n := by unfold m;ring
    _ ≤ 3^shortcutOddCount k n*(3*n+2^k) := B09TripleAdd.prefixUpper k n
    _ ≤ 3^shortcutOddCount k n*(2^2*(3*m)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2^2*3^shortcutOddCount k n*(3*m) := by ring

private theorem applyCount (L u b : ℕ) (hu : u%2=1) (f : ℕ → Prop) [DecidablePred f]
    (hf : ∀ i, f i → ∀ k : ℕ, 2^k ≤ i →
      2^k ≤ 2^2*3^shortcutOddCount k (u*i+b)) :
    (2*((Finset.range L).filter f).card)^20 ≤ 5^20*L^19 := by
  let g : ℕ → ℕ := fun i => if f i then 1 else 0
  have h := B09OddWeight.totalUpTo L u b 2 hu (by decide) g (by
    intro i
    by_cases test : f i
    · exact Or.inr ⟨ite_eq_left test,hf i test⟩
    · exact Or.inl (ite_eq_right test))
  have eq : ((Finset.range L).filter f).card = ∑ i ∈ Finset.range L, g i := by
    simp [g,← Finset.sum_filter]
  rw [eq]
  rw [show 4=2*2 by decide, Nat.mul_assoc, Nat.mul_pow 2,show 5*2=2*5 by decide,
      Nat.mul_pow 2 5, Nat.mul_assoc] at h
  exact Nat.le_of_mul_le_mul_left h (by positivity)

theorem count (J K : ℕ) : (5*(targets J K).card)^20 ≤ 2^20 * J^19 := by
  classical
  have a : (2*(left J K).card)^20 ≤ 5^20*(J/8)^19 := by
    exact applyCount (J/8) 531441 652256 (by decide) (A K)
      (fun i h k e => dense (W:=579782+472392*i) (by omega) (by omega) h e)
  have b : (2*(right J K).card)^20 ≤ 5^20*(J/64)^19 := by
    exact applyCount (J/64) 4782969 8057708 (by decide) (B K)
      (fun i h k e => dense (W:=6366584+3779136*i) (by omega) (by omega) h e)
  have la : (20*(left J K).card)^20 ≤ 7^20 * J^19 := by
    calc
      _ = 10^20 * (2*(left J K).card)^20 := by rw [←Nat.mul_pow,←Nat.mul_assoc]
      _ ≤ 10^20*(5^20*(J/8)^19) := Nat.mul_le_mul_left _ a
      _ ≤ (7^20*8^19)*(J/8)^19 := by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (by decide +kernel)
      _ = 7^20*(8*(J/8))^19 := by rw [Nat.mul_pow 8 _,Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have rb : (20*(right J K).card)^20 ≤ J^19 := by
    calc
      _ = 10^20 * (2*(right J K).card)^20 := by rw [←Nat.mul_pow,←Nat.mul_assoc]
      _ ≤ 10^20*(5^20*(J/64)^19) := Nat.mul_le_mul_left _ b
      _ ≤ 64^19*(J/64)^19 := by rw [←Nat.mul_assoc];exact Nat.mul_le_mul_right _ (by decide +kernel)
      _ = (64*(J/64))^19 := (Nat.mul_pow _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  have card : (targets J K).card ≤ (left J K).card+(right J K).card := by
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  by_cases z : (left J K).card ≤ 7*(right J K).card
  · apply (Nat.pow_le_pow_left (show 5*(targets J K).card ≤ 2*(20*(right J K).card) by omega) 20).trans
    rw [Nat.mul_pow]
    exact Nat.mul_le_mul_left _ rb
  apply Nat.le_of_mul_le_mul_left (c:=7^20) _ (by positivity)
  rw [← Nat.mul_pow]
  apply (Nat.pow_le_pow_left (show 7*(5*(targets J K).card) ≤ 2*(20*(left J K).card) by omega) 20).trans
  rw [Nat.mul_pow,Nat.mul_left_comm (7^20) (2^20)]
  exact Nat.mul_le_mul_left _ la

#print axioms count

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem six {a : ℕ} (base : Base P (8*a+6))
    (swap : P (8*a+6) ↔ P (3*(8*a+6)-1))
    (good : P (9*a+8) ↔ P 1) : P (8*a+6-1) ↔ P (8*a+6) := by
  rcases B09RunRank.fork inv (n:=8*a+6-1) (by omega) with lo|hi
  · rw [show (8*a+6-1)/2=2*(2*a+1) by omega,double_label inv] at lo
    refine (lo.trans (base _ (by omega) (by omega))).trans (Iff.symm ?_)
    rw [show 8*a+6=2*(4*a+3) by omega,double_label inv,
        odd_label inv (x:=4*a+3) (y:=6*a+5) (by omega) (by omega),
        odd_label inv (x:=6*a+5) (y:=9*a+8) (by omega) (by omega)]
    exact good
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 8*a+6)] at hi
  exact hi.2.trans swap.symm

private theorem fiftySix {a : ℕ} (base : Base P (64*a+56))
    (swap : P (64*a+56) ↔ P (3*(64*a+56)-1))
    (good : P (81*a+71) ↔ P 1) : P (64*a+56-1) ↔ P (64*a+56) := by
  rcases B09RunRank.fork inv (n:=64*a+56-1) (by omega) with lo|hi
  · rw [show (64*a+56-1)/2=2^2*(8*a+7)-1 by omega,
        shortcutLabel_two_pow_mul_sub_one inv,
        show 3^2*(8*a+7)-1=2*(36*a+31) by omega,double_label inv,
        odd_label inv (x:=36*a+31) (y:=54*a+47) (by omega) (by omega),
        odd_label inv (x:=54*a+47) (y:=81*a+71) (by omega) (by omega)] at lo
    refine (lo.trans good).trans (Iff.symm ?_)
    rw [show 64*a+56=2*(2*(16*a+14)) by omega,double_label inv,double_label inv]
    exact base _ (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ 64*a+56)] at hi
  exact hi.2.trans swap.symm

private theorem avoid {K i W n : ℕ} (base : Base P W) (pos : 0 < n)
    (bad : ¬(P n ↔ P 1)) : Hard K i W n := by
  intro k _
  by_contra! hit
  exact bad ((invariantLabel_iterate inv k n).trans (base _ (shortcutIterate_pos pos k) hit))

/-- Direct application to C9's two classes. No Single, valuation
restriction, or a separate assumption on the exceptional v. -/
theorem locate {J j K : ℕ} (lt : j < J) (paid : Paid P (b9 j))
    (base : Base P (48341+59049*j))
    (shape : (48341+59049*j)%8=6 ∨ (48341+59049*j)%64=56)
    (bad : ¬Q P (b9 j)) : j ∈ targets J K := by
  classical
  have sw := B09OddPrice.transfer inv paid (W:=48341+59049*j) (by omega) (by unfold b9;omega)
  rw [nine inv] at bad
  unfold Near at bad
  rw [show 1+(48339+59049*j)=48341+59049*j-1 by omega,
    show 2+(48339+59049*j)=48341+59049*j by omega] at bad
  rw [targets,Finset.mem_union]
  rcases shape with sixCase|fifty
  · left
    obtain ⟨r,rfl⟩ : ∃ r : ℕ, j=8*r+1 := ⟨j/8,by omega⟩
    rw [show 48341+59049*(8*r+1)=8*(13423+59049*r)+6 by omega] at bad sw base
    have no : ¬(P (9*(13423+59049*r)+8) ↔ P 1) := fun ok => bad (six inv base sw ok)
    cases r with
    | zero =>
      exfalso
      apply no
      exact (invariantLabel_iterate inv 13 _).trans
        (base _ (by decide +kernel) (by decide +kernel))
    | succ i =>
      refine Finset.mem_image.mpr ⟨i,?_,by omega⟩
      rw [left, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega,?_⟩
      rw [show 9*(13423+59049*(i+1))+8=531441*i+652256 by omega] at no
      rw [show 8*(13423+59049*(i+1))+6=579782+472392*i by omega] at base
      exact avoid inv base (by omega) no
  · right
    obtain ⟨r,rfl⟩ : ∃ r : ℕ, j=64*r+43 := ⟨j/64,by omega⟩
    rw [show 48341+59049*(64*r+43)=64*(40428+59049*r)+56 by omega] at bad sw base
    have no : ¬(P (81*(40428+59049*r)+71) ↔ P 1) := fun ok => bad (fiftySix inv base sw ok)
    cases r with
    | zero =>
      exfalso
      apply no
      exact (invariantLabel_iterate inv 20 _).trans
        (base _ (by decide +kernel) (by decide +kernel))
    | succ i =>
      refine Finset.mem_image.mpr ⟨i,?_,by omega⟩
      rw [right, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega,?_⟩
      rw [show 81*(40428+59049*(i+1))+71=4782969*i+8057708 by omega] at no
      rw [show 64*(40428+59049*(i+1))+56=6366584+3779136*i by omega] at base
      exact avoid inv base (by omega) no

#print axioms locate
end CollatzConjecture.B09ShortExtra

/-! A direct index bound on B09 under Paid alone. No assumption on the
triples, the exceptional cases, the initial index, or another interval. -/
namespace CollatzConjecture.B09PaidOnly
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5000

def Hard (K j b : ℕ) :=
  ∀ k : ℕ, 2^k ≤ j ∨ k ≤ K →
    b9 j ≤ 2048 * shortcutStep^[k] (59049*j+b)

open scoped Classical in
noncomputable def side (J K b : ℕ) :=
  (Finset.range J).filter (fun j => Hard K j b)

noncomputable def targets (J K : ℕ) := side J K 48340 ∪ side J K 48341

private theorem density {K j b k : ℕ} (size : b ≤ 48341) (a : Hard K j b)
    (high : 2^k ≤ j) : 2^k ≤ 21^2*3^shortcutOddCount k (59049*j+b) := by
  have fee := a k (.inl high)
  unfold b9 at fee
  let m := shortcutStep^[k] (59049*j+b)
  change 241426+294912*j ≤ 2048*m at fee
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < 3*m)
  calc
    2^k*(3*m) = 3*2^k*shortcutStep^[k] (59049*j+b) := by unfold m;ring
    _ ≤ 3^shortcutOddCount k (59049*j+b)*(3*(59049*j+b)+2^k) :=
      B09TripleAdd.prefixUpper k _
    _ ≤ 3^shortcutOddCount k (59049*j+b)*(21^2*(3*m)) := Nat.mul_le_mul_left _ (by omega)
    _ = 21^2*3^shortcutOddCount k (59049*j+b)*(3*m) := by ring

theorem sideCount (J K : ℕ) {b : ℕ} (size : b ≤ 48341) :
    (4*(side J K b).card)^20 ≤ 105^20*J^19 := by
  classical
  let f : ℕ → ℕ := fun j => if Hard K j b then 1 else 0
  have eq : (side J K b).card = ∑ j ∈ Finset.range J, f j := by
    unfold side
    simp [f,← Finset.sum_filter]
  rw [eq]
  apply B09OddWeight.totalUpTo J 59049 b 21 (by decide) (by decide) f
  intro j
  by_cases h : Hard K j b
  · exact Or.inr ⟨ite_eq_left h, fun _ e => density size h e⟩
  exact Or.inl (ite_eq_right h)

theorem count (J K : ℕ) : (2*(targets J K).card)^20 ≤ 105^20*J^19 := by
  have h : (targets J K).card ≤ (side J K 48340).card+(side J K 48341).card :=
    Finset.card_union_le _ _
  rcases le_total (side J K 48340).card (side J K 48341).card with l|l
  · exact (Nat.pow_le_pow_left (by omega) _).trans
      (sideCount J K (b:=48341) (by decide))
  exact (Nat.pow_le_pow_left (by omega) _).trans
    (sideCount J K (b:=48340) (by decide))

theorem locate {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {J K j : ℕ} (lt : j < J) (paid : Paid P (b9 j)) (fail : ¬ Q P (b9 j)) :
    j ∈ targets J K := by
  classical
  have test (b : ℕ) (p : 0 < b) (no : ¬(P (59049*j+b) ↔ P 1)) :
      j ∈ side J K b := by
    rw [side,Finset.mem_filter,Finset.mem_range]
    refine ⟨lt,?_⟩
    intro k _
    by_contra! e
    exact no ((invariantLabel_iterate inv k _).trans
      (interval inv paid (shortcutIterate_pos (by omega) k) e))
  rw [targets,Finset.mem_union]
  rw [nine inv] at fail
  unfold Near at fail
  rw [show 1+(48339+59049*j)=59049*j+48340 by omega,
      show 2+(48339+59049*j)=59049*j+48341 by omega] at fail
  by_cases h : P (59049*j+48340) ↔ P 1
  · exact Or.inr (test _ (by omega) (fun a => fail (h.trans a.symm)))
  exact Or.inl (test _ (by omega) h)

#print axioms count
#print axioms locate
end CollatzConjecture.B09PaidOnly
