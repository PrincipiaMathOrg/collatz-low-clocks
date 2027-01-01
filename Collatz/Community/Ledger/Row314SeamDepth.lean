import Collatz.Community.Ledger.Row314Ray29Seam

namespace CollatzConjecture.Row314SeamDepth

open CollatzSequentialRay (ray29)
open CollatzSameClockFirstHit (First)
open Row314Ray29Seam (buyerIndex donorIndex)
open Row314CriticalOriginal (old)

def Q : ℕ := 3^43
def D : ℕ := 2^68
def delta : ℕ := 55746206605277970496
def Z (t : ℕ) := (Q-D)*t+delta

/-- The k literal positive-selector transfers, starting at p and ending at u. -/
inductive Chain : ℕ → ℕ → ℕ → Prop where
  | nil (p : ℕ) : Chain 0 p p
  | cons {k u : ℕ} (n : ℕ) : Chain k (donorIndex n) u → Chain (k+1) (buyerIndex n) u

theorem step_balance (n : ℕ) : Q*Z (donorIndex n)=D*Z (buyerIndex n) := by
  change 328256967394537077627*(33109062215184251771*(205094886359985738560+295147905179352825856*n)+55746206605277970496) =
    295147905179352825856*(33109062215184251771*(228101993079521905336+328256967394537077627*n)+55746206605277970496)
  ring

private theorem address (L c x : ℕ) (small : c<L) (cop : L.Coprime (Q-D)) (base : L ∣ Z c) :
    L ∣ Z x ↔ ∃ n : ℕ, x=c+L*n := by
  constructor
  · intro hx
    have both := (Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr base).symm
    change (Q-D)*x+delta ≡ (Q-D)*c+delta [MOD L] at both
    have same := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_right_cancel' delta both)
    change x%L=c%L at same
    rw [Nat.mod_eq_of_lt small] at same
    have h := Nat.mod_add_div x L
    rw [same] at h
    exact ⟨x/L,h.symm⟩
  · rintro ⟨n,rfl⟩
    obtain ⟨j,hj⟩ := base
    refine ⟨j+(Q-D)*n,?_⟩
    change (Q-D)*(c+L*n)+delta=L*(j+(Q-D)*n)
    change (Q-D)*c+delta=L*j at hj
    calc
      _ = ((Q-D)*c+delta)+L*((Q-D)*n) := by ring
      _ = _ := by rw [hj]; ring

theorem buyer_address (p : ℕ) : Q ∣ Z p ↔ ∃ n, p=buyerIndex n :=
  address Q 228101993079521905336 p (by decide) (by decide) (by decide)

theorem donor_address (u : ℕ) : D ∣ Z u ↔ ∃ n, u=donorIndex n :=
  address D 205094886359985738560 u (by decide) (by decide) (by decide)

theorem balance {k p u : ℕ} (c : Chain k p u) : Q^k*Z u=D^k*Z p := by
  induction c with
  | nil => simp
  | @cons k u n h ih =>
    calc
      Q^(k+1)*Z u = Q*(Q^k*Z u) := by rw [pow_succ]; ring
      _ = D^k*(Q*Z (donorIndex n)) := by rw [ih]; ring
      _ = D^(k+1)*Z (buyerIndex n) := by rw [step_balance,pow_succ]; ring

private theorem cop (k : ℕ) : (Q^k).Coprime (D^k) :=
  ((by decide : Q.Coprime D).pow_left k).pow_right k

theorem divisors {k p u : ℕ} (c : Chain k p u) : Q^k ∣ Z p ∧ D^k ∣ Z u := by
  have b := balance c
  exact ⟨(cop k).dvd_of_dvd_mul_left ⟨Z u,b.symm⟩,
    (cop k).symm.dvd_of_dvd_mul_left ⟨Z p,b⟩⟩

private theorem push_div {A B a b k : ℕ} (ap : 0<A) (link : A*b=B*a)
    (h : A^(k+1) ∣ a) : A^k ∣ b := by
  obtain ⟨q,hq⟩ := h
  exact ⟨B*q,Nat.mul_left_cancel ap (calc
    A*b = B*a := link
    _ = A*(A^k*(B*q)) := by rw [hq,pow_succ]; ring)⟩

private theorem initial_div {A x k : ℕ} (h : A^(k+1) ∣ x) : A ∣ x :=
  (show A ∣ A^(k+1) by rw [pow_succ]; apply dvd_mul_left).trans h

/-- Every divisible start has a full positive chain of the requested length. -/
theorem outgoing (k p : ℕ) : (∃ u, Chain k p u) ↔ Q^k ∣ Z p := by
  constructor
  · rintro ⟨u,c⟩; exact (divisors c).1
  · induction k generalizing p with
    | zero => exact fun _ => ⟨p,.nil p⟩
    | succ k ih =>
      intro hp
      obtain ⟨n,rfl⟩ := (buyer_address p).mp (initial_div hp)
      obtain ⟨u,walk⟩ := ih _ (push_div (by decide : 0<Q) (step_balance n) hp)
      exact ⟨u,.cons n walk⟩

private theorem snoc {k p z : ℕ} (c : Chain k p z) (n : ℕ) (end_at : z=buyerIndex n) :
    Chain (k+1) p (donorIndex n) := by
  induction c with
  | nil => rw [end_at]; exact .cons n (.nil _)
  | cons a _ ih => exact .cons a (ih end_at)

/-- The binary condition at a specified terminal is sufficient as well. -/
theorem incoming (k u : ℕ) : (∃ p, Chain k p u) ↔ D^k ∣ Z u := by
  constructor
  · rintro ⟨p,c⟩; exact (divisors c).2
  · induction k generalizing u with
    | zero => exact fun _ => ⟨u,.nil u⟩
    | succ k ih =>
      intro hu
      obtain ⟨n,rfl⟩ := (donor_address u).mp (initial_div hu)
      obtain ⟨p,walk⟩ := ih _ (push_div (by decide : 0<D) (step_balance n).symm hu)
      exact ⟨p,snoc walk n rfl⟩

private theorem injective : Function.Injective Z := by
  intro a b e
  change 33109062215184251771*a+55746206605277970496=33109062215184251771*b+55746206605277970496 at e
  omega

/-- This integer equation alone characterizes the exact physical chain. -/
theorem chain_iff_balance (k p u : ℕ) : Chain k p u ↔ Q^k*Z u=D^k*Z p := by
  refine ⟨balance,?_⟩
  intro eqn
  have hq := (cop k).dvd_of_dvd_mul_left (show Q^k ∣ D^k*Z p from ⟨Z u,eqn.symm⟩)
  obtain ⟨w,c⟩ := (outgoing k p).mpr hq
  have eqwu := injective (Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<Q))
    ((balance c).trans eqn.symm))
  exact eqwu ▸ c

theorem unique_terminal {k p u v : ℕ} (a : Chain k p u) (b : Chain k p v) : u=v :=
  injective (Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<Q)) ((balance a).trans (balance b).symm))

theorem unique_origin {k p q u : ℕ} (a : Chain k p u) (b : Chain k q u) : p=q :=
  injective (Nat.mul_left_cancel (Nat.pow_pos (by decide : 0<D)) ((balance a).symm.trans (balance b)))

/-- Positive steps are strictly cheaper than the original buyer, including
every terminal of every nonempty prefix measured against that same buyer. -/
theorem prices {k p u : ℕ} (c : Chain k p u) :
    u≤p ∧ old (ray29 u)≤old (ray29 p) ∧ (0<k → u<p ∧ old (ray29 u)<old (ray29 p)) := by
  induction c with
  | nil => exact ⟨le_rfl,le_rfl,fun h => False.elim (Nat.not_lt_zero _ h)⟩
  | cons n _ ih =>
    have i := lt_of_le_of_lt ih.1 (Row314Ray29Seam.earlier n)
    have j := lt_of_le_of_lt ih.2.1 (Row314Ray29Seam.cheaper n)
    exact ⟨i.le,j.le,fun _ => ⟨i,j⟩⟩

theorem funded {k p u : ℕ} {P : ℕ → Prop} (hb : Row314CommonRank.Below old P (ray29 p))
    (c : Chain (k+1) p u) : ThreeLowPairRank.Q P (ray29 u) := by
  apply hb (ray29 u)
  · change 0<5004055690642+2972033482752*u; omega
  · change (5004055690642+2972033482752*u)%9=1; omega
  · exact ((prices c).2.2 (Nat.zero_lt_succ _)).2

theorem rooted {k p u : ℕ} (c : Chain k p u) :
    ReachesOne (ray29 p) ↔ ReachesOne (ray29 u) := by
  induction c with
  | nil => exact Iff.rfl
  | cons n _ ih => exact (Row314Ray29Seam.equivalent n).trans ih

theorem duration {k p u : ℕ} (c : Chain k p u) (h : ℕ) :
    (First (ray29 p) h ↔ First (ray29 u) (h+68*k)) ∧
    (0<k → (First (ray29 p) h ↔ First (9*ray29 u-1) (h+68*k))) := by
  induction c generalizing h with
  | nil => exact ⟨by simp,fun n => False.elim (Nat.not_lt_zero _ n)⟩
  | @cons k u n tail ih =>
    obtain ⟨lo,hi⟩ := Row314Ray29Seam.duration n h
    obtain ⟨tlo,thi⟩ := ih (h+68)
    rw [show h+68*(k+1)=(h+68)+68*k by omega]
    refine ⟨lo.trans tlo,?_⟩
    intro _
    by_cases positive : 0<k
    · exact lo.trans (thi positive)
    · have kz : k=0 := by omega
      subst k
      cases tail
      simpa using hi

/-- A fixed terminal allows only finitely many depths. The binary-power
bound remains useful even if the original buyer is arbitrarily large. -/
theorem terminal_bound {k p u : ℕ} (c : Chain k p u) : D^k≤Z u ∧ k<Z u := by
  have pos : 0<Z u := by change 0<33109062215184251771*u+55746206605277970496; omega
  have cap := Nat.le_of_dvd pos (divisors c).2
  exact ⟨cap,(Nat.lt_pow_self (by decide : 1<D)).trans_le cap⟩

/-- Maximal depth requires failure of the next divisibility test. -/
theorem maximal_outgoing (p k : ℕ) :
    ((∃ u, Chain k p u) ∧ ¬∃ u, Chain (k+1) p u) ↔
      Q^k ∣ Z p ∧ ¬Q^(k+1) ∣ Z p := by
  rw [outgoing,outgoing]

theorem below_terminal_bound {k p u m : ℕ} (c : Chain k p u) (prior : u < m) :
    2^(68*k)<Z m := by
  have hu := (terminal_bound c).1
  change (2^68)^k≤Z u at hu
  rw [←pow_mul] at hu
  have mono : Z u<Z m := by
    change 33109062215184251771*u+55746206605277970496<
      33109062215184251771*m+55746206605277970496
    omega
  exact hu.trans_lt mono

#print axioms buyer_address
#print axioms donor_address
#print axioms unique_terminal
#print axioms unique_origin
#print axioms rooted
#print axioms divisors
#print axioms balance
#print axioms below_terminal_bound
#print axioms maximal_outgoing
#print axioms step_balance
#print axioms chain_iff_balance
#print axioms outgoing
#print axioms incoming
#print axioms prices
#print axioms funded
#print axioms duration
#print axioms terminal_bound
end CollatzConjecture.Row314SeamDepth
