import Collatz.Community.Ledger.PairedOrbitCover

/-!
# S46. Transfer between ordinary meetings and the ranked site test

This is the cache-independent part of n-3abe708120. The address of the
witness must be retained by the projection. No equality of its invariant
label with the original separator is assumed. The right price is only
an upper bound. For the application use PowerTradedRank.rank and
PowerPairedGaps.Data, U, Affordable, with the projection constructed from
PowerPairedPanel.lean, lines 140–182. The project adapter is separate.
-/
namespace CollatzConjecture.PairedGapTransfer
open PairedOrbitCover
set_option maxHeartbeats 3000000
set_option maxRecDepth 54000

def left (u : ℕ) := 7570+294912*(2^65*u-7)
def right (u : ℕ) := 7570+294912*(2^65*u-3)
def factor (u : ℕ) :=
  if 3∣u then 257
  else if 2048∣u then 257
  else if 1024∣u then 513
  else if 512∣u then 1025
  else if 256∣u then 2049
  else if 128∣u then 4097
  else if 64∣u then 8193
  else if 32∣u then 16385
  else if 16∣u then 32769
  else 65537

theorem band (u : ℕ) : 257≤factor u ∧ factor u≤65537 := by
  unfold factor
  split_ifs <;> decide

def threshold (v : ℕ) := 4608 * factor v * v
def Valid (d : ℕ) := 0 < d ∧ d%9=1
def Q (P : ℕ → Prop) (d : ℕ) := P d ↔ P (9*d-1)
def Below (T : ℕ → ℕ) (P : ℕ → Prop) (d : ℕ) :=
  ∀ c, 0 < c → c%9=1 → T c < T d → Q P c
def Active (T : ℕ → ℕ) (d : ℕ) :=
  Valid d ∧ ∃ P, Stable P ∧ Below T P d ∧ ¬Q P d

structure Costs (T fee : ℕ → ℕ) : Prop where
  left_eq : ∀ {p}, 0 < p → T (left p) = 8 * left p
  right_le : ∀ {v}, 0 < v → T (right v) ≤ 36864 * factor v * right v
  first : ∀ {P : ℕ → Prop} {p}, Stable P → 0 < p → (Q P (left p) ↔ (P (B p) ↔ P (A p)))
  second : ∀ {P : ℕ → Prop} {v}, Stable P → 0 < v → (Q P (right v) ↔ (P (C v) ↔ P (B v)))
  compare : ∀ {P : ℕ → Prop} {n d}, Stable P → Below T P d →
    0 < n → fee n < T d → (P n ↔ P 1)

structure Frame (P : ℕ → Prop) (d m : ℕ) : Prop where
  high : 1 < m
  stable : Stable P
  earlier : ∀ n, 0 < n → n < m → P n
  missing : ¬P m
  fail : ¬Q P d

/-- What the projection must retain. In particular the pin assumption
    does not assert prefix closure or any sign at B(q). -/
structure Sites {α : Type} (T : ℕ → ℕ) (d m : α → ℕ) (label : α → ℕ → Prop)
    (U Affordable : α → Prop) : Prop where
  realize : ∀ {c}, Active T c → ∃ s, U s ∧ d s = c
  frame : ∀ {s}, U s → Frame (label s) (d s) (m s)
  prior : ∀ {s}, U s → Below T (label s) (d s)
  pin : ∀ {s}, U s → Affordable s → ∃ q, 0 < q ∧ d s = left q ∧ 2^40*q ≤ m s
  grant : ∀ {s p}, U s → 0 < p → 2^40*p ≤ m s →
    (∀ v, 0 < v → d s = right v → p < threshold v) → ¬label s (B p) → Affordable s

variable {α : Type} {T fee : ℕ → ℕ} {d m : α → ℕ} {label : α → ℕ → Prop}
  {U Affordable : α → Prop} {P : ℕ → Prop} {p v q x : ℕ}

theorem wide (v : ℕ) (pos : 0 < v) : v < threshold v := by
  have := Nat.mul_le_mul_right v (band v).1
  unfold threshold
  rw [Nat.mul_assoc]
  omega

/-- Sufficiency needs neither a projection of active addresses nor a
    physical comparison theorem. The right price has to be strict. -/
theorem of_cover (r : Costs T fee) (s : Sites T d m label U Affordable)
    (h : Covers threshold) : ∀ a, U a → Affordable a := by
  intro a u
  have f := s.frame u
  obtain ⟨k,o,l,b,w⟩ := ticket_of_cover h wide _ f.stable
    (f.earlier 1 (by decide) f.high) _ (by have := f.high; omega) f.missing
  refine s.grant u o l ?_ b
  intro v z e
  apply w v z
  intro same
  apply f.fail
  rw [e]
  exact (r.second f.stable z).mpr same

/-- The affine offsets decide the tie at the integer threshold. -/
theorem strict_right (r : Costs T fee) (a : 0 < p) (b : 0 < v)
    (l : T (left p) < T (right v)) : p < threshold v := by
  have k := l.trans_le (r.right_le b)
  rw [r.left_eq a] at k
  have e : right v + 877166 = 9*2^80*v := by unfold right; omega
  have j := congrArg (fun n => 36864*factor v*n) e
  have w : 36864*factor v*right v + (36864*877166)*factor v =
      (36864*9*2^80)*(factor v*v) := by
    calc
      _ = 36864*factor v*(right v+877166) := by ring
      _ = 36864*factor v*(9*2^80*v) := j
      _ = _ := by ring
  have := band v
  unfold threshold
  rw [Nat.mul_assoc]
  unfold left at k
  omega

private theorem project (s : Sites T d m label U Affordable)
    (h : ∀ a, U a → Affordable a) (g : Active T x) :
    ∃ a q, U a ∧ 0 < q ∧ x = left q ∧ 2^40*q ≤ m a ∧ d a = x := by
  obtain ⟨a,u,e⟩ := s.realize g
  obtain ⟨q,z,l,k⟩ := s.pin u (h a u)
  exact ⟨a,q,u,z,e.symm.trans l,k,e⟩

private theorem earlier (r : Costs T fee) (s : Sites T d m label U Affordable)
    (h : ∀ a, U a → Affordable a) (i : Stable P) (no : ¬Below T P x) :
    ∃ p, 0 < p ∧ T (left p) < T x ∧ ¬(P (B p) ↔ P (A p)) := by
  classical
  have ex : ∃ k : ℕ, ∃ c, Valid c ∧ ¬Q P c ∧ T c = k ∧ k < T x := by
    by_contra none
    apply no
    intro c pos one lt
    by_contra bad
    exact none ⟨_,c,⟨pos,one⟩,bad,rfl,lt⟩
  obtain ⟨c,w,b,e,l⟩ := Nat.find_spec ex
  have low : Below T P c := by
    intro y pos one lt
    by_contra bad
    have le : T y < Nat.find ex := lt.trans_eq e
    exact (Nat.find_min ex le) ⟨y,⟨pos,one⟩,bad,rfl,le.trans l⟩
  obtain ⟨_,p,_,z,g,_,_⟩ := project s h (x:=c) ⟨w,P,i,low,b⟩
  subst c
  exact ⟨p,z,e.trans_lt l,fun a => b ((r.first i z).mpr a)⟩

theorem below_left (r : Costs T fee) (s : Sites T d m label U Affordable)
    (h : ∀ a, U a → Affordable a) (o : 0 < q) (i : Stable P) (a : Prefix P q) :
    Below T P (left q) := by
  by_contra no
  obtain ⟨p,z,l,f⟩ := earlier r s h i no
  rw [r.left_eq z,r.left_eq o] at l
  exact f (a p z (by unfold left at l; omega))

theorem pins (r : Costs T fee) (s : Sites T d m label U Affordable)
    (h : ∀ a, U a → Affordable a) : Pins := by
  intro q o P i a bad
  have low := below_left r s h o i a
  have fail : ¬Q P (left q) := fun e => bad ((r.first i o).mp e)
  have val : Valid (left q) := by unfold Valid left; constructor <;> omega
  obtain ⟨y,p,u,z,e,k,g⟩ := project s h (x:=left q) ⟨val,P,i,low,fail⟩
  have eq : p=q := by unfold left at e; omega
  subst p
  have f := s.frame u
  have pa (j : ℕ) (w : 0 < j) (l : j ≤ q) : label y (A j) :=
    f.earlier _ (by unfold A; omega) (by unfold A; omega)
  have b : ¬label y (B q) := by
    intro good
    apply f.fail
    rw [g]
    exact (r.first f.stable o).mpr (iff_of_true good (pa q o le_rfl))
  refine ⟨_,f.stable,?_,b,fun n j l => f.earlier _ j (by omega)⟩
  intro j w l
  have pre := s.prior u
  have cheap : T (left j) < T (d y) := by
    rw [g,r.left_eq w,r.left_eq o]
    unfold left
    omega
  exact (r.first f.stable w).mp (pre _ (by unfold left; omega) (by unfold left; omega) cheap)

theorem right_rule (r : Costs T fee) (s : Sites T d m label U Affordable)
    (h : ∀ a, U a → Affordable a) : Right threshold := by
  intro v z P i a
  by_contra bad
  have fail : ¬Q P (right v) := fun e => bad ((r.second i z).mp e)
  have no : ¬Below T P (right v) := by
    intro low
    have val : Valid (right v) := by unfold Valid right; constructor <;> omega
    obtain ⟨_,p,_,w,e,_,_⟩ := project s h (x:=right v) ⟨val,P,i,low,fail⟩
    unfold left right at e
    omega
  obtain ⟨p,w,l,f⟩ := earlier r s h i no
  exact f (a p w (strict_right r w z l))

theorem finite_price (r : Costs T fee) (s : Sites T d m label U Affordable)
    (h : ∀ a, U a → Affordable a) : FinitePrice := by
  intro n p
  refine ⟨fee n + 1,?_⟩
  intro P i a
  have o : 0 < fee n + 1 := by omega
  apply r.compare i (below_left r s h o i a) p
  rw [r.left_eq o]
  unfold left
  omega

theorem gapA_iff (r : Costs T fee) (s : Sites T d m label U Affordable) :
    (∀ a, U a → Affordable a) ↔ Covers threshold :=
  ⟨fun h => (cover_iff_pins wide).mpr
    ⟨finite_price r s h,pins r s h,right_rule r s h⟩, of_cover r s⟩

#print axioms of_cover
#print axioms strict_right
#print axioms below_left
#print axioms pins
#print axioms right_rule
#print axioms finite_price
#print axioms gapA_iff
end CollatzConjecture.PairedGapTransfer
