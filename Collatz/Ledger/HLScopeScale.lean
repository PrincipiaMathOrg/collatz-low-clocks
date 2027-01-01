import Collatz.Ledger.HLScopeMany

/-!
# Local density on every scale, independent of reflected tile duration

On a two-spacing stream with long spacing r, at arbitrarily prescribed
thresholds in the least spacing, some r consecutive spacings must contain
more long steps than the threshold. The witness is the same comparison
as for the earlier tile-duration bound.
-/

namespace CollatzConjecture.HLScopeScale

open HLPriority HLScopeFilter HLScopeTies HLScopeTerminal HLRestartPrice
open HLScopeMirror (Model)

variable {x e f P X Q K : Seq} {m s r U C d j b h B k i n : ℕ}
variable {L : List Test}

def Floor (P : Seq) (s : ℕ) := ∀ i, P i+s ≤ P (i+1)

theorem lower (c : Model e P X Q m r U C d j) (hx : Marks x e)
    (u : HasUnboundedOrbit (x 0)) (t : Floor P s) : s*d ≤ U := by
  obtain ⟨i,_,q⟩ := HLScopeTile.transition c hx u
  have y := c.grid (Q (i+1+m))
  rw [c.cycle,q,Nat.mul_add] at y
  have v := c.grid (Q (i+1))
  have a (n : ℕ) : P (Q (i+1))+s*n ≤ P (Q (i+1)+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,← Nat.add_assoc (Q (i+1)) n 1]
      have := t (Q (i+1)+n)
      omega
  have := c.size
  have := a d
  omega

/-- The horizon may be chosen after seeing the model, unrelated to d. -/
theorem target (c : Model e P X Q m r U C d j) (t : Floor P s)
    (mono : Monotone K) (pos : 0<h)
    (price : 4*B ≤ (K s+4)*s) (len : k*B ≤ K s*s)
    (v : Growth P B h) (w : Split P k B h) : Target K e := by
  refine ⟨_,_,_,_,_,c.row,?_⟩
  intro x b hx u le
  have sb := Nat.le_of_mul_le_mul_right ((lower c hx u t).trans le) (c.pj.trans_le c.small)
  have a := price.trans (Nat.mul_le_mul (Nat.add_le_add_right (mono sb) _) sb)
  have g := len.trans (Nat.mul_le_mul (mono sb) sb)
  have k0 := g.trans (Nat.mul_le_mul_right b (Nat.le_add_right (K b) 4))
  have p : 4*k*B < 4*K b*b+1 := by
    rw [Nat.mul_assoc,Nat.mul_assoc 4]
    omega
  exact no_marks c.src v pos w a k0 p hx u

theorem scale (c : Model f P X Q m r U C d j) (t : Floor P s)
    (mono : Monotone K) (bad : ¬ Target K f) (pos : 0 < h)
    (price : 4*B ≤ (K s+4)*s) (len : k*B ≤ K s*s) :
    (∃ i, P i+2*B*h < P (i+h)) ∨
      ∃ i, P i+k*B < P (i+1) ∧ k*P (i+1) < k*P i+h := by
  by_contra! hyp
  refine bad (target c t mono pos price len ⟨c.src.inc.monotone,hyp.1⟩ ?_)
  intro i
  exact or_iff_not_imp_left.mpr (fun a => hyp.2 i (lt_of_not_ge a))

def count (P : Seq) (r i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => count P r i n + if P (i+n+1)=P (i+n)+r then 1 else 0

theorem length_le (t : Two P s r) (i n : ℕ) :
    P (i+n) ≤ P i+n*s+count P r i n*r := by
  induction n with
  | zero => simp [count]
  | succ n ih =>
    rw [count,Nat.succ_mul,Nat.add_mul,← Nat.add_assoc i n 1]
    split
    · rw [one_mul]
      omega
    rename_i q
    have y := (t.2 (i+n)).resolve_right q
    rw [zero_mul]
    omega

theorem frequent (c : Model f P X Q m r U C d j) (t : Two P s r)
    (mono : Monotone K) (bad : ¬ Target K f) (lo : s ≤ B)
    (price : 4*B ≤ (K s+4)*s) (len : B ≤ K s*s) :
    ∃ i, B < count P r i r := by
  have a : Floor P s := by
    intro i
    have := t.2 i
    have := t.1
    omega
  rcases scale c a mono bad c.pr price (k:=1) (by simpa) with ⟨i,v⟩|⟨i,p,q⟩
  · refine ⟨i,lt_of_not_ge (fun no => ?_)⟩
    have j := length_le t i r
    have g := Nat.mul_le_mul_right r no
    have w := Nat.mul_le_mul_right r lo
    rw [Nat.mul_comm r s] at j
    rw [Nat.mul_assoc] at v
    omega
  have := t.2 i
  simp only [one_mul] at p q
  omega

theorem above (h : Compared L x e) (st : Stable L) (mem : barrier (Target K) ∈ L)
    (a : Above e f) (c : Model f P X Q m r U C d j) (t : Two P s r)
    (mono : Monotone K) (lo : s ≤ B)
    (price : 4*B ≤ (K s+4)*s) (len : B ≤ K s*s) :
    ∃ i, B < count P r i r :=
  frequent c t mono (HLScopeTies.no_above h st mem a) lo price len

#print axioms lower
#print axioms target
#print axioms scale
#print axioms length_le
#print axioms frequent
#print axioms above

end CollatzConjecture.HLScopeScale
