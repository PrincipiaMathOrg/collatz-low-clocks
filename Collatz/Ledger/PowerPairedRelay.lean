import Collatz.Ledger.PowerPairedEcho

/-!
# Strict S30 and S46 payments after complete negative five periods

The doubled input may come from an arbitrary earlier walk. For the
stronger joint price it may also come from any allowed tree. A single
affine comparison with an earlier start propagates to a whole ternary
progression if the slope pays for doubling.
-/
namespace CollatzConjecture.PowerPairedEcho
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerPairedHeight (Common)
open PowerPairedLists (Prove Cross)
open PowerAdjacentRules (Slot)
open PowerAdjacentRoom (Input Bridge)
open PowerLeftRay (iterate)
set_option maxHeartbeats 5600000
set_option maxRecDepth 65000

def Sector (m : ℕ) := ∃ h u, 2≤h ∧ 0<u ∧ m+5=2^(3*h)*u ∧ u%4=1

def Paid (m : ℕ) := ∃ s k, 0<s ∧ s < m ∧ shortcutStep^[k] s=2*m+5

variable {P : ℕ → Prop} {m u h n k a s d b x z w y c e f j : ℕ} {t : Slot → ℕ}

theorem grid (pos : 0<s) (less : s<a) (hit : shortcutStep^[k] s=2*a+5)
    (cost : 2^(k+1) ≤ shortcutSlope k s) (j : ℕ) :
    Paid (a+shortcutSlope k s*j) := by
  refine ⟨s+2^k*(2*j),k,by omega,?_,?_⟩
  · have v := Nat.mul_le_mul_right j cost
    rw [pow_succ,mul_assoc] at v
    omega
  rw [shortcutIterate_add_pow,hit]
  ring

theorem Paid.pay (g : Paid m) (i : Inv P) (p : First P m) : P (2*m+5) := by
  obtain ⟨r,k,z,l,h⟩:=g
  rw [←h]
  exact (iterate i k r).mp (p.earlier _ z l)

theorem unit (p : u%4=1) (h : ℕ) : (3^(2*h)*u)%4=1 := by
  rw [pow_mul,Nat.mul_mod,Nat.pow_mod,p]
  simp

theorem debt (g : Sector m) (i : Inv P) (p : First P m) :
    ¬P (2*m+5) ∧ m%729≠43 ∧ ¬Paid m := by
  obtain ⟨h,u,d,t,c,o⟩:=g
  have no := (residual i p d t c (unit o h)).2
  exact ⟨no,fun e => no (paid43 i p e),fun a => no (a.pay i p)⟩

theorem high (g : Sector m) : 2 < m := by
  obtain ⟨h,u,d,t,c,_⟩:=g
  have l : 8≤2^(3*h)*u :=
    (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 3≤3*h)).trans
      (Nat.le_mul_of_pos_right _ t)
  omega

theorem bridge (g : Sector m) (l : Common d b x z m t (2*m+5) ∨ m%729=43 ∨ Paid m) :
    Bridge d b x z m t := by
  by_contra no
  have hi : 1 < m := by have := high g; omega
  have q := debt g (Common.strict hi (d:=d) (b:=b) (x:=x) (z:=z) (t:=t)).1.inv
    (Common.first hi no)
  exact l.elim q.1 (fun r => r.elim q.2.1 q.2.2)

theorem all43 (d b x z : ℕ) (t : Slot → ℕ) (o : m%729=43) (g : Sector m) :
    Bridge d b x z m t :=
  bridge g (.inr (.inl o))

theorem tree (g : Sector m)
    (l : Prove d b a x z m t w u c e f (2*m+5) ∨ m%729=43 ∨ Paid m) :
    Cross d b a y x z m t w u c e f := by
  by_contra no
  have i : Inv (Prove d b a x z m t w u c e f) :=
    fun _ => ⟨fun v => .walk v (.base (.hop .seed)),fun v => .walk v (.base (.back .seed))⟩
  have p : First (Prove d b a x z m t w u c e f) m :=
    ⟨by have := high g; omega,fun v => no ⟨m,.inl (.inr (.inr (.inl rfl))),v⟩,
      fun _ a b => .input (.inl ⟨a,b⟩)⟩
  have q := debt g i p
  exact l.elim q.1 (fun r => r.elim q.2.1 q.2.2)

/-- An explicit progression with a nine-odd visitor and no mod 729 gate. -/
theorem other (j : ℕ) : Paid (286+19683*j) := by
  have h := grid (s:=239) (a:=286) (k:=13) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) j
  rwa [show shortcutSlope 13 239=19683 by decide +kernel] at h

/-- All slots, both physical ranks and both directed trit prices are arbitrary. -/
theorem family (d b x z : ℕ) (t : Slot → ℕ) (j : ℕ) :
    Bridge d b x z (2^120*(43329+314928*j)-5) t := by
  apply bridge
  · refine ⟨40,43329+314928*j,by decide,by omega,?_,by omega⟩
    norm_num
    omega
  apply Or.inr
  apply Or.inr
  have q : (2^120*(43329+314928*j)-5)%19683=286 := by norm_num; omega
  generalize 2^120*(43329+314928*j)-5=r at *
  rw [show r=286+19683*(r/19683) by omega]
  exact other _

#print axioms grid
#print axioms Paid.pay
#print axioms unit
#print axioms debt
#print axioms high
#print axioms bridge
#print axioms all43
#print axioms tree
#print axioms other
#print axioms family
end CollatzConjecture.PowerPairedEcho
