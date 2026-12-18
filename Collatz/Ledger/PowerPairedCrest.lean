import Collatz.Ledger.PowerPairedSlide

/-!
# A full S41 family and the restriction after all ternary inverse steps

No computational exclusions or paper estimates are used here.
A label at any of the tested points pays the original middle.
-/
namespace CollatzConjecture.PowerPairedSlide
open PowerPairTransfer (Inv)
open PowerSixBand (First)
open PowerSixShort (turn)
open PowerPairedHeight (Early Allowed Derive Win)
open PowerShortWitness (Missing)
open PowerAdjacentRules (Slot)
open PowerLeftRay (iterate)
open Row314TowerZero (minus_line zero_line)
set_option maxHeartbeats 6800000
set_option maxRecDepth 65000

variable {P : ℕ → Prop} {d w m j k t n r q b x z u v h : ℕ} {s : Slot → ℕ}

theorem slope (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (t : Test w n) (k : ℕ) :
    m < shortcutSlope k n * (n / 2^k + 1) := by
  apply lt_of_le_of_lt (avoid i f e g t k)
  apply (shortcutIterate_lt_slope_mul_iff _ _ _).mpr
  rw [Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2 : ℕ)^k)).mp (by omega)

theorem progress (j : ℕ) :
    shortcutStep^[20] (2*(4165775+4718592*j)+1)=17377+19683*j := by
  have base : shortcutStep^[20] 8331551=17377 := by decide +kernel
  have rate : shortcutSlope 20 8331551=2187 := by decide +kernel
  rw [show 2*(4165775+4718592*j)+1=8331551+2^20*(9*j) by ring,
    shortcutIterate_add_pow,base,rate]
  omega

theorem cell_test (j : ℕ) : Test (4165775+4718592*j) (2*(4165775+4718592*j)+1) :=
  .inl ⟨462864+524288*j,by omega,by omega,rfl⟩

theorem exclude (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (a : w ≤ 144*m) (j : ℕ) (h : w=4165775+4718592*j) : False := by
  subst w
  have q:=avoid i f e g (cell_test j) 20
  rw [progress] at q
  omega

theorem cell (g : w ≤ 144*m) (j : ℕ) (a : w=4165775+4718592*j) :
    Win d b x z m s w := by
  subst w
  exact win (k:=0) (j:=20) (cell_test j)
    (u:=17377+19683*j) (.input (.inl ⟨by omega,by omega⟩)) (progress j)

theorem gap_shift (i : Inv P) (e : Early P w) (g : Missing P w)
    (p : 0<h) (c : w+1=9*(3^k*h)) : ¬P (8*(2^k*h)-1) := by
  intro a
  have o : 0<3^k*h := by positivity
  have t : Test w (2*w+1) := .inl ⟨_,o,c,rfl⟩
  apply g.middle (pay i e g.start t _)
  have b:=minus_line i k (8*h) (by omega)
  rw [show 2^k*(8*h)=8*(2^k*h) by ring,
      show 3^k*(8*h)=8*(3^k*h) by ring] at b
  have z:=(high i o).mp (b.mp a)
  rwa [← c,Nat.add_sub_cancel] at z

theorem distance (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (p : 0<h) (c : w+1=9*(3^k*h)) : m ≤ 8*(2^k*h)-1 := by
  have t : 0<2^k*h:=by positivity
  exact le_of_not_gt fun u => gap_shift i e g p c (f.earlier _ (by omega) u)

theorem ternary (i : Inv P) (f : First P m) (e : Early P w) (g : Missing P w)
    (a : w ≤ 144*m) : ¬(3^14 ∣ w+1) := by
  rintro ⟨h,c⟩
  have z : w+1=9*(3^12*h) := by norm_num at c ⊢;omega
  have p : 0<h := by norm_num at z;omega
  have r:=distance i f e g p z
  norm_num at r c
  omega

theorem unit_pow (p : h%3≠0) (k : ℕ) : 2^k*h%3≠0 := by
  induction k with
  | zero => simpa using p
  | succ k ih => rw [pow_succ',Nat.mul_assoc];omega

/-- The only possible terminal form when the primitive cofactor is paid. -/
theorem terminal (i : Inv P) (e : Early P w) (g : Missing P w)
    (p : h%3≠0) (c : w+1=9*(3^k*h)) (a : P h) :
    ∃ u, 8*(2^k*h)-1=3*u ∧ u%8=5 ∧ P u ∧ ¬P (3*u) ∧ ¬P (6*u+1) ∧ P (9*u) := by
  have o : 0<h := by omega
  have d : 0<2^k*h := by positivity
  have l:=Nat.mul_le_mul_right h (Nat.pow_le_pow_left (show 2≤3 by decide) k)
  have nh:=unit_pow p k
  have no:=gap_shift i e g o c
  have inv:=minus_line i k (9*h) (by omega)
  rw [show 2^k*(9*h)=9*(2^k*h) by ring,show 3^k*(9*h)=9*(3^k*h) by ring,
    ← c,Nat.add_sub_cancel] at inv
  have prev:=(low i d).mpr (inv.mpr g.start)
  have good:=(triple i d).mpr (inv.mpr g.start)
  have fail : ¬P (2*(8*(2^k*h)-1)+1) := by
    intro q
    rcases PowerSixTriple.triple i (m:=8*(2^k*h)-1) (by omega) with z|z
    · exact no (z.mpr prev)
    exact no (z.mpr q)
  have paid:=(zero_line i k h).mpr a
  rcases (show (8*(2^k*h)-1)%3=0 ∨ (8*(2^k*h)-1)%3=1 by omega) with z|z
  · obtain ⟨u,s⟩ : ∃ u, 8*(2^k*h)-1=3*u := ⟨(8*(2^k*h)-1)/3,by omega⟩
    have pu : P u := (turn i (y:=4*(2^k*h)) (by omega) (by omega)).mpr
      ((half i (by omega : 4*(2^k*h)=2*(2*(2^k*h)))).mpr
        ((PowerBoundaryQuartet.halves i _).mpr paid))
    rw [s] at no good fail
    rw [show 2*(3*u)=6*u by omega] at fail
    rw [show 3*(3*u)=9*u by omega] at good
    exact ⟨u,s,by omega,pu,no,fail,good⟩
  obtain ⟨r,s⟩ : ∃ r, 8*(2^k*h)-1=6*r+1 := ⟨(8*(2^k*h)-1)/6,by omega⟩
  have pr : P r := (turn i (y:=2*(2^k*h)) (by omega) (by omega)).mpr
    ((PowerBoundaryQuartet.halves i _).mpr paid)
  rw [show (8*(2^k*h)-1)/2=3*r by omega] at prev
  rw [s] at no
  exact (no (e r (by omega) (by omega) pr prev)).elim

#print axioms slope
#print axioms progress
#print axioms exclude
#print axioms cell
#print axioms gap_shift
#print axioms distance
#print axioms ternary
#print axioms terminal
end CollatzConjecture.PowerPairedSlide
