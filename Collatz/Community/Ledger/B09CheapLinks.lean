import Collatz.Community.Ledger.B09DescentCore

/-! A single, unmarked Q comparison at a much smaller address.
The only other comparisons are at earlier Bottom indices.
The roles of the two endpoints are reversed in each of these identities. -/
namespace CollatzConjecture.B09CheapLinks
open AdjacentSmoothTransport B09BottomDescent
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

def H (t : ℕ) := b9 (5867 + 65536*t)
def x8 (i : ℕ) := 1983267230 + 3^22*i
def x120 (i : ℕ) := 14720847194 + 3^22*i
def x25 (i : ℕ) := 62854396168396 + 4*3^31*i

private def nf (k c d : ℕ) : Form := (shortcutStep^[k] c,3^shortcutOddCount k c*d)

variable {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
include inv

private theorem norm (k c d i : ℕ) :
    P (c + 2^k*d*i) ↔ P (value (nf k c d) i) :=
  shortcutLabel_add_mul_of_eq (k:=k) (u:=d) inv rfl rfl rfl rfl i

private theorem low (i c k l r s u v : ℕ)
    (eq : 0 < c ∧ nf k c (3^l) = (r,s) ∧ nf k (9*c-1) (9*3^l) = (u,v)) :
    Q P (c + 2^k*3^l*i) ↔ (P (r+s*i) ↔ P (u+v*i)) := by
  obtain ⟨pos,a,b⟩ := eq
  unfold Q
  rw [show 9*(c+2^k*3^l*i)-1 = 9*c-1+2^k*(9*3^l)*i by
        rw [Nat.mul_add,show 9*(2^k*3^l*i) = 2^k*(9*3^l)*i by ring];omega,
      norm inv k c (3^l) i, norm inv k (9*c-1) (9*3^l) i,a,b]
  rfl

private theorem edge {a d i : ℕ} (paid : Paid P (b9 (a+d*i)))
    (c k l r s u v : ℕ)
    (eq : 0 < c ∧ nf k c (3^l) = (r,s) ∧ nf k (9*c-1) (9*3^l) = (u,v))
    (ok : c < b9 a ∧ 2^k*3^l ≤ 294912*d ∧
      (c%144 = 91 ∧ 2^k*3^l%144 = 0 ∨
       (c%288 = 82 ∨ c%288 = 244) ∧ 2^k*3^l%288 = 0)) :
    P (r+s*i) ↔ P (u+v*i) := by
  apply (low inv i c k l r s u v eq).mp
  refine paid _ (Nat.add_pos_left eq.1 _) ?_ ?_
  · rcases ok.2.2 with ⟨p,z⟩ | ⟨h,z⟩
    · left
      rw [Nat.add_mod,Nat.mul_mod (2^k*3^l),z,p];simp
    have e : (c+2^k*3^l*i)%288 = c%288 := by rw [Nat.add_mod,Nat.mul_mod (2^k*3^l),z];simp
    unfold Bottom
    omega
  rw [show b9 (a+d*i) = b9 a+294912*d*i by unfold b9;ring]
  exact Nat.add_lt_add_of_lt_of_le ok.1 (Nat.mul_le_mul_right _ ok.2.1)

private theorem top (a m i r s u v : ℕ)
    (eq : nf m (48340+59049*a) 59049 = (r,s) ∧ nf m (48341+59049*a) 59049 = (u,v)) :
    Q P (b9 (a+2^m*i)) ↔ (P (r+s*i) ↔ P (u+v*i)) := by
  rw [nine inv]
  unfold Near
  rw [show 1+(48339+59049*(a+2^m*i)) = 48340+59049*a+2^m*59049*i by ring,
      show 2+(48339+59049*(a+2^m*i)) = 48341+59049*a+2^m*59049*i by ring,
      norm inv m (48340+59049*a) 59049 i, norm inv m (48341+59049*a) 59049 i,
      eq.1,eq.2]
  rfl

-- Reduced addresses

theorem link8 (i : ℕ) (paid : Paid P (H (8+128*i))) :
    (Q P (H (8+128*i)) ↔ Q P (x8 i)) ∧
    0 < x8 i ∧ 78*x8 i < H (8+128*i) := by
  refine ⟨?_,by unfold H b9 x8;norm_num;omega⟩
  have eq : H (8+128*i) = b9 (530155+2^23*i) := by unfold H b9;ring
  rw [eq] at paid ⊢
  rw [top inv 530155 23 i 17849405069 282429536481 1445801810669 22876792454961 (by decide +kernel)]
  rw [show x8 i = 1983267230+2^0*3^22*i by rfl,
      low inv i 1983267230 0 22 1983267230 31381059609 17849405069 282429536481 (by decide +kernel)]
  have b0 := edge inv paid 83480455828 26 9 1445801810669 22876792454961 1983267230 31381059609
    (by decide +kernel) (by decide +kernel)
  exact (iff_congr Iff.rfl b0).trans iff_comm

theorem link120 (i : ℕ) (paid : Paid P (H (120+256*i))) :
    (Q P (H (120+256*i)) ↔ Q P (x120 i)) ∧
    0 < x120 i ∧ 157*x120 i < H (120+256*i) := by
  refine ⟨?_,by unfold H b9 x120;norm_num;omega⟩
  have eq : H (120+256*i) = b9 (7870187+2^24*i) := by unfold H b9;ring
  rw [eq] at paid ⊢
  rw [top inv 7870187 24 i 132487624745 282429536481 1192388622709 2541865828329 (by decide +kernel)]
  rw [show x120 i = 14720847194+2^0*3^22*i by rfl,
      low inv i 14720847194 0 22 14720847194 31381059609 132487624745 282429536481 (by decide +kernel)]
  have b0 := edge inv paid 1101574448587 30 7 14720847194 31381059609 1192388622713 2541865828329
    (by decide +kernel) (by decide +kernel)
  have b1 := edge inv paid 1239271254676 27 9 1192388622709 2541865828329 1192388622713 2541865828329
    (by decide +kernel) (by decide +kernel)
  exact (iff_congr Iff.rfl (b0.trans b1.symm).symm).trans iff_comm

theorem link25 (i : ℕ) (paid : Paid P (H (853624+33554432*i))) :
    (Q P (H (853624+33554432*i)) ↔ Q P (x25 i)) ∧
    0 < x25 i ∧ 262*x25 i < H (853624+33554432*i) := by
  refine ⟨?_,by unfold H b9 x25;norm_num;omega⟩
  have eq : H (853624+33554432*i) = b9 (55943108331+2^41*i) := by unfold H b9;ring
  rw [eq] at paid ⊢
  rw [top inv 55943108331 41 i 34365641105070512 1350851717672992089 34365641105070479 1350851717672992089 (by decide +kernel)]
  have b0 := edge inv paid 11745367480481995 46 8 3818404567230050 150094635296999121 34365641105070512 1350851717672992089
    (by decide +kernel) (by decide +kernel)
  have b1 := edge inv paid 5363575139703115 10 30 1272801522410018 50031545098999707 3818404567230050 150094635296999121
    (by decide +kernel) (by decide +kernel)
  rw [show x25 i = 62854396168396+2^2*3^31*i by rfl,
      low inv i 62854396168396 2 31 15713599042099 617673396283947 1272801522410018 50031545098999707 (by decide +kernel)]
  have b2 := edge inv paid 1984268773140850 26 19 424267174136674 16677181699666569 15713599042099 617673396283947
    (by decide +kernel) (by decide +kernel)
  have b3 := edge inv paid 13920435532423099 51 5 34365641105070479 1350851717672992089 424267174136674 16677181699666569
    (by decide +kernel) (by decide +kernel)
  exact (iff_congr (b0.symm.trans b1.symm) (b2.symm.trans b3.symm).symm).trans iff_comm

#print axioms link8
#print axioms link120
#print axioms link25
end CollatzConjecture.B09CheapLinks
