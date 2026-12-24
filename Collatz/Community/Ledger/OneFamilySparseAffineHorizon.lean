import Collatz.Community.Ledger.OneFamilySparseThreeAffineComparisons
import Collatz.Community.Ledger.OneFamilySparseDyadicRefinement

namespace CollatzConjecture.OneFamilySparseAffineHorizon
open Function TriplingFullHorizonResidual
open private replay result from Collatz.Community.Ledger.OneFamilySparseFourShellsPaths
open private positive from Collatz.Community.Ledger.HeightOneDyadicRefinement
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private theorem forced {B c z W Y h m : ℕ}
    (shape : B=10+144*(B/144)) (guard : Residual4 B)
    (legs : (c=B ∧ z=9*B-1) ∨ (c=9*B-1 ∧ z=B))
    (first : shortcutStep^[h] c=W) (second : shortcutStep^[h] z=Y)
    (pw : 0<W) (py : 0<Y) (fee : 196609*W≤B)
    (time : h+m≤B.log2+1) :
    B < 196609*(shortcutStep^[m] Y) := by
  by_contra! cheap
  have joined : shortcutStep^[m+h] z=shortcutStep^[m] Y := by
    rw [Function.iterate_add_apply,second]
  have py' : 0<shortcutStep^[m+h] z := by rw [joined]; exact positive m Y py
  have fy : 196609*(shortcutStep^[m+h] z)≤B := by rwa [joined]
  have pc : 0<shortcutStep^[h] c := by rwa [first]
  have fc : 196609*(shortcutStep^[h] c)≤B := by rwa [first]
  rcases legs with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have bound := OneFamilySparseDyadicRefinement.residual_requires_late shape guard pc fc py' fy
    omega
  · have bound := OneFamilySparseDyadicRefinement.residual_requires_late shape guard py' fy pc fc
    omega

private theorem upper_address (a d j : ℕ) (pos : 0 < 9*a) :
    9*(a+d*j)-1=(9*a-1)+(9*d)*j := by
  rw [Nat.mul_add, ← Nat.mul_assoc]
  omega

private theorem affordable (w s a d j : ℕ) (fee : 196609*w ≤ a) (rate : 196609*s ≤ d) :
    196609*(w+s*j) ≤ a+d*j := by
  rw [Nat.mul_add, ← Nat.mul_assoc]
  exact Nat.add_le_add fee (Nat.mul_le_mul_right j rate)

theorem word39 (j m : ℕ) (shape : (515134887818+549755813888*j)=10+144*((515134887818+549755813888*j)/144))
    (guard : Residual4 (515134887818+549755813888*j)) (time : 39+m≤(515134887818+549755813888*j).log2+1) :
    (515134887818+549755813888*j) < 196609*(shortcutStep^[m] (13445284+14348907*j)) := by
  exact @forced (515134887818+549755813888*j) (515134887818+549755813888*j) (4636213990361+4947802324992*j) (1493923+1594323*j) (13445284+14348907*j) 39 m
    shape guard (Or.inl ⟨rfl,(upper_address 515134887818 549755813888 j (by decide)).symm⟩)
    (result 39 515134887818 549755813888 1493923 1594323 j (by decide +kernel))
    (result 39 4636213990361 4947802324992 13445284 14348907 j (by decide +kernel))
    (Nat.add_pos_left (by decide) _) (Nat.add_pos_left (by decide) _)
    (affordable 1493923 1594323 515134887818 549755813888 j (by decide) (by decide)) time
#print axioms word39

theorem word41 (j m : ℕ) (shape : (1542516931978+2199023255552*j)=10+144*((1542516931978+2199023255552*j)/144))
    (guard : Residual4 (1542516931978+2199023255552*j)) (time : 41+m≤(1542516931978+2199023255552*j).log2+1) :
    (1542516931978+2199023255552*j) < 196609*(shortcutStep^[m] (271758260+387420489*j)) := by
  exact @forced (1542516931978+2199023255552*j) (13882652387801+19791209299968*j) (1542516931978+2199023255552*j) (3355040+4782969*j) (271758260+387420489*j) 41 m
    shape guard (Or.inr ⟨(upper_address 1542516931978 2199023255552 j (by decide)).symm,rfl⟩)
    (result 41 13882652387801 19791209299968 3355040 4782969 j (by decide +kernel))
    (result 41 1542516931978 2199023255552 271758260 387420489 j (by decide +kernel))
    (Nat.add_pos_left (by decide) _) (Nat.add_pos_left (by decide) _)
    (affordable 3355040 4782969 1542516931978 2199023255552 j (by decide) (by decide)) time
#print axioms word41

theorem word44 (j m : ℕ) (shape : (11245123730826+17592186044416*j)=10+144*((11245123730826+17592186044416*j)/144))
    (guard : Residual4 (11245123730826+17592186044416*j)) (time : 44+m≤(11245123730826+17592186044416*j).log2+1) :
    (11245123730826+17592186044416*j) < 196609*(shortcutStep^[m] (247643549+387420489*j)) := by
  exact @forced (11245123730826+17592186044416*j) (101206113577433+158329674399744*j) (11245123730826+17592186044416*j) (3057328+4782969*j) (247643549+387420489*j) 44 m
    shape guard (Or.inr ⟨(upper_address 11245123730826 17592186044416 j (by decide)).symm,rfl⟩)
    (result 44 101206113577433 158329674399744 3057328 4782969 j (by decide +kernel))
    (result 44 11245123730826 17592186044416 247643549 387420489 j (by decide +kernel))
    (Nat.add_pos_left (by decide) _) (Nat.add_pos_left (by decide) _)
    (affordable 3057328 4782969 11245123730826 17592186044416 j (by decide) (by decide)) time
#print axioms word44

end CollatzConjecture.OneFamilySparseAffineHorizon
