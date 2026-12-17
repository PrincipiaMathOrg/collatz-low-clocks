import Collatz.Community.Ledger.Profile214DensityLimits

/-!
# (2;1,4) parents `B = 10+144k`, `k = 22+32j`: exact reduction to an adjacent comparison

For `k = 22+32j` put `c = 298+432j = 10+144(2+3j) < B` and `y = 4526+6561j`. Then
`T^4 (B/2) = c`, `T^6 (101+1458k) = y-1`, `T^4 (9c-1) = y`. So `Q P B ↔ (P c ↔ P (y-1))`
(`reduction`), and once the smaller (2;1,4) parent `c` is paid, `Q P B` is equivalent to the
adjacent comparison `P y ↔ P (y-1)` (`reduction_paid`). The adjacent comparison holds by ordinary
shortcut steps on each dyadic cylinder `j ≡ j0 (mod 2^m)` listed in `cylinders` (143 disjoint
cylinders, measure 3012/8192 of `j`, i.e. 753/65536 of all `k`): `returns_below`.
`zeroCylinders` lists whole classes of `k` on which `Q P B` holds with no gate at all.
-/

namespace CollatzConjecture.Profile214AdjacentReduction
open Function
open TriplingProfile214 (Q target_iff)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem label {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (i n : ℕ) :
    P n ↔ P (shortcutStep^[i] n) := by
  induction i generalizing n with
  | zero => rfl
  | succ i ih => rw [iterate_succ_apply]; exact (inv n).trans (ih _)

private theorem transport {P : ℕ→Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {x y i j : ℕ} (hit : shortcutStep^[i] x=shortcutStep^[j] y) : P x ↔ P y := by
  have first := label inv i x
  rw [hit] at first
  exact first.trans (label inv j y).symm

theorem orbit_lower (j : ℕ) : shortcutStep^[4] (5+72*(22+32*j))=298+432*j := by
  rw [show 5+72*(22+32*j)=1589+2^4*(144*j) by omega,shortcutIterate_add_pow,
    show shortcutStep^[4] 1589=298 by decide +kernel,
    show shortcutSlope 4 1589=3 by decide +kernel]
  omega

theorem orbit_upper (j : ℕ) : shortcutStep^[6] (101+1458*(22+32*j))=4525+6561*j := by
  rw [show 101+1458*(22+32*j)=32177+2^6*(729*j) by omega,shortcutIterate_add_pow,
    show shortcutStep^[6] 32177=4525 by decide +kernel,
    show shortcutSlope 6 32177=9 by decide +kernel]
  omega

theorem orbit_gate (j : ℕ) : shortcutStep^[4] (9*(298+432*j)-1)=4526+6561*j := by
  rw [show 9*(298+432*j)-1=2681+2^4*(243*j) by omega,shortcutIterate_add_pow,
    show shortcutStep^[4] 2681=4526 by decide +kernel,
    show shortcutSlope 4 2681=27 by decide +kernel]
  omega

/-- On the whole class `k = 22+32j`, with no hypothesis beyond shortcut invariance. -/
theorem reduction {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (j : ℕ) :
    Q P (10+144*(22+32*j)) ↔ (P (298+432*j) ↔ P (4525+6561*j)) := by
  rw [target_iff inv]
  have lower : P (5+72*(22+32*j)) ↔ P (298+432*j) :=
    transport (i:=4) (j:=0) inv (orbit_lower j)
  have upper : P (101+1458*(22+32*j)) ↔ P (4525+6561*j) :=
    transport (i:=6) (j:=0) inv (orbit_upper j)
  rw [lower,upper]

/-- Once the smaller (2;1,4) parent `c = 298+432j` is paid, `Q P B` is exactly the adjacent
comparison at `y = 4526+6561j`. -/
theorem reduction_paid {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (j : ℕ)
    (paid : Q P (298+432*j)) :
    Q P (10+144*(22+32*j)) ↔ (P (4526+6561*j) ↔ P (4525+6561*j)) := by
  rw [reduction inv]
  have gate : P (298+432*j) ↔ P (4526+6561*j) :=
    paid.trans (transport (i:=4) (j:=0) inv (orbit_gate j))
  rw [gate]

theorem gate_parent (j : ℕ) : (298+432*j)%144=10 ∧ 298+432*j<10+144*(22+32*j) := by omega

/-- Dyadic cylinders `(m, j0)`: `j ≡ j0 (mod 2^m)`. -/
def cylinders : List (ℕ×ℕ) := [
  (3,7),(4,5),(5,24),(5,9),(6,0),(6,1),(7,112),(7,4),(7,17),(8,16),(8,100),(8,246),(8,241),
  (9,208),(9,164),(9,20),(9,438),(9,49),(9,227),(10,848),(10,548),(10,660),(10,172),(10,790),
  (10,54),(10,990),(10,945),(10,381),(10,611),(10,587),(11,1616),(11,488),(11,1828),(11,404),
  (11,212),(11,1452),(11,1706),(11,70),(11,1046),(11,822),(11,206),(11,222),(11,1201),(11,825),
  (11,1645),(11,1661),(11,291),(11,867),(11,843),(12,1376),(12,2128),(12,3016),(12,3048),
  (12,3364),(12,2964),(12,1748),(12,3828),(12,2188),(12,556),(12,940),(12,138),(12,170),(12,2630),
  (12,534),(12,150),(12,3382),(12,3790),(12,3422),(12,3806),(12,958),(12,1121),(12,2737),
  (12,3033),(12,313),(12,1133),(12,1149),(12,765),(12,899),(12,2851),(12,2403),(12,2379),
  (12,1995),(12,3627),(13,5792),(13,352),(13,5200),(13,1968),(13,1992),(13,1256),(13,2024),
  (13,6980),(13,292),(13,6036),(13,6868),(13,6612),(13,2804),(13,1164),(13,6604),(13,7724),
  (13,1964),(13,3692),(13,412),(13,7306),(13,7338),(13,6570),(13,1642),(13,4102),(13,1606),
  (13,838),(13,5654),(13,3222),(13,7382),(13,6454),(13,718),(13,462),(13,2462),(13,6494),(13,734),
  (13,8126),(13,5374),(13,6689),(13,2145),(13,8145),(13,3761),(13,8153),(13,5177),(13,5433),
  (13,7085),(13,6253),(13,5997),(13,7997),(13,6269),(13,3837),(13,6019),(13,1059),(13,1827),
  (13,7523),(13,1035),(13,7499),(13,5067),(13,6699),(13,3947),(13,5947)]

def adjacentOK (e : ℕ×ℕ) : Bool :=
  decide (shortcutStep^[e.1] (4526+6561*e.2)=shortcutStep^[e.1] (4525+6561*e.2)) &&
  decide (shortcutSlope e.1 (4526+6561*e.2)=shortcutSlope e.1 (4525+6561*e.2))

theorem cylinders_ok : cylinders.all adjacentOK=true := by decide +kernel

theorem adjacent_merge {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {e : ℕ×ℕ}
    (ok : adjacentOK e=true) (t : ℕ) :
    P (4526+6561*(e.2+2^e.1*t)) ↔ P (4525+6561*(e.2+2^e.1*t)) := by
  simp only [adjacentOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨value,slope⟩ := ok
  apply transport (i:=e.1) (j:=e.1) inv
  rw [show 4526+6561*(e.2+2^e.1*t)=(4526+6561*e.2)+2^e.1*(6561*t) by ring,
    show 4525+6561*(e.2+2^e.1*t)=(4525+6561*e.2)+2^e.1*(6561*t) by ring,
    shortcutIterate_add_pow,shortcutIterate_add_pow,value,slope]

def closes (k : ℕ) : Prop := ∃ e∈cylinders, k%(32*2^e.1)=22+32*e.2

theorem returns_below {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {k : ℕ}
    (hit : closes k) (below : ∀ c, 0<c → c%144=10 → c<10+144*k → Q P c) : Q P (10+144*k) := by
  obtain ⟨e,member,residue⟩ := hit
  have ok : adjacentOK e=true := List.all_eq_true.mp cylinders_ok e member
  obtain ⟨t,address⟩ : ∃ t, k=22+32*(e.2+2^e.1*t) := by
    refine ⟨k/(32*2^e.1),?_⟩
    have split := (Nat.div_add_mod k (32*2^e.1)).symm
    rw [residue] at split
    exact split.trans (by ring)
  subst address
  have paid : Q P (298+432*(e.2+2^e.1*t)) := by
    apply below
    · omega
    · omega
    · omega
  exact (reduction_paid inv _ paid).mpr (adjacent_merge inv ok _)

/-- The cylinders are pairwise disjoint and have total measure 3012/8192 in `j`. -/
theorem cylinders_disjoint : cylinders.Pairwise
    (fun a b => a.2%2^(min a.1 b.1)≠b.2%2^(min a.1 b.1)) := by decide +kernel

theorem cylinders_measure : (cylinders.map (fun e => 2^(13-e.1))).sum=3012 := by decide +kernel

theorem cylinders_depth : cylinders.all (fun e => decide (e.1≤13 ∧ e.2<2^e.1))=true := by
  decide +kernel

/-- Classes `k ≡ k0 (mod 2^m)` on which `B/2` and `101+1458k` merge with no gate. -/
def zeroCylinders : List (ℕ×ℕ) := [
  (11,1239),(12,2775),(13,1076),(13,3799),(13,7639),(14,14896),(14,9016),(14,3124),(14,2740),
  (14,13148),(14,6695),(14,13335),(14,343),(14,1751),(14,1495),(14,16247),(14,14719)]

def zeroOK (e : ℕ×ℕ) : Bool :=
  decide (shortcutStep^[e.1+3] (5+72*e.2)=shortcutStep^[e.1+1] (101+1458*e.2)) &&
  decide (shortcutSlope (e.1+3) (5+72*e.2)=81*shortcutSlope (e.1+1) (101+1458*e.2))

theorem zeroCylinders_ok : zeroCylinders.all zeroOK=true := by decide +kernel

theorem zero_purchase {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) {e : ℕ×ℕ}
    (member : e∈zeroCylinders) (t : ℕ) : Q P (10+144*(e.2+2^e.1*t)) := by
  have ok : zeroOK e=true := List.all_eq_true.mp zeroCylinders_ok e member
  simp only [zeroOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨value,slope⟩ := ok
  rw [target_iff inv]
  apply transport (i:=e.1+3) (j:=e.1+1) inv
  rw [show 5+72*(e.2+2^e.1*t)=(5+72*e.2)+2^(e.1+3)*(9*t) by ring,
    show 101+1458*(e.2+2^e.1*t)=(101+1458*e.2)+2^(e.1+1)*(729*t) by ring,
    shortcutIterate_add_pow,shortcutIterate_add_pow,value,slope]
  ring

/-! A class outside `22 mod 32`: `k = 40+1024t`, gate `c = 4330+110592t = 10+144(30+768t) < B`
(slope ratio 3/4), reached by a merge rather than on the forward orbit of `B/2`. -/
private theorem code40 (t : ℕ) :
    shortcutStep^[5] (5+72*(40+1024*t))=shortcutStep^[4] (4330+110592*t) ∧
    shortcutStep^[11] (101+1458*(40+1024*t))=shortcutStep^[12] (9*(4330+110592*t)-1) := by
  have x : 5+72*(40+1024*t)=2885+2^5*(2304*t) := by omega
  have c : 4330+110592*t=4330+2^4*(6912*t) := by omega
  have y : 101+1458*(40+1024*t)=58421+2^11*(729*t) := by omega
  have z : 9*(4330+110592*t)-1=38969+2^12*(243*t) := by omega
  rw [x,z,c,y,shortcutIterate_add_pow,shortcutIterate_add_pow,shortcutIterate_add_pow,
    shortcutIterate_add_pow]
  rw [show shortcutStep^[5] 2885=812 by decide +kernel,
    show shortcutSlope 5 2885=9 by decide +kernel,
    show shortcutStep^[4] 4330=812 by decide +kernel,
    show shortcutSlope 4 4330=3 by decide +kernel,
    show shortcutStep^[11] 58421=2312 by decide +kernel,
    show shortcutSlope 11 58421=81 by decide +kernel,
    show shortcutStep^[12] 38969=2312 by decide +kernel,
    show shortcutSlope 12 38969=243 by decide +kernel]
  omega

theorem return40 {P : ℕ→Prop} (inv : ∀ n,P n↔P (shortcutStep n)) (t : ℕ)
    (paid : Q P (4330+110592*t)) : Q P (10+144*(40+1024*t)) := by
  obtain ⟨first,last⟩ := code40 t
  rw [target_iff inv]
  exact (transport inv first).trans (paid.trans (transport inv last).symm)

theorem return40_parent (t : ℕ) :
    (4330+110592*t)%144=10 ∧ 4330+110592*t<10+144*(40+1024*t) := by omega

#print axioms return40
#print axioms reduction
#print axioms reduction_paid
#print axioms returns_below
#print axioms cylinders_disjoint
#print axioms cylinders_measure
#print axioms zero_purchase
end CollatzConjecture.Profile214AdjacentReduction
