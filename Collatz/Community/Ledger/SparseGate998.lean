import Collatz.Community.Ledger.SparseGateCriterion

/-! Gate998: the endpoint-shifted `ν₃(k) = 5` sparse gate (part lean-d1075b15b2f2; notes
n-1184069b23, n-d945fa4e3b, n-07b0e009b0).

* `bridge_shift`, `oor_transport_shift`, `gate_splice_shift`: `SparseGateSplice` with the exact hit
  `T^p z = 9B-1` replaced by a shifted meeting `T^p z = T^s (9B-1)` (`s ≤ p+q+4`). The oor path of
  the helper follows the buyer's original oor path from step `s+2` on, and the label argument adds
  `T^s`. Inputs stay explicit: `oorWitness B`, `Small B` and a lower contact of `c`.
* `Z l = 998 + 3538944 l`, `k = 243 l`, `B = buyer k`; `gate`: `T^16 Z = T^3 (9B-1)` for all `l`.
* Gate equation `333 + 1179648 l = 3^(q+1) w` (`gate_eq_iff`: same as `37 + 131072 l = 3^(q-1) w`)
  with `2^q w = tower v`. `bridge`: `T^(q+4)(9c-1) = Z` for `c = buyer v`. `l_mod_three`:
  `l ≡ 1 (mod 3)`, so `ν₃(k) = 5` exactly.
* `bounds` (`q ≥ 5`): `81c < 78B` and the segment safety `4c-1 ≤ 7776·54·l`, with
  `7776 = min_{j<16} slope_j(998)·2^(16-j)`.
* `paid`: `Paid B` from the oor witness and the two Small/cash inputs only. `q5_instance` and
  `q5_paid`: `l = 6784`, `w = 10977685`, `v = 1445621`, `k = 1648512` (`c/B ≈ 0.877`). -/
namespace CollatzConjecture.SparseGate998
open Function SparseReverseBlocks SparseMixedGate
open SparseBalancedGate (X)
open TriplingSparseObstruction (oorWitness)
open TriplingOneFamilySparseRequests (Q rank_at_sparse)
open OneFamilyChainEndToEnd (V label_iterate)
open TriplingMersenneSupport (S paperRequests)
open SparseReversePaid (Paid)
open SparseGate881Paid (Small)
open SparseGate881 (support)
open SparseGateSplice (ascent)

set_option maxHeartbeats 1300000
set_option maxRecDepth 30000

section Shift
variable {k v q w z p s : ℕ}

theorem bridge_shift (bin : 2^q*w = tower v) (tern : 3^(q+2)*w = z+1)
    (hit : shortcutStep^[p] z = shortcutStep^[s] (X k)) :
    shortcutStep^[p+(q+4)] (9*buyer v-1) = shortcutStep^[s] (X k) := by
  rw [show q+4 = q+2+2 by omega, iterate_add_apply, iterate_add_apply shortcutStep (q+2) 2,
    (source v).2.1, (ascent bin tern).1, hit]

theorem oor_transport_shift (hs : s ≤ p+(q+4)) (vp : 0 < v) (vk : v ≤ k)
    (bin : 2^q*w = tower v) (tern : 3^(q+2)*w = z+1)
    (hit : shortcutStep^[p] z = shortcutStep^[s] (X k))
    (safe : ∀ j < p, 4*buyer v-1 ≤ shortcutStep^[j] z) (mem : oorWitness (buyer k)) :
    oorWitness (buyer v) := by
  obtain ⟨r, form, hit0, safe0⟩ := mem
  have sh : S0 v = 615+576*(v-1) := by unfold S0 buyer; omega
  have rel : S0 v ≤ 615+576*r := by
    have f := form
    unfold buyer at f
    unfold S0 buyer
    omega
  refine ⟨v-1, by unfold buyer; omega, by rw [←sh]; exact (source v).1, ?_⟩
  rw [←sh]
  intro j hi
  by_cases a : j < 4
  · exact (source v).2.2 j a
  have four : shortcutStep^[4] (S0 v) = 4*tower v-1 := by
    rw [show 4 = 2+2 by decide, iterate_add_apply, (source v).1, (source v).2.1]
  by_cases b : j ≤ q+6
  · rw [show j = j-4+4 by omega, iterate_add_apply, four]
    exact (ascent bin tern).2 _ (by omega)
  have six : shortcutStep^[q+6] (S0 v) = z := by
    rw [show q+6 = q+2+4 by omega, iterate_add_apply, four, (ascent bin tern).1]
  by_cases c : j < p+(q+6)
  · rw [show j = j-(q+6)+(q+6) by omega, iterate_add_apply, six]
    exact safe _ (by omega)
  have sl : (S0 v).size ≤ (615+576*r).size := Nat.size_le.mpr (lt_of_le_of_lt rel
    (Nat.size_le.mp (le_refl _)))
  have orig := rel.trans (safe0 (j-(p+(q+6))+s+2) (by omega))
  rw [iterate_add_apply, iterate_add_apply, hit0] at orig
  rw [show j = j-(p+(q+6))+(p+(q+4)+2) by omega, iterate_add_apply,
    iterate_add_apply shortcutStep (p+(q+4)) 2, (source v).1, bridge_shift bin tern hit]
  exact orig

theorem gate_splice_shift (hs : s ≤ p+(q+4)) (vp : 0 < v) (vk : v < k)
    (bin : 2^q*w = tower v) (tern : 3^(q+2)*w = z+1)
    (hit : shortcutStep^[p] z = shortcutStep^[s] (X k))
    (safe : ∀ j < p, 4*buyer v-1 ≤ shortcutStep^[j] z) (mem : oorWitness (buyer k))
    (cashB : Small (buyer k))
    (cashC : ∃ j, 0 < shortcutStep^[j] (buyer v) ∧ 196609*shortcutStep^[j] (buyer v) ≤ buyer k) :
    oorWitness (buyer v) ∧ S (buyer v) ∧ S (buyer k) ∧
      V (buyer v) = buyer v ∧ V (buyer k) = buyer k ∧ buyer v < buyer k ∧ Paid (buyer k) := by
  have memc := oor_transport_shift hs vp vk.le bin tern hit safe mem
  have sk := support mem
  have sv := support memc
  have vc : V (buyer v) = buyer v := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) sv
  have vb : V (buyer k) = buyer k := rank_at_sparse (fuel:=Nat.size) (rays:=paperRequests) sk
  have lt : buyer v < buyer k := by unfold buyer; omega
  refine ⟨memc, sv, sk, vc, vb, lt, ?_⟩
  intro P inv below
  obtain ⟨i, ip, ic⟩ := cashB
  obtain ⟨j, jp, jc⟩ := cashC
  have gate := below (buyer v) (by unfold buyer; omega) (by unfold buyer; omega) (by rw [vc, vb]; exact lt)
  have cash : ∀ x, 0 < x → 196609*x ≤ buyer k → (P x ↔ P 1) := by
    intro x xp c
    exact TriplingOneFamilySparseRequests.interval OneFamilyPaperSourceRule.sourceRule_paperRequests
      OneFamilyPaperRequestBounds.paper_ray_bounds inv below xp (c.trans_eq vb.symm)
  have left := (label_iterate inv i (buyer k)).trans (cash _ ip ic)
  have right := (label_iterate inv j (buyer v)).trans (cash _ jp jc)
  have arm := label_iterate inv (p+(q+4)) (9*buyer v-1)
  rw [bridge_shift bin tern hit] at arm
  have sh := label_iterate inv s (X k)
  exact left.trans (right.symm.trans (gate.trans (arm.trans sh.symm)))

end Shift

def Z (l : ℕ) : ℕ := 998 + 3538944*l

theorem word : shortcutStep^[16] 998 = 101 := by decide +kernel
theorem slope : shortcutSlope 16 998 = 6561 := by decide +kernel
theorem word3 : shortcutStep^[3] 89 = 101 := by decide +kernel
theorem slope3 : shortcutSlope 3 89 = 9 := by decide +kernel
theorem seg : ∀ j < 16, 7776 ≤ shortcutSlope j 998 * 2^(16-j) := by decide +kernel

/-- The shifted gate word on the whole family: `T^16 Z = T^3 (9B-1)`. -/
theorem gate (l : ℕ) : shortcutStep^[16] (Z l) = shortcutStep^[3] (X (243*l)) := by
  have e1 : Z l = 998 + 2^16*(54*l) := by unfold Z; ring
  have e2 : X (243*l) = 89 + 2^3*(39366*l) := by
    show 9*(10+144*(243*l))-1 = 89 + 2^3*(39366*l)
    omega
  rw [e1, e2, shortcutIterate_add_pow, shortcutIterate_add_pow, word, slope, word3, slope3]
  ring

theorem gate_eq_iff {q w l : ℕ} (hq : 1 ≤ q) :
    333 + 1179648*l = 3^(q+1)*w ↔ 37 + 131072*l = 3^(q-1)*w := by
  obtain ⟨d, rfl⟩ : ∃ d, q = 1+d := ⟨q-1, by omega⟩
  rw [show 1+d+1 = 2+d by omega, show 1+d-1 = d by omega, pow_add, mul_assoc,
    show (3:ℕ)^2 = 9 by norm_num]
  omega

/-- The bridge from the ternary gate equation and the binary tower equation. -/
theorem bridge {q w v l : ℕ} (g : 333 + 1179648*l = 3^(q+1)*w) (bin : 2^q*w = tower v) :
    shortcutStep^[q+4] (9*buyer v-1) = Z l := by
  rw [SparseGateCriterion.gate_bridge (by norm_num) g bin]
  unfold Z; omega

theorem tern {q w l : ℕ} (g : 333 + 1179648*l = 3^(q+1)*w) : 3^(q+2)*w = Z l + 1 := by
  rw [show q+2 = (q+1)+1 by omega, pow_succ, mul_comm (3^(q+1)) 3, mul_assoc, ← g]
  unfold Z; omega

/-- The gate equation forces the class `l ≡ 1 (mod 3)`, so `ν₃(243 l) = 5`. -/
theorem l_mod_three {q w l : ℕ} (hq : 2 ≤ q) (g : 333 + 1179648*l = 3^(q+1)*w) : l%3 = 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, q = 2+d := ⟨q-2, by omega⟩
  rw [show 2+d+1 = 3+d by omega, pow_add, mul_assoc, show (3:ℕ)^3 = 27 by norm_num] at g
  omega

theorem ratio {q w v l : ℕ} (hq : 5 ≤ q) (g : 333 + 1179648*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) : (243*v+17)*729 ≤ 32*(333+1179648*l) := by
  obtain ⟨d, rfl⟩ : ∃ d, q = 5+d := ⟨q-5, by omega⟩
  have p : 2^d*w ≤ 3^d*w := Nat.mul_le_mul_right w (Nat.pow_le_pow_left (by norm_num) d)
  have e1 : 2^(5+d)*w = 32*(2^d*w) := by rw [pow_add]; ring
  have e2 : 3^(5+d+1)*w = 729*(3^d*w) := by
    rw [show 5+d+1 = 6+d by omega, pow_add]; ring
  have b : 32*(2^d*w) = 17+243*v := by rw [← e1]; exact bin
  rw [e2] at g
  omega

theorem bounds {q w v l : ℕ} (hq : 5 ≤ q) (g : 333 + 1179648*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) :
    0 < v ∧ 0 < l ∧ v < 243*l ∧ 4*buyer v-1 ≤ 7776*54*l ∧ 81*buyer v < 78*buyer (243*l) := by
  have r := ratio hq g bin
  have vp : 0 < v := by
    obtain ⟨d, rfl⟩ : ∃ d, q = 1+d := ⟨q-1, by omega⟩
    have b : 2*(2^d*w) = 17+243*v :=
      calc 2*(2^d*w) = 2^(1+d)*w := by rw [pow_add, pow_one, mul_assoc]
        _ = 17+243*v := bin
    omega
  refine ⟨vp, by omega, by omega, ?_, ?_⟩
  · show 4*(10+144*v)-1 ≤ 7776*54*l
    omega
  · show 81*(10+144*v) < 78*(10+144*(243*l))
    omega

/-- **Gate998 splice payment**: only the oor witness and the two Small/cash inputs remain. -/
theorem paid {q w v l : ℕ} (hq : 5 ≤ q) (g : 333 + 1179648*l = 3^(q+1)*w)
    (bin : 2^q*w = tower v) (mem : oorWitness (buyer (243*l))) (cashB : Small (buyer (243*l)))
    (cashC : ∃ j, 0 < shortcutStep^[j] (buyer v) ∧ 196609*shortcutStep^[j] (buyer v) ≤ buyer (243*l)) :
    shortcutStep^[16+(q+4)] (9*buyer v-1) = shortcutStep^[3] (X (243*l)) ∧
      81*buyer v < 78*buyer (243*l) ∧ oorWitness (buyer v) ∧ Paid (buyer (243*l)) := by
  obtain ⟨vp, -, vk, safe0, small⟩ := bounds hq g bin
  have safe : ∀ j < 16, 4*buyer v-1 ≤ shortcutStep^[j] (Z l) := by
    intro j hj
    have a := SparseGateCriterion.seg_lower 998 16 54 l hj.le
    have b := Nat.mul_le_mul_right l (Nat.mul_le_mul_right 54 (seg j hj))
    have e : Z l = 998 + 2^16*54*l := by unfold Z; ring
    rw [e]
    exact safe0.trans (b.trans a)
  obtain ⟨memc, -, -, -, -, -, pay⟩ :=
    gate_splice_shift (p:=16) (s:=3) (by omega) vp vk bin (tern g) (gate l) safe mem cashB cashC
  refine ⟨?_, small, memc, pay⟩
  rw [iterate_add_apply, bridge g bin, gate]

/-- The exact `q = 5` instance. -/
theorem q5_equations : 333 + 1179648*6784 = 3^(5+1)*10977685 ∧ 2^5*10977685 = tower 1445621 :=
  ⟨by norm_num, show 2^5*10977685 = 17+243*1445621 by norm_num⟩

theorem q5_instance :
    shortcutStep^[16] (Z 6784) = shortcutStep^[3] (X 1648512) ∧
    shortcutStep^[9] (9*buyer 1445621-1) = Z 6784 ∧
    81*buyer 1445621 < 78*buyer 1648512 := by
  have hk : 243*6784 = 1648512 := by norm_num
  refine ⟨by rw [gate, hk], bridge q5_equations.1 q5_equations.2, ?_⟩
  have s := (bounds (le_refl 5) q5_equations.1 q5_equations.2).2.2.2.2
  rwa [hk] at s

theorem q5_paid (mem : oorWitness (buyer 1648512)) (cashB : Small (buyer 1648512))
    (cashC : ∃ j, 0 < shortcutStep^[j] (buyer 1445621) ∧
      196609*shortcutStep^[j] (buyer 1445621) ≤ buyer 1648512) :
    Paid (buyer 1648512) := by
  have hk : 243*6784 = 1648512 := by norm_num
  rw [← hk] at mem cashB cashC ⊢
  exact (paid (le_refl 5) q5_equations.1 q5_equations.2 mem cashB cashC).2.2.2

#print axioms oor_transport_shift
#print axioms gate_splice_shift
#print axioms gate
#print axioms bridge
#print axioms l_mod_three
#print axioms bounds
#print axioms paid
#print axioms q5_instance
#print axioms q5_paid
end CollatzConjecture.SparseGate998
