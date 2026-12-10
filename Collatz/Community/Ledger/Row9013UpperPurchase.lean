import Collatz.Community.Ledger.TriplingMersenneSupport
import Collatz.Community.Ledger.Arm9013TowerExits

/-!
# Row 9013, `t ≡ 46 mod 729`: the row-122 source is live, `c ∈ S`, `V c < V B`

Part lean-09a91913b4a1 (file 1 of 3), source note n-2af12976fd. Everything is written in one
parameter `R`, with `X = K R + x0`, `K = 2^40 3^20 = 3833759992447475122176`, `x0 = 2198886398240179093504`
(`x0 ≡ 0 mod 2^40`, `x0 ≡ 2547918196 mod 3^20`). Then
`n = (2^28 X - 488190289)/3^16 = (23906980319527578894336 * R + 13712056558356676516335)`, `c = (2^22 X - 7176802)/3^11 = (90771815900706276114432 * R + 52062964745010506147962)`,
and the row-122 cofactor is `t = (288230376151711744 * R + 165317039910743109)`.

* `row122` : `paperRequests[122]? = some ⟨83439, 82944, 316810, 314928⟩` (kernel decode).
* `pre_i`, `pre_bound` : the 25-step signed prefix of `n`, staying `≥ n`, ending at `24 X - 34`.
* `source_survives` : if moreover `X = 2^E`, `n` survives its whole `Nat.size` window (then the
  `-17` lap via `Arm9013TowerExits.lapB_bound`).
* `c_in_S`, `price_lt` : `S c` and `V c < V B` for `V = rank Nat.size paperRequests 196609`.
-/

namespace CollatzConjecture
namespace Row9013UpperPurchase

open TriplingOneFamilySparseRequests TriplingMersenneSupport Arm9013TowerExits

theorem drops_false (n : ℕ) : ∀ f x, (∀ j ≤ f, n ≤ shortcutStep^[j] x) → drops n f x = false
  | 0, x, h => by
    have := h 0 le_rfl
    simp only [Function.iterate_zero, id] at this
    simp only [drops, decide_eq_false_iff_not]
    omega
  | f + 1, x, h => by
    have h0 := h 0 (by omega)
    simp only [Function.iterate_zero, id] at h0
    simp only [drops, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    refine ⟨by omega, drops_false n f _ (fun j hj => ?_)⟩
    have := h (j + 1) (by omega)
    rwa [Function.iterate_succ_apply] at this

/-! ## The 25-step signed prefix of the source -/

theorem pre_0 (R : ℕ) : shortcutStep^[0] (23906980319527578894336 * R + 13712056558356676516335) = (23906980319527578894336 * R + 13712056558356676516335) := rfl

theorem pre_1 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[1] (23906980319527578894336 * R + 13712056558356676516335) = (35860470479291368341504 * R + 20568084837535014774503) := by
  rw [Function.iterate_succ_apply', pre_0 R]
  exact T_odd' (by omega) (by omega)

theorem pre_2 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[2] (23906980319527578894336 * R + 13712056558356676516335) = (53790705718937052512256 * R + 30852127256302522161755) := by
  rw [Function.iterate_succ_apply', pre_1 R hR]
  exact T_odd' (by omega) (by omega)

theorem pre_3 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[3] (23906980319527578894336 * R + 13712056558356676516335) = (80686058578405578768384 * R + 46278190884453783242633) := by
  rw [Function.iterate_succ_apply', pre_2 R hR]
  exact T_odd' (by omega) (by omega)

theorem pre_4 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[4] (23906980319527578894336 * R + 13712056558356676516335) = (121029087867608368152576 * R + 69417286326680674863950) := by
  rw [Function.iterate_succ_apply', pre_3 R hR]
  exact T_odd' (by omega) (by omega)

theorem pre_5 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[5] (23906980319527578894336 * R + 13712056558356676516335) = (60514543933804184076288 * R + 34708643163340337431975) := by
  rw [Function.iterate_succ_apply', pre_4 R hR]
  exact T_even' (by omega)

theorem pre_6 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[6] (23906980319527578894336 * R + 13712056558356676516335) = (90771815900706276114432 * R + 52062964745010506147963) := by
  rw [Function.iterate_succ_apply', pre_5 R hR]
  exact T_odd' (by omega) (by omega)

theorem pre_7 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[7] (23906980319527578894336 * R + 13712056558356676516335) = (136157723851059414171648 * R + 78094447117515759221945) := by
  rw [Function.iterate_succ_apply', pre_6 R hR]
  exact T_odd' (by omega) (by omega)

theorem pre_8 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[8] (23906980319527578894336 * R + 13712056558356676516335) = (204236585776589121257472 * R + 117141670676273638832918) := by
  rw [Function.iterate_succ_apply', pre_7 R hR]
  exact T_odd' (by omega) (by omega)

theorem pre_9 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[9] (23906980319527578894336 * R + 13712056558356676516335) = (102118292888294560628736 * R + 58570835338136819416459) := by
  rw [Function.iterate_succ_apply', pre_8 R hR]
  exact T_even' (by omega)

theorem pre_10 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[10] (23906980319527578894336 * R + 13712056558356676516335) = (153177439332441840943104 * R + 87856253007205229124689) := by
  rw [Function.iterate_succ_apply', pre_9 R hR]
  exact T_odd' (by omega) (by omega)

theorem pre_11 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[11] (23906980319527578894336 * R + 13712056558356676516335) = (229766158998662761414656 * R + 131784379510807843687034) := by
  rw [Function.iterate_succ_apply', pre_10 R hR]
  exact T_odd' (by omega) (by omega)

theorem pre_12 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[12] (23906980319527578894336 * R + 13712056558356676516335) = (114883079499331380707328 * R + 65892189755403921843517) := by
  rw [Function.iterate_succ_apply', pre_11 R hR]
  exact T_even' (by omega)

theorem pre_13 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[13] (23906980319527578894336 * R + 13712056558356676516335) = (172324619248997071060992 * R + 98838284633105882765276) := by
  rw [Function.iterate_succ_apply', pre_12 R hR]
  exact T_odd' (by omega) (by omega)

theorem pre_14 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[14] (23906980319527578894336 * R + 13712056558356676516335) = (86162309624498535530496 * R + 49419142316552941382638) := by
  rw [Function.iterate_succ_apply', pre_13 R hR]
  exact T_even' (by omega)

theorem pre_15 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[15] (23906980319527578894336 * R + 13712056558356676516335) = (43081154812249267765248 * R + 24709571158276470691319) := by
  rw [Function.iterate_succ_apply', pre_14 R hR]
  exact T_even' (by omega)

theorem pre_16 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[16] (23906980319527578894336 * R + 13712056558356676516335) = (64621732218373901647872 * R + 37064356737414706036979) := by
  rw [Function.iterate_succ_apply', pre_15 R hR]
  exact T_odd' (by omega) (by omega)

theorem pre_17 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[17] (23906980319527578894336 * R + 13712056558356676516335) = (96932598327560852471808 * R + 55596535106122059055469) := by
  rw [Function.iterate_succ_apply', pre_16 R hR]
  exact T_odd' (by omega) (by omega)

theorem pre_18 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[18] (23906980319527578894336 * R + 13712056558356676516335) = (145398897491341278707712 * R + 83394802659183088583204) := by
  rw [Function.iterate_succ_apply', pre_17 R hR]
  exact T_odd' (by omega) (by omega)

theorem pre_19 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[19] (23906980319527578894336 * R + 13712056558356676516335) = (72699448745670639353856 * R + 41697401329591544291602) := by
  rw [Function.iterate_succ_apply', pre_18 R hR]
  exact T_even' (by omega)

theorem pre_20 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[20] (23906980319527578894336 * R + 13712056558356676516335) = (36349724372835319676928 * R + 20848700664795772145801) := by
  rw [Function.iterate_succ_apply', pre_19 R hR]
  exact T_even' (by omega)

theorem pre_21 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[21] (23906980319527578894336 * R + 13712056558356676516335) = (54524586559252979515392 * R + 31273050997193658218702) := by
  rw [Function.iterate_succ_apply', pre_20 R hR]
  exact T_odd' (by omega) (by omega)

theorem pre_22 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[22] (23906980319527578894336 * R + 13712056558356676516335) = (27262293279626489757696 * R + 15636525498596829109351) := by
  rw [Function.iterate_succ_apply', pre_21 R hR]
  exact T_even' (by omega)

theorem pre_23 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[23] (23906980319527578894336 * R + 13712056558356676516335) = (40893439919439734636544 * R + 23454788247895243664027) := by
  rw [Function.iterate_succ_apply', pre_22 R hR]
  exact T_odd' (by omega) (by omega)

theorem pre_24 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[24] (23906980319527578894336 * R + 13712056558356676516335) = (61340159879159601954816 * R + 35182182371842865496041) := by
  rw [Function.iterate_succ_apply', pre_23 R hR]
  exact T_odd' (by omega) (by omega)

theorem pre_25 (R : ℕ) (hR : 1 ≤ R) : shortcutStep^[25] (23906980319527578894336 * R + 13712056558356676516335) = (92010239818739402932224 * R + 52773273557764298244062) := by
  rw [Function.iterate_succ_apply', pre_24 R hR]
  exact T_odd' (by omega) (by omega)

theorem pre_bound (R : ℕ) (hR : 1 ≤ R) : ∀ i ≤ 25, (23906980319527578894336 * R + 13712056558356676516335) ≤ shortcutStep^[i] (23906980319527578894336 * R + 13712056558356676516335) := by
  intro i hi
  interval_cases i
  · exact le_of_eq (pre_0 R).symm
  · rw [pre_1 R hR]
    omega
  · rw [pre_2 R hR]
    omega
  · rw [pre_3 R hR]
    omega
  · rw [pre_4 R hR]
    omega
  · rw [pre_5 R hR]
    omega
  · rw [pre_6 R hR]
    omega
  · rw [pre_7 R hR]
    omega
  · rw [pre_8 R hR]
    omega
  · rw [pre_9 R hR]
    omega
  · rw [pre_10 R hR]
    omega
  · rw [pre_11 R hR]
    omega
  · rw [pre_12 R hR]
    omega
  · rw [pre_13 R hR]
    omega
  · rw [pre_14 R hR]
    omega
  · rw [pre_15 R hR]
    omega
  · rw [pre_16 R hR]
    omega
  · rw [pre_17 R hR]
    omega
  · rw [pre_18 R hR]
    omega
  · rw [pre_19 R hR]
    omega
  · rw [pre_20 R hR]
    omega
  · rw [pre_21 R hR]
    omega
  · rw [pre_22 R hR]
    omega
  · rw [pre_23 R hR]
    omega
  · rw [pre_24 R hR]
    omega
  · rw [pre_25 R hR]
    omega

/-- The row-122 source survives its whole `Nat.size` window. -/
theorem source_survives (E R : ℕ) (hE : 64 ≤ E) (hR : 1 ≤ R)
    (hX : 2 ^ E = 3833759992447475122176 * R + 2198886398240179093504) : drops (23906980319527578894336 * R + 13712056558356676516335) (Nat.size (23906980319527578894336 * R + 13712056558356676516335)) (23906980319527578894336 * R + 13712056558356676516335) = false := by
  obtain ⟨F, rfl⟩ : ∃ F, E = F + 3 := ⟨E - 3, by omega⟩
  have e8 : 2 ^ (F + 3) = 2 ^ F * 8 := by rw [pow_add]; norm_num
  have hsize : Nat.size (23906980319527578894336 * R + 13712056558356676516335) ≤ F + 6 := by
    rw [Nat.size_le]
    have : 2 ^ (F + 6) = 2 ^ F * 64 := by rw [pow_add]; norm_num
    omega
  apply drops_false
  intro j hj
  by_cases h25 : j ≤ 25
  · exact pre_bound R hR j h25
  · obtain ⟨t, rfl⟩ : ∃ t, j = t + 26 := ⟨j - 26, by omega⟩
    have hx25 : shortcutStep^[25] (23906980319527578894336 * R + 13712056558356676516335) = 192 * 2 ^ F - 34 := by
      rw [pre_25 R hR]
      omega
    have h26 : shortcutStep^[26] (23906980319527578894336 * R + 13712056558356676516335) = 96 * 2 ^ F - 17 := by
      rw [Function.iterate_succ_apply', hx25]
      exact T_even' (by omega)
    rw [Function.iterate_add_apply, h26]
    have hb := lapB_bound t F 96 (by norm_num) (by omega)
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem row122 : paperRequests[122]? = some ⟨83439, 82944, 316810, 314928⟩ := by decide

theorem c_in_S (E R : ℕ) (hE : 64 ≤ E) (hR : 1 ≤ R) (hX : 2 ^ E = 3833759992447475122176 * R + 2198886398240179093504) :
    S (90771815900706276114432 * R + 52062964745010506147962) := by
  have hp : parent ⟨83439, 82944, 316810, 314928⟩ (288230376151711744 * R + 165317039910743109) = (90771815900706276114432 * R + 52062964745010506147962) := by
    show 316810 + 314928 * (288230376151711744 * R + 165317039910743109) = (90771815900706276114432 * R + 52062964745010506147962)
    ring
  have hs : source ⟨83439, 82944, 316810, 314928⟩ (288230376151711744 * R + 165317039910743109) = (23906980319527578894336 * R + 13712056558356676516335) := by
    show 83439 + 82944 * (288230376151711744 * R + 165317039910743109) = (23906980319527578894336 * R + 13712056558356676516335)
    ring
  unfold S
  rw [← hp]
  apply sparse_of_request (List.mem_of_getElem? row122) (by decide)
  · rw [hp]
    omega
  · rw [hs]
    exact source_survives E R hE hR hX

theorem rank_ge (n : ℕ) : n ≤ rank Nat.size paperRequests 196609 n := by
  unfold rank
  split_ifs <;> omega

theorem price_lt (E R : ℕ) (hE : 64 ≤ E) (hR : 1 ≤ R) (hX : 2 ^ E = 3833759992447475122176 * R + 2198886398240179093504) :
    rank Nat.size paperRequests 196609 (90771815900706276114432 * R + 52062964745010506147962) <
      rank Nat.size paperRequests 196609 (144 * (3833759992447475122176 * R + 2198886398240179093504) - 134) := by
  rw [rank_at_sparse (c_in_S E R hE hR hX)]
  have := rank_ge (144 * (3833759992447475122176 * R + 2198886398240179093504) - 134)
  omega

end Row9013UpperPurchase
end CollatzConjecture

#print axioms CollatzConjecture.Row9013UpperPurchase.source_survives
#print axioms CollatzConjecture.Row9013UpperPurchase.c_in_S
#print axioms CollatzConjecture.Row9013UpperPurchase.price_lt
