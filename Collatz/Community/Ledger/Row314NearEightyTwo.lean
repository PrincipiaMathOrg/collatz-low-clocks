import Collatz.Community.Ledger.Row314ThreeClassBooks

/-!
The 2-adic neighbourhood of the caller 82 in row 314 is paid by gate chains through row 224 alone.

Every caller `82+288*2^20*t` buys only unraised cheap callers of row 224 (heights 3 to 7).
The shells `t = 2^j mod 2^(j+1)`, `j < 13`, have chains of one to three gates.  The ball
`82 + 288*2^33*s` is closed by ONE gate for every `s`, at the row 224 caller
`13780 + 162*(288*2^33*s)`: the orbits of 82 and 13780 merge (one step apart, four tripling
steps apart), and so do the orbits of `9*82-1` and `9*13780-1`.
-/

namespace CollatzConjecture.Row314NearEightyTwo.Ball
open TriplingNineStackedThree
open MenuGateCertificates
open ThreeHeightSixGateCertificates (Gate Form)

set_option maxRecDepth 80000
set_option maxHeartbeats 12000000

/-- The helper classes bought. -/
def menu : List Cls := [⟨576,244,576,245⟩,⟨1152,1108,1152,1109⟩,⟨2304,1684,2304,1685⟩,⟨2304,532,512,20⟩,⟨4608,532,1024,20⟩]

private def l0 : Leaf := ⟨82,301989888,1,2,26,[⟨⟨16307458516,32614907904⟩,27,false⟩,⟨⟨260919336340,521838526464⟩,31,true⟩,⟨⟨154618864084,309237645312⟩,35,false⟩]⟩
private def l1 : Leaf := ⟨82,301989888,2,4,27,[⟨⟨1236950750548,2473901162496⟩,38,false⟩,⟨⟨660451975444,1320903770112⟩,26,true⟩,⟨⟨1043677197460,2087354105856⟩,33,false⟩]⟩
private def l2 : Leaf := ⟨82,301989888,4,8,28,[⟨⟨4947802669396,9895604649984⟩,40,false⟩,⟨⟨2229025266964,4458050224128⟩,23,false⟩]⟩
private def l3 : Leaf := ⟨82,301989888,8,16,29,[⟨⟨4947802494292,9895604649984⟩,40,false⟩,⟨⟨2641807630612,5283615080448⟩,28,true⟩,⟨⟨4947802489108,9895604649984⟩,40,false⟩]⟩
private def l4 : Leaf := ⟨82,301989888,16,32,30,[⟨⟨9895604819284,19791209299968⟩,41,false⟩,⟨⟨5566277710036,11132555231232⟩,37,true⟩]⟩
private def l5 : Leaf := ⟨82,301989888,32,64,31,[⟨⟨133590663949204,267181325549568⟩,40,false⟩,⟨⟨9895604732020,19791209299968⟩,41,true⟩]⟩
private def l6 : Leaf := ⟨82,301989888,64,128,32,[⟨⟨39582418769236,79164837199872⟩,43,false⟩,⟨⟨22265110556884,44530220924928⟩,39,true⟩]⟩
private def l7 : Leaf := ⟨82,301989888,128,256,33,[⟨⟨79164837369172,158329674399744⟩,44,false⟩,⟨⟨44530221019348,89060441849856⟩,40,true⟩]⟩
private def l8 : Leaf := ⟨82,301989888,256,512,34,[⟨⟨316659349143892,633318697598976⟩,46,false⟩,⟨⟨316659349141012,633318697598976⟩,46,true⟩]⟩
private def l9 : Leaf := ⟨82,301989888,512,1024,35,[⟨⟨316659348968788,633318697598976⟩,46,false⟩,⟨⟨3799912187591956,7599824371187712⟩,48,true⟩]⟩
private def l10 : Leaf := ⟨82,301989888,1024,2048,36,[⟨⟨949978046660788,1899956092796928⟩,46,false⟩,⟨⟨56358560872756,112717121716224⟩,34,true⟩]⟩
private def l11 : Leaf := ⟨82,301989888,2048,4096,37,[⟨⟨2137450604690836,4274901208793088⟩,44,false⟩]⟩
private def l12 : Leaf := ⟨82,301989888,4096,8192,38,[⟨⟨5066549581136212,10133099161583616⟩,50,false⟩]⟩
private def l13 : Leaf := ⟨82,301989888,0,8192,38,[⟨⟨13780,400771988324352⟩,39,false⟩]⟩

private def ls : List Leaf := [l0,l1,l2,l3,l4,l5,l6,l7,l8,l9,l10,l11,l12,l13]

private theorem valid : ∀ l ∈ ls, l.Valid menu ∧ l.base = 82 ∧ l.step = 301989888 := by
  have h : ls.all (fun l => decide (l.Valid menu ∧ l.base = 82 ∧ l.step = 301989888)) = true := by
    decide +kernel
  intro l mem
  exact of_decide_eq_true (List.all_eq_true.mp h l mem)

/-- Dyadic cover test: the class `s mod p` of `t` is a leaf, the left-out class, or splits. -/
private def cov (ls : List Leaf) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | n+1, s, p => (ls.any (fun l => decide (l.seed = s ∧ l.period = p)) ||
      decide (s = 1 ∧ p = 0)) || (cov ls n s (2*p) && cov ls n (s+p) (2*p))

private theorem cov_sound (ls : List Leaf) : ∀ (n s p : ℕ), 0 < p → cov ls n s p = true →
    ∀ t, t % p = s → ¬(t % 0 = 1 ∧ 0 < 0) → ∃ l ∈ ls, t = l.seed+l.period*(t/l.period)
  | 0, s, p, _, h => by simp [cov] at h
  | n+1, s, p, pp, h => by
    intro t ht off
    simp only [cov] at h
    rcases Bool.or_eq_true_iff.mp h with h1 | h2
    · rcases Bool.or_eq_true_iff.mp h1 with ha | hb
      · obtain ⟨l, mem, e⟩ := List.any_eq_true.mp ha
        obtain ⟨e1, e2⟩ := of_decide_eq_true e
        refine ⟨l, mem, ?_⟩
        rw [e1, e2, ← ht]
        exact (Nat.mod_add_div t p).symm
      · obtain ⟨e1, e2⟩ := of_decide_eq_true hb
        rw [e1, e2] at ht
        exact absurd ⟨ht, by omega⟩ off
    · obtain ⟨a, b⟩ := Bool.and_eq_true_iff.mp h2
      have key : t % (p*2) = t % p + p * (t / p % 2) := Nat.mod_mul
      rcases Nat.mod_two_eq_zero_or_one (t/p) with z | o
      · exact cov_sound ls n s (2*p) (by omega) a t
          (by rw [Nat.mul_comm, key, z, ht] <;> simp) off
      · exact cov_sound ls n (s+p) (2*p) (by omega) b t
          (by rw [Nat.mul_comm, key, o, ht] <;> simp) off

private theorem all : cov ls 15 0 1 = true := by decide +kernel

/-- Every caller `82+301989888*t` is paid by a buyer of the menu. -/
theorem pay {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n)) (t : ℕ)
    (buy : Buy P menu (82+301989888*t)) : P (82+301989888*t) ↔ P (9*(82+301989888*t)-1) := by
  obtain ⟨l, mem, shape⟩ := cov_sound ls 15 0 1 (by decide) all t (Nat.mod_one t)
    (by omega)
  obtain ⟨ok, b, s⟩ := valid l mem
  have paid := Leaf.pays inv ok (t/l.period) (by rw [← shape, b, s]; exact buy)
  rwa [← shape, b, s] at paid

#print axioms pay
end CollatzConjecture.Row314NearEightyTwo.Ball
